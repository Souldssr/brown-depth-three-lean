"""Export the audited results and replay their proof terms in six checkers.

Run on a fresh build of BrownAudit, Spec.Match or the standalone BrownDepthThree.
This script invokes the bundled programs directly on locally exported
proofs without network access.
See README.md for a Lake invocation and a direct Windows invocation.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
HERE = Path(__file__).resolve().parent


def inspect_export(path, targets):
    """Check for missing targets or unexpected axioms in the export itself."""
    names = {0: ''}
    axioms, found = set(), set()
    sha = hashlib.sha256()
    with path.open('rb') as stream:
        for number, raw in enumerate(stream, 1):
            sha.update(raw)
            line = json.loads(raw)
            if number == 1:
                print('Metadata', json.dumps(line['meta'], sort_keys=True))
            if 'in' in line:
                if line['in'] in names:
                    raise ValueError(f'Duplicate name index at line {number}')
                if 'str' in line:
                    item = line['str']
                    last = item['str']
                else:
                    item = line['num']
                    last = str(item['i'])
                prefix = names[item['pre']]
                names[line['in']] = prefix + '.' + last if prefix else last
            if 'axiom' in line:
                axioms.add(names[line['axiom']['name']])
            if 'thm' in line:
                name = names[line['thm']['name']]
                if name in targets:
                    found.add(name)
    if axioms != STANDARD:
        raise ValueError(f'Axiom mismatch: {sorted(axioms)}')
    if found != targets:
        raise ValueError(f'Missing theorem(s): {sorted(targets - found)}')
    print('Export bytes', path.stat().st_size)
    print('Export SHA256', sha.hexdigest())
    print('Theorems present', len(found), 'of', len(targets))
    print('Exported axioms', ', '.join(sorted(axioms)))
    return sha.hexdigest()


def file_hash(path):
    sha = hashlib.sha256()
    with path.open('rb') as stream:
        while block := stream.read(1024**2):
            sha.update(block)
    return sha.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True, help='new temporary directory')
    parser.add_argument('--module', default='BrownAudit', choices=['BrownAudit', 'Spec.Match', 'BrownDepthThree'],
                        help='main target, independent formula match or compiled standalone module')
    parser.add_argument('--lean-bin', type=Path, help='Lean 4.35.0-rc3 bin directory')
    parser.add_argument('--build', type=Path, help='Verify.ps1 output, if used')
    parser.add_argument('--mathlib', type=Path, help='mathlib source with cache, if using --build')
    args = parser.parse_args()
    if bool(args.build) != bool(args.mathlib):
        parser.error('Specify --build and --mathlib together, or use lake env.')
    dest = args.out.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    if args.lean_bin:
        tools = args.lean_bin.resolve()
    else:
        tools = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()) / 'bin'

    def executable(name):
        return tools / (name + ('.exe' if os.name == 'nt' else ''))

    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1',
               RAYON_NUM_THREADS='2', RUST_MIN_STACK='16777216',
               TEMP=str(dest), TMP=str(dest), TMPDIR=str(dest),
               PATH=str(tools) + os.pathsep + os.environ['PATH'])
    if args.build:
        lib = args.mathlib.resolve()
        roots = [args.build.resolve(), lib / '.lake/build/lib/lean']
        roots += [p / '.lake/build/lib/lean' for p in (lib / '.lake/packages').iterdir()
                  if p.is_dir()]
        env['LEAN_PATH'] = os.pathsep.join(map(str, roots))

    elif env.get('LEAN_PATH'):
        env['LEAN_PATH'] = os.pathsep.join(
            str(Path(part).resolve()) for part in env['LEAN_PATH'].split(os.pathsep) if part)

    def read_targets(source, expected):
        audit = (HERE / source).read_text(encoding='utf-8')
        result = re.findall(r'^#print axioms (\S+)$', audit, re.MULTILINE)
        if len(result) != expected or len(set(result)) != expected:
            raise ValueError(f'Expected {expected} distinct targets in {source}')
        return result

    source = 'single/BrownDepthThree.lean' if args.module == 'BrownDepthThree' else 'BrownAudit.lean'
    targets = read_targets(source, 56)
    if args.module == 'Spec.Match':
        targets += read_targets('Spec/Match.lean', 6)
        if len(set(targets)) != 62:
            raise ValueError('Expected 62 distinct targets for the original formula check')
    path = dest / 'Brown.ndjson'
    cfg = dest / 'nanoda.json'
    start = time.monotonic()
    print('Exporting', args.module, 'with', len(targets), 'selected theorems and dependencies',
          flush=True)
    with path.open('xb') as output:
        subprocess.run([executable('leanexport'), args.module, '--', *targets],
                       cwd=dest, env=env, stdout=output, check=True)
    digest = inspect_export(path, set(targets))
    cfg.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(path),
                                   permitted_axioms=sorted(STANDARD),
                                   unpermitted_axiom_hard_error=True, num_threads=2,
                                   nat_extension=True, string_extension=True)), encoding='utf-8')
    checkers = [('leanchecker', ['--from-export', path]),
                ('leanchecker-paranoid', ['--from-export', path]),
                ('lean4lean', ['--import', path]),
                ('nanoda_bin', [cfg]),
                ('con-leche', [path]),
                ('con-ron', [path])]
    failed = []
    for tool, options in checkers:
        t = time.monotonic()
        if file_hash(path) != digest:
            raise ValueError('Export changed during verification')
        print('Checking with', tool, flush=True)
        result = subprocess.run([executable(tool), *options], cwd=dest, env=env)
        print(f'{tool}: exit {result.returncode}, {time.monotonic() - t:.1f} s', flush=True)
        if result.returncode != 0:
            failed.append(tool)
    if failed:
        sys.exit('Failed: ' + ', '.join(failed))
    if file_hash(path) != digest:
        raise ValueError('Export changed during verification')
    print(f'All {len(checkers)} export checks passed in {time.monotonic()-start:.1f} s.')


if __name__ == '__main__':
    main()
