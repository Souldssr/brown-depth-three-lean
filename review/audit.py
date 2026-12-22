"""Run after lake build, with lake env python3 -B review/audit.py."""

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SINGLE = "single/BrownDepthThree.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def source(path):
    return (ROOT / path).read_text(encoding="utf-8")


def check_sections():
    parts = re.split(r"^/-! ## \d+  (Brown\w+) -/\s*$", source(SINGLE), flags=re.M)
    files = {p.stem for p in ROOT.glob("Brown*.lean")}
    if len(files) != 58 or len(parts) != 117 or set(parts[1::2]) != files:
        raise ValueError("Standalone sections do not match the 58 main modules")
    imports = set()
    seen = set()
    for name, section in zip(parts[1::2], parts[2::2]):
        text = source(name + ".lean")
        for dep in re.findall(r"^import (\S+)$", text, re.M):
            if dep.startswith("Mathlib."):
                imports.add(dep)
            elif dep not in seen:
                raise ValueError(f"Unexpected import in {name}: {dep}")
        body = re.sub(r"^import \S+$", "", text, flags=re.M)
        if name == "BrownClosed":
            body = re.sub(r"\brow\b", "difference_row", body)
        if body.strip() != section.strip():
            raise ValueError(f"Standalone section differs from {name}")
        seen.add(name)
    if set(re.findall(r"^import (\S+)$", parts[0], re.M)) != imports:
        raise ValueError("Standalone mathlib imports differ from the main project")
    print(f"Matched {len(seen)} sections and {len(imports)} mathlib imports.", flush=True)


def check(path, count):
    targets = re.findall(r"^#print axioms (\S+)$", source(path), re.M)
    if len(targets) != count or len(set(targets)) != count:
        raise ValueError(f"Expected {count} distinct audit targets in {path}")
    print(f"Checking {path}", flush=True)
    result = subprocess.run(
        ["lean", "-s", "65536", "-DwarningAsError=true", path],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
    )
    reports = REPORT.findall(result.stdout)
    if result.returncode or sorted(k for k, _ in reports) != sorted(targets):
        print(result.stdout, flush=True)
        raise RuntimeError(f"Compilation or axiom report mismatch in {path}")
    for name, axioms in reports:
        if {a.strip() for a in axioms.split(",")} != STANDARD:
            raise ValueError(f"Unexpected axiom set for {name}: {axioms}")
    return set(targets)


if __name__ == "__main__":
    check_sections()
    main = check("BrownAudit.lean", 56)
    spec = check("Spec/Match.lean", 6)
    check("review/Check.lean", 0)
    if len(main | spec) != 62 or not {"BrownSpec.solved", "BrownSpec.weight"} <= spec:
        raise ValueError("The 62 targets must include the independent statement and weights")
    if check(SINGLE, 56) != main:
        raise ValueError("Standalone and modular audit targets differ")
    print("All 62 axiom reports passed. Standalone reports matched all 56 main targets.")
