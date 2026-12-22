"""Independent small-weight and formal-identity checks for the depth-three proof.

Pure Python, no downloads. The tensor calculations treat X_a(L), X_b(L)
and X_c(L) as three independent symbols for each signed linear form L.
No evaluation of zeta values or floating-point calculation is involved.
"""
from collections import Counter
from math import comb, gcd

# A linear form is a coefficient triple. A term stores one form per letter.
X, Y, Z = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def canonical(x):
    return max(x, tuple(-a for a in x))


def word(out, sign, a, x, b, y, c, z):
    values = {a: canonical(x), b: canonical(y), c: canonical(z)}
    if all(any(form) for form in values.values()):
        out[tuple(values[name] for name in 'abc')] += sign


def single_double(out, sign, a, x, b, c, y, z):
    word(out, sign, a, x, b, y, c, z)
    word(out, sign, a, x, b, sub(y, z), c, y)
    word(out, -sign, a, x, b, sub(y, z), c, z)


def triple(out, sign, letters, x, y, z):
    a, b, c = letters
    for scale, arg, u, v in ((1, x, y, z), (1, sub(x, y), x, z),
                             (-1, sub(x, y), y, z), (1, sub(y, z), x, y),
                             (-1, sub(y, z), x, z)):
        single_double(out, sign * scale, a, arg, b, c, u, v)


def bracket(out, sign, x, y, z):
    for w, s in [('abc', 1), ('acb', -1), ('bca', -1), ('cba', 1)]:
        triple(out, sign*s, w, x, y, z)


def sharp(x, y, z):
    return x, add(x, y), add(add(x, y), z)


def zero(out, label):
    if any(out.values()):
        raise AssertionError((label, {k: v for k, v in out.items() if v}))


def formal_checks():
    x, y, z = X, Y, Z
    for partial_sums in (False, True):
        coords = sharp if partial_sums else lambda a, b, c: (a, b, c)
        out = Counter()
        for entry in [(x, y, z), (y, x, z), (y, z, x)]:
            triple(out, 1, 'abc', *coords(*entry))
        for a, b, c in ('abc', 'bac', 'cab'):
            single_double(out, -1, a, x, b, c, y, add(y, z) if partial_sums else z)
        zero(out, 'unshuffle (16a)' if partial_sums else 'unshuffle (15)')
        for terms in [[(1, x, y, z), (-1, z, y, x)],
                      [(1, x, y, z), (1, y, z, x), (1, z, x, y)]]:
            out = Counter()
            for sign, u, v, w in terms:
                bracket(out, sign, *coords(u, v, w))
            zero(out, 'Lie symmetries (6)')
    out = Counter()
    triple(out, 1, 'bca', x, y, z)
    triple(out, -1, 'cba', x, y, z)
    for sign, b, c in [(1, 'b', 'c'), (-1, 'c', 'b')]:
        single_double(out, -sign, 'a', z, b, c, x, y)
        single_double(out, -sign, 'a', x, b, c, sub(y, x), sub(z, x))
        single_double(out, sign, 'a', z, b, c, sub(y, x), sub(z, x))
    zero(out, 'outer Ihara identity (17)')
    out = Counter()
    for sign, b, c in [(1, 'b', 'c'), (-1, 'c', 'b')]:
        # Independently follow the reversed last insertion in Brown (6.3).
        single_double(out, sign, 'a', z, b, c, sub(y, z), sub(x, z))
        single_double(out, sign, 'a', z, b, c, sub(y, x), sub(z, x))
    zero(out, 'reversed term in Brown (6.3)')
    print('Symbolic even-function tests passed for (6), (15), (16a), (17).')


def delta(x, y):
    return int(x == y)


def beta(i, s, t):
    return comb(2*i, 2*t) - comb(2*i, 2*s)


def labels(d):
    return [(i, j, d-i-j) for i in range(1, d-1) for j in range(1, d-i)]


def matrix(d):
    steps = labels(d)
    right = [[delta(i, a)*delta(j, b) + delta(k, c)*beta(i, a, b)
              + delta(j, a)*beta(i, b, c) for a, b, c in steps]
             for i, j, k in steps]
    product = []
    for i, j, k in steps:
        terms = [(delta(j, b)+beta(j, b, c), row)
                 for (a, b, c), row in zip(steps, right) if i == a]
        product.append([sum(u*r[col] for u, r in terms if u)
                        for col in range(len(steps))])
    return product


def ihara_left(a, g):
    """Polynomial insertion before any projecting. Keys are actual exponents."""
    out = Counter()
    for tail, coef in g.items():
        out[(2*a,) + tail] += coef
        for i, base in enumerate(tail):
            for e in range(2*a+1):
                s = (-1)**e * comb(2*a, e) * coef
                out[tail[:i]+(e+base, 2*a-e)+tail[i+1:]] += s
                out[tail[:i]+(e, 2*a-e+base)+tail[i+1:]] -= s
    return {key: val for key, val in out.items() if val}


def direct_matrix(d):
    rows = []
    steps = labels(d)
    for a, b, c in steps:
        g = ihara_left(a, ihara_left(b, {(2*c,): 1}))
        rows.append([g.get((2*i, 2*j, 2*k), 0) for i, j, k in steps])
    return rows


def omit_variable(m, g):
    """Use Brown §11 directly. In summand r remove x_r from the tail.
    Multiply it by (x_r-x_{r-1})^(2m) - (x_r-x_{r+1})^(2m),
    where x_0 = 0, and the last subtraction is omitted.
    """
    h = Counter()
    for tail, value in g.items():
        for r in range(len(tail)+1):
            base = list(tail[:r]) + [0] + list(tail[r:])
            if r == 0:
                at_zero = base.copy()
                at_zero[0] = 2*m
                h[tuple(at_zero)] += value
            for neighbor, s in ((r-1, 1), (r+1, -1)):
                if not 0 <= neighbor < len(base):
                    continue
                for k in range(2*m+1):
                    mono = base.copy()
                    mono[r] += 2*m-k
                    mono[neighbor] += k
                    h[tuple(mono)] += s * (-1)**k * comb(2*m, k) * value
    return {key: v for key, v in h.items() if v}


def brown112_check(d, matrix_rows):
    inds = labels(d)
    rows = dict(zip(inds, matrix_rows))
    for i, j, k in inds:
        g = omit_variable(k, omit_variable(j, {(2*i,): 1}))
        actual = [g.get((2*a, 2*b, 2*c), 0) for a, b, c in inds]
        if actual != rows[k, j, i]:
            raise AssertionError(('Brown (11.2) row ordering', d, i, j, k))


def depth_three(limit):
    """Recurrence for [y^r] 1/(1 - O(t)y + S(t)y^2), r = 1,2,3."""
    a = [0] * (limit+1)
    b = [1] + [0] * limit
    for _ in range(3):
        a, b = b, [sum(b[i-j] for j in range(3, i+1, 2))
                   - sum(period_count(j)*a[i-j] for j in range(12, i+1, 2))
                   for i in range(limit+1)]
    if any(v and (i < 9 or i % 2 == 0) for i, v in enumerate(b)):
        raise AssertionError('Nonzero coefficient at an empty weight')
    return b


def rank(M):
    # Integral elimination with primitive rows. No reduction modulo a prime.
    rows = [r[:] for r in M]
    h = 0
    for j in range(len(rows[0])):
        p = next((i for i in range(h, len(rows)) if rows[i][j]), None)
        if p is None:
            continue
        rows[h], rows[p] = rows[p], rows[h]
        pivot = rows[h]
        for i in range(h+1, len(rows)):
            row = rows[i]
            if not row[j]:
                continue
            g = gcd(row[j], pivot[j])
            a, b = pivot[j]//g, row[j]//g
            cur = [a*u-b*v for u, v in zip(row[j:], pivot[j:])]
            denom = gcd(*cur)
            rows[i][j:] = [c//denom for c in cur] if denom else cur
        h += 1
    return h


def linear_rank(*blocks):
    """Rank of simultaneous maps on row tensors, each with sparse output."""
    matrices = []
    for block in blocks:
        keys = sorted({k for image in block for k in image})
        matrices.append([[image.get(k, 0) for k in keys] for image in block])
    return rank([sum(parts, []) for parts in zip(*matrices)])


def ordinary_checks(d, expected):
    """Check the three inputs independently, using unprojected polynomials.

    R denotes [v,p] = (id - move) applied on the full tensor space.
    The ranks below compute restrictions by adjoining constraint columns.
    No basis for a period polynomial space is supplied.
    """
    basis = labels(d)
    size = len(basis)
    pair, comm, unshuffle, full = [], [], [], []
    for a, b, c in basis:
        tail = ihara_left(b, {(2*c,): 1})
        pair.append({(2*a,) + k: v for k, v in tail.items()})
        full.append(ihara_left(a, tail))
        # Map a basis vector, adding coefficients at repeated indices.
        r = Counter([(a, b, c)])
        r[(b, c, a)] -= 1
        comm.append(r)
        unshuffle.append(Counter([(a, b, c), (b, a, c), (c, a, b)]))

    def after_comm(block):
        images = dict(zip(basis, block))
        rows = []
        for a, b, c in basis:
            r = Counter(images[a, b, c])
            r.subtract(images[b, c, a])
            rows.append({k: v for k, v in r.items() if v})
        return rows

    p_rank = linear_rank(pair)
    dim_vp = size - p_rank
    dim_image = linear_rank(pair, comm) - p_rank
    dim_inner = size - linear_rank(unshuffle, full)
    inclusion = linear_rank(pair, after_comm(unshuffle), after_comm(full)) == p_rank
    if not (dim_vp == expected == dim_image == dim_inner and inclusion):
        raise AssertionError(('ordinary relations', d, dim_vp, dim_image, dim_inner,
                              expected, inclusion))
    return dim_vp, dim_image, dim_inner


def period_count(n):
    return sum(n-12-4*a >= 0 and (n-12-4*a) % 6 == 0
               for a in range(n//4 + 1))


def verify(max_n=51):
    formal_checks()
    series = depth_three(max_n)
    print('weight   size   Q-rank  predicted     vp  image  inner   inclusion   expansion')
    for n in range(9, max_n+1, 2):
        d = (n-3)//2
        m = matrix(d)
        if m != direct_matrix(d):
            raise AssertionError(('projection mismatch', n))
        brown112_check(d, m)
        r = rank(m)
        os = sum(period_count(n-w) for w in range(3, n, 2))
        goal = comb(d-1, 2)-2*os
        vp, image, inner = ordinary_checks(d, os)
        if r != goal or r != series[n]:
            raise AssertionError(('rank mismatch', n, r, goal))
        print(f'{n:6} {len(m):6} {r:8} {goal:10} {vp:6} {image:6} {inner:6}   '
              'contained   matched')
    print('Brown (11.2) row reversal and depth-three series coefficients verified.')
    print('Finite checks only. See the proof for the argument in all weights.')


if __name__ == '__main__':
    verify()
