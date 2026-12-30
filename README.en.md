# Brown's matrix rank formula in depth three

[中文](README.md) · **English** · [Specification](Spec/Statement.lean) · [Main theorems](BrownComplete.lean) · [Single file](single/BrownDepthThree.lean) · [Review](review/README.md) · [Apache-2.0 license](LICENSE)

For every weight $`N`$, let $`C_{N,3}`$ be the matrix indexed by **ordered triples of odd integers at least 3** with sum $`N`$. This Lean 4 project proves the identity

```math
\begin{aligned}
\sum_{N\ge0}\mathrm{rank}_{\mathbb{Q}}(C_{N,3})t^N
&= [y^3]\frac{1}{1-O(t)y+S(t)y^2}\\[0pt]
&= O(t)^3-2O(t)S(t),
\end{aligned}
```

where $`O(t)=t^3/(1-t^2)`$ and $`S(t)=t^{12}/((1-t^4)(1-t^6))`$.

This is the depth-three matrix prediction after [Brown's equation (11.3)](https://arxiv.org/pdf/1301.3053#page=32), also the matrix part of [Dietze, Manai, Nöbel and Wagner, Conjecture 1.2](https://arxiv.org/pdf/1708.07210#page=2). The formalization covers the rational matrix problem. Higher depths, the construction of motivic spaces and numerical multiple zeta value independence lie outside its scope. We make no priority claim.

## Reproduce the proof

Start at the repository root with Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. The [toolchain](lean-toolchain) selects Lean 4.35.0-rc3 and the [manifest](lake-manifest.json) pins mathlib and its dependencies. The first build requires network access.

```sh
lake exe cache get
lake build
lake env python3 -B review/audit.py
python3 -B verify.py
```

The default build compiles 58 main modules and 2 specification modules with warnings treated as errors. The [audit](review/audit.py) checks 62 named axiom reports, compares the standalone proof to its sources, compiles it and runs [two additional checks](review/Check.lean) against the independent definition. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The last command uses exact integer arithmetic to compare constructions and ranks at the odd weights from 9 through 51.

For an additional kernel replay and optional proof export, run the following after the build. The export path must be new. The export step needs the six checker binaries listed in [CheckExport.py](CheckExport.py).

```sh
lake env leanchecker -v --fresh BrownAudit
lake env leanchecker -v --fresh Spec.Match
lake env python3 -B -u CheckExport.py --module Spec.Match --out /tmp/brown-depth-three-export
```

The [review report](review/README.md) distinguishes the clean rebuilds from the original [verification logs](verification.txt). [GitHub Actions](.github/workflows/verify.yml) runs the build and audit. A manual workflow run also replays `Spec.Match` from an empty kernel.

## What to inspect

1. [Spec/Statement.lean](Spec/Statement.lean) imports only mathlib. It specifies the sum over omitted positions in [Brown's equation (11.2)](https://arxiv.org/pdf/1301.3053#page=31), forms the nested polynomial and takes its coefficients. Brown's positive parts sum to $`M`$, so their weight is **$`N=2M+3`$**.
2. [Spec/Match.lean](Spec/Match.lean) proves the entry comparison and `BrownSpec.solved`. In the [matrix product convention](https://arxiv.org/pdf/1708.07210#page=5) the outermost insertion comes first. [BrownNested.lean](BrownNested.lean) reverses each row triple and leaves the column order unchanged.
3. [BrownRank.lean](BrownRank.lean) proves that retaining just the monomials with three strictly positive even exponents preserves the kernel of the full triple action. The [boundary argument](BrownBoundary.lean) and [four-variable vanishing lemma](BrownTorus.lean) are central to the [projection proof](BrownProjection.lean).
4. [BrownComplete.lean](BrownComplete.lean) proves `depth_three_kernel` for row vectors acting on the right by the matrix. With $`V`$ spanned by one letter of each odd weight at least 3 and $`P`$ the restricted even period polynomials, this **left kernel** is $`(V\otimes P)_N\oplus(P\otimes V)_N`$. The subspaces use coefficient coordinates, as characterized in [BrownSplit.lean](BrownSplit.lean). [The extra checks](review/Check.lean) also test membership on vectors in Brown's coordinates.

At $`N=2n+9`$ the rank is

```math
\binom{n+2}{2}-2\thinspace \left|\lbrace (b,c)\in\mathbb{Z}_{\ge0}^2:2b+3c+3\le n\rbrace\right|.
```

For example, weight 15 has ten rows and two independent relations, giving rank eight. For even weights and weights below nine the index set is empty.

## How the three intermediate results fit together

Write $`D_n`$ for the lattice-point count above, $`P_n=(V\otimes P)_N`$ and $`I_n`$ for the kernel of the unprojected triple action on the degree-three Lie component. For $`j(v\otimes p)=[v,p]`$, the proof establishes

```math
D_n\leq\dim P_n=\dim j(P_n)\leq\dim I_n\leq D_n.
```

[Interpolation](BrownLower.lean) gives the first bound. [Injectivity](BrownInjection.lean) follows from two period expansions and a [maximum modulus estimate](BrownMaximum.lean). [Inclusion](BrownInclude.lean) and the [upper bound](BrownLie.lean) then force equality. This constructs all three fields of `OrdinaryResults` without an external theorem about period polynomials or motivic spaces.

[Tasaka, Proposition 3.1](https://www.math.okayama-u.ac.jp/mjou/mjou64/_05_tasaka.pdf#page=7) gives the inclusion of the adjacent period relations in the left kernel. [Li, Proposition 7.4](https://arxiv.org/pdf/1710.06135#page=24) gives a conditional argument. [Ilin and Ono](https://arxiv.org/abs/2610.19309) study related ternary polynomials. The [Chinese exposition](Proof.zh.pdf) develops the proof used here, with [editable source](Proof.zh.md).

## Sources and citation

- **Matrix problem.** Brown defines the matrix in [§11, equation (11.2), p. 31](https://arxiv.org/pdf/1301.3053v2#page=31). The rank prediction follows [equation (11.3), p. 32](https://arxiv.org/pdf/1301.3053v2#page=32). [Dietze, Manai, Nöbel and Wagner, Conjecture 1.2, p. 2](https://arxiv.org/pdf/1708.07210v2#page=2) state both the dimension and the rank predictions. The Lean result covers the rational matrix rank in depth three.
- **Proof and citation.** The [BibTeX entries](CITATIONS.bib) distinguish the Chinese manuscript from the software. [CITATION.cff](CITATION.cff) identifies the project and its maintainer Souldssr. Give the release or commit and the relevant declaration, such as [`BrownSpec.solved`](Spec/Match.lean). The [review report](review/README.md) describes AI assistance with the review, additional tests and release materials.

[Download v1.1.0 and checksums](https://github.com/Souldssr/brown-depth-three-lean/releases/tag/v1.1.0) · [GitHub math and pre-push checks](GITHUB_MATH.md)

## License

Copyright 2026 Souldssr

The code and documentation in this repository are licensed under the [Apache License 2.0](LICENSE) (`Apache-2.0`).
