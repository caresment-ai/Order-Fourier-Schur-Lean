# Sharp-order Fourier–Schur comparison on free groups

Lean 4 formalization accompanying Carmen Esteban Mendoza's preprint,
[*Sharp-Order Fourier–Schur Comparison on Free-Group Balls*](https://doi.org/10.5281/zenodo.24664063)
(Zenodo, version 1.0). The global upper bound in Theorem 1 is the main
formal result in this repository.

Let $G$ be a free group on a finite alphabet, $B_N$ its word ball of
radius $N$, and $a : G \to \mathbb C$ a symbol supported in $B_N$.
Write $T_a$ for the Fourier multiplier with $T_a(\lambda(g)) =
a(g)\lambda(g)$ and $S_a$ for the Schur multiplier with matrix symbol
$(a(st^{-1}))_{s,t \in G}$. The Lean theorem proves, for $p=4$ and $p=4/3$,

$$
\|T_a\|_{\mathrm{cb},\,L^p(VN(G))}
\le \sqrt{2(N+1)}\,\|S_a\|_{\mathrm{cb},\,S^p(\ell_2(G))}.
$$

In Lean, the support hypothesis is
`∀ g, N < g.toWord.length → a g = 0`. The two bounds hold for arbitrary
complex-valued symbols satisfying it.

For free groups of finite rank $r \ge 2$, the matching lower bound for
the supremum of the Fourier-to-Schur cb norm ratio comes from C. Arhancet,
*Radial Schur multipliers on trees and quantitative Fourier–Schur separation*,
[arXiv:2610.30832v1](https://arxiv.org/abs/2610.30832v1),
Theorem 1.2 and Proposition 6.9. It applies already to radial symbols and
has exponent `|1 − 2/p|`, equal to `1/2` at both exponents here. Together
the two bounds give order `√N` for the radial and unrestricted suprema
as $N \to \infty$, uniformly in $r \ge 2$. The lower bound is an
external mathematical input to the sharp-order conclusion.

## Review the proof

Start with
[`Parcet.GroupTrace.d025_canonical_comparison`](lean/Parcet/GroupTrace/D025CanonicalComparison.lean#L67).
The [review guide](REVIEW.md) points to the exact norm definitions,
the two estimates, and the identifications needed to read the theorem
in classical notation.

## Reproduce the verification

Reviewers may download or clone the source, compile the Lean project locally,
and run the axiom audit to check the proofs. [Review permission and third-party terms](LICENSE).

Install [Elan](https://github.com/leanprover/elan), then run these commands
from the repository root. Lean 4.19.0 is selected by
[`lean-toolchain`](lean/lean-toolchain); the exact Mathlib revision and its
transitive packages are recorded in [`lake-manifest.json`](lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The optional cache step fetches upstream Mathlib build artifacts. If it is
unavailable, run `lake build` directly to build the dependencies from source.
The build always compiles the project modules from source in a fresh
checkout. The [audit](lean/Audit.lean) checks every declaration that Lean
marks as safe in those modules, including private declarations. The only
allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
It also prints the axiom dependencies of the combined theorem and both
component estimates. The [GitHub Actions workflow](.github/workflows/verify.yml)
runs the build and audit in a fresh checkout, with a source build as
a fallback if the Mathlib cache is unavailable.

The provenance and license of the regular-representation and trace code
adapted from `openai/math` are recorded [here](lean/third_party/openai-math/README.md).
