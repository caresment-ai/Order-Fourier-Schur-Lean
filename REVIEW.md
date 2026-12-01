# Guide to the formal proof

The [main theorem](lean/Parcet/GroupTrace/D025CanonicalComparison.lean#L67)
is a conjunction. Its only analytic hypothesis is the vanishing of the
symbol outside the word ball. Finiteness and decidable equality of the
generator alphabet are Lean typeclass assumptions.

| What to inspect | Lean declarations |
| --- | --- |
| The $p=4$ Fourier and Schur cb norms and upper bound | [`canonicalFourierCbNorm`, `freeBallCanonicalSchurCbNorm`, `d025_canonical_four_comparison`](lean/Parcet/GroupTrace/TracialCalderonFourier.lean#L98) |
| The $p=4$ estimate using only the compression to $B_N \times B_N$ | [`canonicalFourierCbNorm_le_localSchur`](lean/Parcet/GroupTrace/TracialCalderonFourier.lean#L116) |
| The $p=4/3$ estimate for the word-ball corner | [`representedFullDualFourierCbNorm_le_localSchur`](lean/Parcet/GroupTrace/TracialFullDualMatrixFourier.lean#L204), [finite Schur norm identification](lean/Parcet/Recovery/FiniteSchurCanonicalDuality.lean#L70) |
| The $p=4/3$ Fourier cb norm | [`representedFullDualFourierCbNorm`](lean/Parcet/GroupTrace/TracialFullDualMatrixFourier.lean#L181) |
| The $p=4/3$ Schur cb norm and upper bound | [`freeBallCanonicalSchurFourThirdCbNorm`, `d025_canonical_fourThird_comparison`](lean/Parcet/GroupTrace/D025CanonicalComparison.lean#L38) |
| The complete Calderón quotient and its vanishing-boundary convention | [`CalderonInterpolation`](lean/Parcet/Analysis/CalderonInterpolation.lean#L64), [`calderonInterpolation_norm_lt_iff_vanishing`](lean/Parcet/Analysis/CalderonVanishingNorm.lean#L37) |
| The $L^4$ isometry onto the full quotient and the $L^{4/3}$ full-dual matrix norm identity | [`representedTracialCalderonEquiv`](lean/Parcet/GroupTrace/TracialCalderonIdentification.lean#L132), [`representedFullDualMatrixSpace_norm_eq_calderon`](lean/Parcet/GroupTrace/TracialCalderonFullDual.lean#L140) |

The estimates correspond to Theorem 1 of the [preprint](https://doi.org/10.5281/zenodo.24664063). The word-cut argument is in Sections 2–4 and the scope of its formal verification is described in Section 7.

The represented free-group von Neumann algebra uses the left regular
representation. The $p=4$ Fourier amplification acts on the independent
Calderón quotient at every matrix size. To compare it with the original
multiplier, see
[`canonicalFourierAmplification_core`](lean/Parcet/GroupTrace/TracialCalderonFourier.lean#L65).
The Fourier norm takes the supremum of these operator norms over the matrix
sizes. On the Schur side the global operators use the canonical finite-corner
matrix norms on the complete Schatten carriers. Their cb norms agree with
the corresponding finite-test suprema.

At $p=4/3$ the matrix spaces are those of the full dual, with the transpose
explicit in the tracial coordinates. The equality of the two Schur cb
norms is formalized by
[`freeBallCanonicalSchurCbNorm_duality`](lean/Parcet/GroupTrace/D025CanonicalComparison.lean#L60).
On the Fourier side, the dual realization and its norm bound are in
[`TracialFullDualMatrixFourier.lean`](lean/Parcet/GroupTrace/TracialFullDualMatrixFourier.lean).

To follow the upper-bound argument, work back from the local estimate to
[`TracialL4SandwichComparison.lean`](lean/Parcet/GroupTrace/TracialL4SandwichComparison.lean)
and the word-cut and fourth-moment estimates in
[`ConcreteCutInterpolation.lean`](lean/Parcet/GroupTrace/ConcreteCutInterpolation.lean)
and [`WordGramFreeGroup.lean`](lean/Parcet/Recovery/WordGramFreeGroup.lean).
The proof uses the support of the symbol for the word-ball cut. The input
operator to the Fourier multiplier can have frequencies outside the ball.

For sharpness, read [Arhancet, Theorem 1.2 and Proposition 6.9](https://arxiv.org/pdf/2610.30832v1).
The lower bound uses a radial test symbol. The Fourier cb norm dominates
the level-one norm used for that lower estimate, and the Schur cb norm stays
bounded on the test family. This supplies the other half of the two-sided
asymptotic comparison in the README.
