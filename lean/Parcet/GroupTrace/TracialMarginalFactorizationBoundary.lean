import Parcet.GroupTrace.TracialPartialTraceAnalytic
import Parcet.GroupTrace.RepresentedRelativeTraceEndpoint

/-!
# The actual tracial endpoint for scalar marginal factorization

The two factors of the regularized source have scalar moments balanced
by the concrete eighth-root margins. This gives the constant right
trace endpoint with all imaginary exponential phases included.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance tracialMarginalFactorizationBoundaryOperatorRealSMul : SMul ℝ (MatrixOperator G ι) :=
  ContinuousLinearMap.instSMul
local instance tracialMarginalFactorizationBoundaryScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance tracialMarginalFactorizationBoundaryScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _
local instance tracialMarginalFactorizationBoundaryRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance tracialMarginalFactorizationBoundaryRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _
local instance tracialMarginalFactorizationBoundaryRangeOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) := StarOrderedRing.toIsOrderedAddMonoid

omit [DecidableEq G] in
theorem represented_quarterSourceRightHalf_partialTrace_le
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    {M : Matrix ι ι ℂ}
    (hM : M ^ 8 = representedScalarPartialTrace ((X * star X + (δ : ℂ) • 1) ^ 2))
    (z : ℂ) (hz : z.re = 1) :
    representedScalarPartialTrace
      (quarterSourceRightHalf X (CFC.log (regularizedGram X δ)) z *
        star (quarterSourceRightHalf X (CFC.log (regularizedGram X δ)) z)) ≤ M ^ 8 := by
  have h := representedScalarPartialTrace_monotone (G := G) (ι := ι)
    (quarterSourceRightHalf_rowGram_le X hδ z hz)
  simpa only [represented_regularizedGram_eq, star_star, ← hM] using h

omit [DecidableEq G] in
theorem represented_regularizedGram_partialTrace_colGram
    (X : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) {M : Matrix ι ι ℂ}
    (hM : M ^ 8 = representedScalarPartialTrace ((star X * X + (δ : ℂ) • 1) ^ 2)) :
    representedScalarPartialTrace (star (regularizedGram X δ) * regularizedGram X δ) = M ^ 8 := by
  rw [(regularizedGram_selfAdjoint X δ).star_eq, ← pow_two, represented_regularizedGram_eq, ← hM]

omit [DecidableEq G] in
def representedMarginalBoundaryLeft (a M : Matrix ι ι ℂ)
    (X : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) (z : ℂ) :
    matrixActionRange (G := G) (ι := ι) :=
  representedScalarMatrix (G := G) (scaledExpFamily (CFC.log a) 4 z *
    scaledExpFamily (CFC.log M) (-4) z) *
    quarterSourceRightHalf X (CFC.log (regularizedGram X δ)) z

omit [DecidableEq G] in
def representedMarginalBoundaryRight (N b : Matrix ι ι ℂ)
    (X : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) (z : ℂ) :
    matrixActionRange (G := G) (ι := ι) :=
  regularizedGram X δ * representedScalarMatrix (G := G)
    (scaledExpFamily (CFC.log N) (-4) z * scaledExpFamily (CFC.log b) 4 z)

omit [DecidableEq G] in
theorem representedMarginalBoundaryLeft_partialTrace_le
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    {a M : Matrix ι ι ℂ} (ha : a.PosDef) (hM : M.PosDef)
    (hMl : M ^ 8 = representedScalarPartialTrace ((X * star X + (δ : ℂ) • 1) ^ 2))
    (z : ℂ) (hz : z.re = 1) :
    representedScalarPartialTrace
      (representedMarginalBoundaryLeft a M X δ z * star (representedMarginalBoundaryLeft a M X δ z)) ≤
        a ^ 8 :=
  representedPartialTrace_relative_left_rowGram_le (G := G) (ι := ι) ha hM _
    (represented_quarterSourceRightHalf_partialTrace_le (G := G) (ι := ι) X hδ hMl z hz) z hz

omit [DecidableEq G] in
theorem representedMarginalBoundaryRight_partialTrace_eq
    (X : matrixActionRange (G := G) (ι := ι)) (δ : ℝ)
    {N b : Matrix ι ι ℂ} (hN : N.PosDef) (hb : b.PosDef)
    (hNr : N ^ 8 = representedScalarPartialTrace ((star X * X + (δ : ℂ) • 1) ^ 2))
    (z : ℂ) (hz : z.re = 1) :
    representedScalarPartialTrace
      (star (representedMarginalBoundaryRight N b X δ z) * representedMarginalBoundaryRight N b X δ z) =
        b ^ 8 :=
  representedPartialTrace_relative_right_colGram_eq (G := G) (ι := ι) hN hb _
    (represented_regularizedGram_partialTrace_colGram (G := G) (ι := ι) X δ hNr) z hz

omit [DecidableEq G] in
theorem represented_relativeWeight_marginal_factorization
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    (a M N b : Matrix ι ι ℂ) (z : ℂ) :
    relativeWeightFamily (A := matrixActionRange (G := G) (ι := ι))
      (representedScalarMatrix (CFC.log a)) (representedScalarMatrix (CFC.log M))
      (representedScalarMatrix (CFC.log N)) (representedScalarMatrix (CFC.log b)) z
      (quarterSourceFamily X (CFC.log (regularizedGram X δ)) z) =
      representedMarginalBoundaryLeft a M X δ z * representedMarginalBoundaryRight N b X δ z := by
  rw [represented_relativeWeightFamily_eq_scalarSandwich (G := G) (ι := ι),
    representedScalarSandwich_eq_mul (G := G)]
  simp only [representedMarginalBoundaryLeft, representedMarginalBoundaryRight,
    quarterSourceFamily_regularized_factor X hδ z, mul_assoc]

theorem represented_relativeWeight_partialTrace_endpoint
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    {a M N b : Matrix ι ι ℂ}
    (ha : a.PosDef) (hM : M.PosDef) (hN : N.PosDef) (hb : b.PosDef)
    (hMl : M ^ 8 = representedScalarPartialTrace ((X * star X + (δ : ℂ) • 1) ^ 2))
    (hNr : N ^ 8 = representedScalarPartialTrace ((star X * X + (δ : ℂ) • 1) ^ 2))
    (z : ℂ) (hz : z.re = 1) (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (G := G) (ι := ι)
      (relativeWeightFamily (A := matrixActionRange (G := G) (ι := ι))
        (representedScalarMatrix (CFC.log a)) (representedScalarMatrix (CFC.log M))
        (representedScalarMatrix (CFC.log N)) (representedScalarMatrix (CFC.log b)) z
        (quarterSourceFamily X (CFC.log (regularizedGram X δ)) z) * Y)‖ ≤
      ‖Y‖ * (schattenEight a ^ 4 * schattenEight b ^ 4) := by
  rw [represented_relativeWeight_marginal_factorization X hδ a M N b z]
  simpa only [mul_assoc] using
    represented_trace_two_factor_bound_of_partial_moments (G := G) (ι := ι)
      (representedMarginalBoundaryLeft a M X δ z) (representedMarginalBoundaryRight N b X δ z)
      Y ha.isHermitian hb.isHermitian
      (representedMarginalBoundaryLeft_partialTrace_le X hδ ha hM hMl z hz)
      (representedMarginalBoundaryRight_partialTrace_eq X δ hN hb hNr z hz).le

end Parcet.GroupTrace
