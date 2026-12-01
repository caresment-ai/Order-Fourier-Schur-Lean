import Parcet.Analysis.InverseQuarterFamily
import Parcet.Analysis.ScaledExpConjugationNorm
import Parcet.Analysis.RegularizedQuadraticPolynomials
import Parcet.GroupTrace.TracialPartialTraceAnalytic
import Parcet.GroupTrace.RepresentedRelativeTraceEndpoint

/-!
# Exact and continuous marginals of the inverse quarter family

Imaginary scalar phases leave the two scalar marginal operator norms
unchanged. The remaining dependence on the source regularization is
polynomial before taking norms. No continuity of a varying logarithm
or fractional matrix root is used for the boundary limit.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] finiteMatrixCStarAlgebra

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

local instance inverseQuarterMomentsDecidable : DecidableEq G := Classical.decEq G
local instance inverseQuarterMomentsRangeCStar :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance inverseQuarterMomentsRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance inverseQuarterMomentsRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _
local instance inverseQuarterMomentsScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance inverseQuarterMomentsScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- The row marginal on the real point of the right boundary. -/
def representedInverseRowMoment (a : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) : Matrix ι ι ℂ :=
  scaledExpFamily (CFC.log a) (-4) 1 *
    representedScalarPartialTrace (G := G) (ι := ι) (U * regularizedGram U δ * star U) *
      star (scaledExpFamily (CFC.log a) (-4) 1)

/-- The column marginal on the real point of the right boundary. -/
def representedInverseColMoment (b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) : Matrix ι ι ℂ :=
  star (scaledExpFamily (CFC.log b) (-4) 1) *
    representedScalarPartialTrace (G := G) (ι := ι) ((regularizedGram U δ) ^ 2) *
      scaledExpFamily (CFC.log b) (-4) 1

theorem representedInverseLeftFactor_marginal_norm (a : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    (z : ℂ) (hz : z.re = 1) :
    ‖representedScalarPartialTrace (G := G) (ι := ι)
      (inverseQuarterLeftFactor (representedScalarMatrix (G := G) (CFC.log a)) U δ z *
        star (inverseQuarterLeftFactor (representedScalarMatrix (G := G) (CFC.log a)) U δ z))‖ =
      ‖representedInverseRowMoment a U δ‖ := by
  rw [inverseQuarterLeftFactor_rowGram _ U hδ z hz,
    representedScalarMatrix_scaledExpFamily, ← representedScalarMatrix_star,
    representedScalarPartialTrace_scalar_mul_scalar,
    scaledExpFamily_rowCongruence_norm _ (finiteMatrixLog_selfAdjoint a), hz]
  rfl

theorem representedInverseRightFactor_marginal_norm (b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) (δ : ℝ)
    (z : ℂ) (hz : z.re = 1) :
    ‖representedScalarPartialTrace (G := G) (ι := ι)
      (star (inverseQuarterRightFactor (representedScalarMatrix (G := G) (CFC.log b)) U δ z) *
        inverseQuarterRightFactor (representedScalarMatrix (G := G) (CFC.log b)) U δ z)‖ =
      ‖representedInverseColMoment b U δ‖ := by
  rw [inverseQuarterRightFactor_colGram, representedScalarMatrix_scaledExpFamily,
    ← representedScalarMatrix_star, representedScalarPartialTrace_scalar_mul_scalar,
    scaledExpFamily_colCongruence_norm _ (finiteMatrixLog_selfAdjoint b), hz]
  rfl

theorem representedInverseRowMoment_continuous (a : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    Continuous (representedInverseRowMoment a U) := by
  unfold representedInverseRowMoment
  simp_rw [regularized_source_row_moment_expand, representedScalarPartialTrace_add,
    representedScalarPartialTrace_smul]
  fun_prop

theorem representedInverseColMoment_continuous (b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    Continuous (representedInverseColMoment b U) := by
  unfold representedInverseColMoment
  simp_rw [regularized_source_col_moment_expand, representedScalarPartialTrace_add,
    representedScalarPartialTrace_smul, representedScalarPartialTrace_one]
  fun_prop

@[simp] theorem representedInverseRowMoment_zero (a : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    representedInverseRowMoment a U 0 =
      scaledExpFamily (CFC.log a) (-4) 1 *
        representedScalarPartialTrace (G := G) (ι := ι) ((U * star U) ^ 2) *
          star (scaledExpFamily (CFC.log a) (-4) 1) := by
  simp only [representedInverseRowMoment, regularized_source_row_moment_expand,
    Complex.ofReal_zero, zero_smul, add_zero]

@[simp] theorem representedInverseColMoment_zero (b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    representedInverseColMoment b U 0 =
      star (scaledExpFamily (CFC.log b) (-4) 1) *
        representedScalarPartialTrace (G := G) (ι := ι) ((star U * U) ^ 2) *
          scaledExpFamily (CFC.log b) (-4) 1 := by
  simp only [representedInverseColMoment, regularized_source_col_moment_expand,
    Complex.ofReal_zero, zero_smul, add_zero, zero_mul]

/-- A strictly positive bound for every positive regularization. -/
def representedInverseQuarterCost (a b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) : ℝ :=
  Real.sqrt ‖representedInverseRowMoment a U δ‖ *
    Real.sqrt ‖representedInverseColMoment b U δ‖ + δ

theorem representedInverseQuarterCost_continuous (a b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    Continuous (representedInverseQuarterCost a b U) :=
  (((representedInverseRowMoment_continuous a U).norm.sqrt).mul
    ((representedInverseColMoment_continuous b U).norm.sqrt)).add continuous_id

theorem representedInverseQuarterCost_pos (a b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ) :
    0 < representedInverseQuarterCost a b U δ :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ

end Parcet.GroupTrace
