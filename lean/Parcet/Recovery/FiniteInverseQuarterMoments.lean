import Parcet.Analysis.InverseQuarterFamily
import Parcet.Analysis.ScaledExpConjugationNorm
import Parcet.Analysis.RegularizedQuadraticPolynomials
import Parcet.Recovery.ScalarPartialTraceAnalytic
import Parcet.GroupTrace.TracialInverseQuarterZero

/-!
# Exact and continuous marginals of the inverse quarter family

Imaginary scalar phases leave the two scalar marginal operator norms
unchanged. The remaining dependence on the source regularization is
polynomial before taking norms. No continuity of a varying logarithm
or fractional matrix root is used for the boundary limit.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] finiteMatrixCStarAlgebra

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

local instance inverseQuarterMomentsRangeCStar :
    CStarAlgebra (Matrix (A × ι) (A × ι) ℂ) := inferInstance
local instance inverseQuarterMomentsRangeOrder :
    PartialOrder (Matrix (A × ι) (A × ι) ℂ) := CStarAlgebra.spectralOrder _
local instance inverseQuarterMomentsRangeStarOrder :
    StarOrderedRing (Matrix (A × ι) (A × ι) ℂ) := CStarAlgebra.spectralOrderedRing _
local instance inverseQuarterMomentsScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance inverseQuarterMomentsScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

theorem scalarBlockLift_star (L : Matrix ι ι ℂ) :
    star (scalarBlockLift (A := A) L) = scalarBlockLift (A := A) (star L) := by
  exact (map_star (scalarBlockLiftStarAlgHom (A := A) (ι := ι)) L).symm

/-- The row marginal on the real point of the right boundary. -/
def finiteInverseRowMoment (a : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) : Matrix ι ι ℂ :=
  scaledExpFamily (CFC.log a) (-4) 1 *
    scalarPartialTrace (A := A) (U * regularizedGram U δ * star U) *
      star (scaledExpFamily (CFC.log a) (-4) 1)

/-- The column marginal on the real point of the right boundary. -/
def finiteInverseColMoment (b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) : Matrix ι ι ℂ :=
  star (scaledExpFamily (CFC.log b) (-4) 1) *
    scalarPartialTrace (A := A) ((regularizedGram U δ) ^ 2) *
      scaledExpFamily (CFC.log b) (-4) 1

theorem finiteInverseLeftFactor_marginal_norm (a : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ)
    (z : ℂ) (hz : z.re = 1) :
    ‖scalarPartialTrace (A := A)
      (inverseQuarterLeftFactor (scalarBlockLift (A := A) (CFC.log a)) U δ z *
        star (inverseQuarterLeftFactor (scalarBlockLift (A := A) (CFC.log a)) U δ z))‖ =
      ‖finiteInverseRowMoment a U δ‖ := by
  rw [inverseQuarterLeftFactor_rowGram _ U hδ z hz,
    scaledExpFamily_scalarBlockLift, scalarBlockLift_star,
    scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul,
    scaledExpFamily_rowCongruence_norm _ (finiteMatrixLog_selfAdjoint a), hz]
  rfl

theorem finiteInverseRightFactor_marginal_norm (b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ)
    (z : ℂ) (hz : z.re = 1) :
    ‖scalarPartialTrace (A := A)
      (star (inverseQuarterRightFactor (scalarBlockLift (A := A) (CFC.log b)) U δ z) *
        inverseQuarterRightFactor (scalarBlockLift (A := A) (CFC.log b)) U δ z)‖ =
      ‖finiteInverseColMoment b U δ‖ := by
  rw [inverseQuarterRightFactor_colGram, scaledExpFamily_scalarBlockLift,
    scalarBlockLift_star, scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul,
    scaledExpFamily_colCongruence_norm _ (finiteMatrixLog_selfAdjoint b), hz]
  rfl

theorem finiteInverseRowMoment_continuous (a : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    Continuous (finiteInverseRowMoment a U) := by
  unfold finiteInverseRowMoment
  simp_rw [regularized_source_row_moment_expand, scalarPartialTrace_add,
    scalarPartialTrace_smul]
  fun_prop

theorem finiteInverseColMoment_continuous (b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    Continuous (finiteInverseColMoment b U) := by
  unfold finiteInverseColMoment
  simp_rw [regularized_source_col_moment_expand, scalarPartialTrace_add,
    scalarPartialTrace_smul, scalarPartialTrace_one]
  fun_prop

@[simp] theorem finiteInverseRowMoment_zero (a : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    finiteInverseRowMoment a U 0 =
      scaledExpFamily (CFC.log a) (-4) 1 *
        scalarPartialTrace (A := A) ((U * star U) ^ 2) *
          star (scaledExpFamily (CFC.log a) (-4) 1) := by
  simp only [finiteInverseRowMoment, regularized_source_row_moment_expand,
    Complex.ofReal_zero, zero_smul, add_zero]

@[simp] theorem finiteInverseColMoment_zero (b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    finiteInverseColMoment b U 0 =
      star (scaledExpFamily (CFC.log b) (-4) 1) *
        scalarPartialTrace (A := A) ((star U * U) ^ 2) *
          scaledExpFamily (CFC.log b) (-4) 1 := by
  simp only [finiteInverseColMoment, regularized_source_col_moment_expand,
    Complex.ofReal_zero, zero_smul, add_zero, zero_mul]

/-- A strictly positive bound for every positive regularization. -/
def finiteInverseQuarterCost (a b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) : ℝ :=
  Real.sqrt ‖finiteInverseRowMoment a U δ‖ *
    Real.sqrt ‖finiteInverseColMoment b U δ‖ + δ

theorem finiteInverseQuarterCost_continuous (a b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    Continuous (finiteInverseQuarterCost a b U) :=
  (((finiteInverseRowMoment_continuous a U).norm.sqrt).mul
    ((finiteInverseColMoment_continuous b U).norm.sqrt)).add continuous_id

theorem finiteInverseQuarterCost_pos (a b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    0 < finiteInverseQuarterCost a b U δ :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ

end Parcet.Recovery
