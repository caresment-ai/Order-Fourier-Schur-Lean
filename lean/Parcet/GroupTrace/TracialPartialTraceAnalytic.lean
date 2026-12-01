import Parcet.GroupTrace.TracialScalarPartialTrace
import Parcet.Analysis.PositiveMatrixBoundaryGrams
import Parcet.Analysis.TwoFactorTraceEndpoint
import Parcet.Analysis.QuarterSourceFactorization
import Parcet.Analysis.RegularizedGramScalar

/-!
# Spectral order and boundary moments for the represented partial trace

The concrete canonical partial trace is positive in the spectral order.
Scalar relative weights then balance its quadratic row and column
moments on the whole right boundary.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

local instance tracialPartialTraceAnalyticOperatorRealSMul : SMul ℝ (MatrixOperator G ι) :=
  ContinuousLinearMap.instSMul
local instance tracialPartialTraceAnalyticScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance tracialPartialTraceAnalyticScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _
local instance tracialPartialTraceAnalyticRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance tracialPartialTraceAnalyticRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _
local instance tracialPartialTraceAnalyticRangeOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) := StarOrderedRing.toIsOrderedAddMonoid

theorem representedScalarPartialTrace_monotone :
    Monotone (representedScalarPartialTrace (G := G) (ι := ι)) := by
  intro X Y hXY
  exact sub_nonneg.mp (positiveMatrix_nonneg (representedScalarPartialTrace_sub_posSemidef X Y hXY))

theorem represented_regularizedGram_eq
    (X : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    regularizedGram X δ = star X * X + (δ : ℂ) • 1 :=
  regularizedGram_eq_complex_smul X δ

theorem representedScalarPartialTrace_scalar_mul_rowGram
    (L : Matrix ι ι ℂ) (P : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace
      ((representedScalarMatrix L * P) * star (representedScalarMatrix L * P)) =
        L * representedScalarPartialTrace (P * star P) * star L := by
  calc
    _ = representedScalarPartialTrace
        (representedScalarMatrix L * (P * star P) * representedScalarMatrix (star L)) := by
      simp only [star_mul, ← representedScalarMatrix_star, mul_assoc]
    _ = _ := representedScalarPartialTrace_scalar_mul_scalar L (star L) (P * star P)

theorem representedScalarPartialTrace_mul_scalar_colGram
    (R : Matrix ι ι ℂ) (Q : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace
      (star (Q * representedScalarMatrix R) * (Q * representedScalarMatrix R)) =
        star R * representedScalarPartialTrace (star Q * Q) * R := by
  calc
    _ = representedScalarPartialTrace
        (representedScalarMatrix (star R) * (star Q * Q) * representedScalarMatrix R) := by
      simp only [star_mul, ← representedScalarMatrix_star, mul_assoc]
    _ = _ := representedScalarPartialTrace_scalar_mul_scalar (star R) R (star Q * Q)

theorem representedPartialTrace_relative_left_rowGram_le
    {a M : Matrix ι ι ℂ} (ha : a.PosDef) (hM : M.PosDef)
    (P : matrixActionRange (G := G) (ι := ι))
    (hP : representedScalarPartialTrace (P * star P) ≤ M ^ 8) (z : ℂ) (hz : z.re = 1) :
    representedScalarPartialTrace
      ((representedScalarMatrix (scaledExpFamily (CFC.log a) 4 z *
          scaledExpFamily (CFC.log M) (-4) z) * P) *
       star (representedScalarMatrix (scaledExpFamily (CFC.log a) 4 z *
          scaledExpFamily (CFC.log M) (-4) z) * P)) ≤ a ^ 8 := by
  rw [representedScalarPartialTrace_scalar_mul_rowGram]
  have h := conjugate_le_conjugate hP
    (star (scaledExpFamily (CFC.log a) 4 z * scaledExpFamily (CFC.log M) (-4) z))
  simpa only [star_star, positiveMatrix_relative_scaledExp_rowGram ha hM z hz] using h

theorem representedPartialTrace_relative_right_colGram_eq
    {M b : Matrix ι ι ℂ} (hM : M.PosDef) (hb : b.PosDef)
    (Q : matrixActionRange (G := G) (ι := ι))
    (hQ : representedScalarPartialTrace (star Q * Q) = M ^ 8) (z : ℂ) (hz : z.re = 1) :
    representedScalarPartialTrace
      (star (Q * representedScalarMatrix (scaledExpFamily (CFC.log M) (-4) z *
          scaledExpFamily (CFC.log b) 4 z)) *
       (Q * representedScalarMatrix (scaledExpFamily (CFC.log M) (-4) z *
          scaledExpFamily (CFC.log b) 4 z))) = b ^ 8 := by
  rw [representedScalarPartialTrace_mul_scalar_colGram, hQ,
    positiveMatrix_relative_scaledExp_colGram hM hb z hz]

theorem represented_trace_two_factor_bound_of_partial_moments [DecidableEq G]
    (P Q Y : matrixActionRange (G := G) (ι := ι)) {a b : Matrix ι ι ℂ}
    (ha : a.IsHermitian) (hb : b.IsHermitian)
    (hP : representedScalarPartialTrace (P * star P) ≤ a ^ 8)
    (hQ : representedScalarPartialTrace (star Q * Q) ≤ b ^ 8) :
    ‖representedTrace (P * Q * Y)‖ ≤ ‖Y‖ * schattenEight a ^ 4 * schattenEight b ^ 4 := by
  have hp := trace_re_monotone_of_starOrder
    (finiteMatrixTraceCLM (σ := ι)).toLinearMap finiteMatrixTraceCLM_positive hP
  have hq := trace_re_monotone_of_starOrder
    (finiteMatrixTraceCLM (σ := ι)).toLinearMap finiteMatrixTraceCLM_positive hQ
  change (Matrix.trace (representedScalarPartialTrace (P * star P))).re ≤ (Matrix.trace (a ^ 8)).re at hp
  change (Matrix.trace (representedScalarPartialTrace (star Q * Q))).re ≤ (Matrix.trace (b ^ 8)).re at hq
  rw [representedScalarPartialTrace_trace, ← schattenEight_pow_eight_of_isHermitian a ha] at hp
  rw [representedScalarPartialTrace_trace, ← schattenEight_pow_eight_of_isHermitian b hb] at hq
  have h := trace_two_factor_op_bound_of_moments
    (representedTraceCLM (G := G) (ι := ι)).toLinearMap representedTraceCLM_positive
    representedTraceCLM_cauchy_schwarz representedTrace_mul P Q Y hp hq
  change ‖representedTrace (P * Q * Y)‖ ≤ ‖Y‖ * Real.sqrt (schattenEight a ^ 8) *
    Real.sqrt (schattenEight b ^ 8) at h
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, pow_mul,
    Real.sqrt_sq (pow_nonneg (schattenEight_nonneg a) 4),
    Real.sqrt_sq (pow_nonneg (schattenEight_nonneg b) 4)] at h
  exact h

end Parcet.GroupTrace
