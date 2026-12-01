import Parcet.Recovery.ScalarPartialTraceAnalytic
import Parcet.Analysis.PositiveMatrixBoundaryGrams
import Parcet.Analysis.TwoFactorTraceEndpoint

/-!
# Quadratic boundary moments from scalar marginals

The normalized relative weights balance the partial row and column
moments exactly. Their full trace pairing is then bounded by the scalar
Schatten eight fourth powers.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

local instance partialTraceBoundaryMomentsSpectralOrder
    {n : Type*} [Fintype n] [DecidableEq n] : PartialOrder (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrder _

local instance partialTraceBoundaryMomentsStarOrderedRing
    {n : Type*} [Fintype n] [DecidableEq n] : StarOrderedRing (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrderedRing _

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι]

omit [DecidableEq ι] in
theorem scalarPartialTrace_lift_mul_rowGram
    (L : Matrix ι ι ℂ) (P : Matrix (A × ι) (A × ι) ℂ) :
    scalarPartialTrace ((scalarBlockLift L * P) * star (scalarBlockLift L * P)) =
      L * scalarPartialTrace (P * star P) * star L := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    scalarBlockLift_conjTranspose]
  calc
    _ = scalarPartialTrace
        (scalarBlockLift L * (P * P.conjTranspose) * scalarBlockLift L.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul]

omit [DecidableEq ι] in
theorem scalarPartialTrace_mul_lift_colGram
    (R : Matrix ι ι ℂ) (Q : Matrix (A × ι) (A × ι) ℂ) :
    scalarPartialTrace (star (Q * scalarBlockLift R) * (Q * scalarBlockLift R)) =
      star R * scalarPartialTrace (star Q * Q) * R := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    scalarBlockLift_conjTranspose]
  calc
    _ = scalarPartialTrace
        (scalarBlockLift R.conjTranspose * (Q.conjTranspose * Q) * scalarBlockLift R) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul]

theorem partialTrace_relative_left_rowGram_le
    {a M : Matrix ι ι ℂ} (ha : a.PosDef) (hM : M.PosDef)
    (P : Matrix (A × ι) (A × ι) ℂ)
    (hP : scalarPartialTrace (P * star P) ≤ M ^ 8) (z : ℂ) (hz : z.re = 1) :
    scalarPartialTrace
      ((scalarBlockLift (scaledExpFamily (CFC.log a) 4 z *
          scaledExpFamily (CFC.log M) (-4) z) * P) *
       star (scalarBlockLift (scaledExpFamily (CFC.log a) 4 z *
          scaledExpFamily (CFC.log M) (-4) z) * P)) ≤ a ^ 8 := by
  rw [scalarPartialTrace_lift_mul_rowGram]
  have h := conjugate_le_conjugate hP
    (star (scaledExpFamily (CFC.log a) 4 z * scaledExpFamily (CFC.log M) (-4) z))
  simpa only [star_star, positiveMatrix_relative_scaledExp_rowGram ha hM z hz] using h

theorem partialTrace_relative_right_colGram_eq
    {M b : Matrix ι ι ℂ} (hM : M.PosDef) (hb : b.PosDef)
    (Q : Matrix (A × ι) (A × ι) ℂ)
    (hQ : scalarPartialTrace (star Q * Q) = M ^ 8) (z : ℂ) (hz : z.re = 1) :
    scalarPartialTrace
      (star (Q * scalarBlockLift (scaledExpFamily (CFC.log M) (-4) z *
          scaledExpFamily (CFC.log b) 4 z)) *
       (Q * scalarBlockLift (scaledExpFamily (CFC.log M) (-4) z *
          scaledExpFamily (CFC.log b) 4 z))) = b ^ 8 := by
  rw [scalarPartialTrace_mul_lift_colGram, hQ,
    positiveMatrix_relative_scaledExp_colGram hM hb z hz]

theorem matrix_trace_two_factor_bound_of_partial_moments
    (P Q Y : Matrix (A × ι) (A × ι) ℂ) {a b : Matrix ι ι ℂ}
    (ha : a.IsHermitian) (hb : b.IsHermitian)
    (hP : scalarPartialTrace (P * star P) ≤ a ^ 8)
    (hQ : scalarPartialTrace (star Q * Q) ≤ b ^ 8) :
    ‖Matrix.trace (P * Q * Y)‖ ≤ ‖Y‖ * schattenEight a ^ 4 * schattenEight b ^ 4 := by
  have hp := trace_re_monotone_of_starOrder
    (finiteMatrixTraceCLM (σ := ι)).toLinearMap finiteMatrixTraceCLM_positive hP
  have hq := trace_re_monotone_of_starOrder
    (finiteMatrixTraceCLM (σ := ι)).toLinearMap finiteMatrixTraceCLM_positive hQ
  change (Matrix.trace (scalarPartialTrace (P * star P))).re ≤ (Matrix.trace (a ^ 8)).re at hp
  change (Matrix.trace (scalarPartialTrace (star Q * Q))).re ≤ (Matrix.trace (b ^ 8)).re at hq
  rw [scalarPartialTrace_trace, ← schattenEight_pow_eight_of_isHermitian a ha] at hp
  rw [scalarPartialTrace_trace, ← schattenEight_pow_eight_of_isHermitian b hb] at hq
  have h := trace_two_factor_op_bound_of_moments
    (finiteMatrixTraceCLM (σ := A × ι)).toLinearMap finiteMatrixTraceCLM_positive
    finiteMatrixTraceCLM_cauchy_schwarz (fun X Y => Matrix.trace_mul_comm X Y) P Q Y hp hq
  change ‖Matrix.trace (P * Q * Y)‖ ≤ ‖Y‖ * Real.sqrt (schattenEight a ^ 8) *
    Real.sqrt (schattenEight b ^ 8) at h
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, pow_mul,
    Real.sqrt_sq (pow_nonneg (schattenEight_nonneg a) 4),
    Real.sqrt_sq (pow_nonneg (schattenEight_nonneg b) 4)] at h
  exact h

end Parcet.Recovery
