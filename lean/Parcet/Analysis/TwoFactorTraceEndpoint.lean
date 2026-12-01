import Parcet.Analysis.AbsolutePairingClosure

/-!
# An operator test of two quadratic factors

The trace of a two-factor product against an operator-norm test is
controlled by the row moment of the first factor and the column moment
of the second. Only positivity, cyclicity, and quadratic Cauchy--Schwarz
are used.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

theorem trace_two_factor_op_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (P Q Y : A) :
    ‖τ (P * Q * Y)‖ ≤ ‖Y‖ * Real.sqrt (τ (P * star P)).re *
      Real.sqrt (τ (star Q * Q)).re := by
  have hYP := trace_re_monotone_of_starOrder τ hpos (absolute_left_mul_gram_order Y P)
  change (τ (star (Y * P) * (Y * P))).re ≤
    (τ (‖Y‖ ^ 2 • (star P * P))).re at hYP
  rw [absolute_trace_real_smul, hcyc (star P) P] at hYP
  calc
    _ = ‖τ ((Y * P) * Q)‖ := by rw [hcyc (P * Q) Y, mul_assoc]
    _ ≤ Real.sqrt (τ (star (Y * P) * (Y * P))).re *
        Real.sqrt (τ (star Q * Q)).re := hcs _ _
    _ ≤ Real.sqrt (‖Y‖ ^ 2 * (τ (P * star P)).re) *
        Real.sqrt (τ (star Q * Q)).re :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hYP) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem trace_two_factor_op_bound_of_moments (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (P Q Y : A) {p q : ℝ}
    (hP : (τ (P * star P)).re ≤ p) (hQ : (τ (star Q * Q)).re ≤ q) :
    ‖τ (P * Q * Y)‖ ≤ ‖Y‖ * Real.sqrt p * Real.sqrt q := by
  exact (trace_two_factor_op_bound τ hpos hcs hcyc P Q Y).trans
    (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP) (norm_nonneg _))
      (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

end Parcet.Analysis
