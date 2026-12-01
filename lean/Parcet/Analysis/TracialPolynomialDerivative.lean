import Parcet.Analysis.PositiveFourthOptimizer
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives of noncommutative trace polynomials

Products are differentiated in their actual order. Cyclicity of the
continuous real trace then identifies the fourth-power derivative and
the quadratic weighted derivative. No commuting-direction assumption is
used.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem trace_fourth_derivative_value (τ : A →L[ℝ] ℝ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X)) (C H : A) :
    τ ((H * C + C * H) * (C * C) + (C * C) * (H * C + C * H)) =
      4 * τ (C ^ 3 * H) := by
  have h₁ : τ ((H * C) * (C * C)) = τ (C ^ 3 * H) := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using htr H (C * C * C)
  have h₂ : τ ((C * H) * (C * C)) = τ (C ^ 3 * H) := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using htr (C * H) (C * C)
  have h₃ : τ ((C * C) * (H * C)) = τ (C ^ 3 * H) := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using htr (C * C * H) C
  have h₄ : τ ((C * C) * (C * H)) = τ (C ^ 3 * H) := by
    congr 1
    noncomm_ring
  simp only [add_mul, mul_add, map_add, h₁, h₂, h₃, h₄]
  ring

/-- Fourth trace differentiation allows arbitrary noncommuting directions. -/
theorem trace_fourth_hasDerivAt (τ : A →L[ℝ] ℝ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    {f : ℝ → A} {H : A} {t : ℝ} (hf : HasDerivAt f H t) :
    HasDerivAt (fun s => τ ((f s) ^ 4)) (4 * τ ((f t) ^ 3 * H)) t := by
  have hprod := (hf.mul hf).mul (hf.mul hf)
  have ht := τ.hasFDerivAt.comp_hasDerivAt t hprod
  convert ht using 1
  · funext s
    congr 1
    noncomm_ring
  · exact (trace_fourth_derivative_value τ htr (f t) H).symm

theorem trace_square_product_derivative_value (τ : A →L[ℝ] ℝ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X)) (C P H : A) :
    τ ((H * P) * (C * P) + (C * P) * (H * P)) =
      2 * τ (H * P * C * P) := by
  rw [map_add, htr (C * P) (H * P)]
  simp only [mul_assoc]
  ring

/-- Directional differentiation of the weighted quadratic trace. -/
theorem trace_square_product_hasDerivAt (τ : A →L[ℝ] ℝ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    {f : ℝ → A} {H : A} {t : ℝ} (hf : HasDerivAt f H t) (P : A) :
    HasDerivAt (fun s => τ ((f s * P) ^ 2)) (2 * τ (H * P * f t * P)) t := by
  have hp := hf.mul_const P
  have ht := τ.hasFDerivAt.comp_hasDerivAt t (hp.mul hp)
  convert ht using 1
  · funext s
    simp only [Function.comp_apply, pow_two]
  · exact (trace_square_product_derivative_value τ htr (f t) P H).symm

end Parcet.Analysis
