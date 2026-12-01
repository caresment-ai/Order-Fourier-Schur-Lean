import Parcet.Analysis.HolomorphicSource

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The scalar trace pairing of two entire algebra-valued families is entire.
The pairing is complex bilinear, not sesquilinear. -/
theorem holomorphic_product_pairing (τ : A →L[ℂ] ℂ)
    (f g : ℂ → A) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z => τ (f z * g z)) :=
  τ.differentiable.comp (hf.mul hg)

/-- Uniform bounds for both factors imply a uniform scalar strip bound. -/
theorem product_pairing_strip_bound (τ : A →L[ℂ] ℂ)
    (f g : ℂ → A) (M N : ℝ) (hM : 0 ≤ M)
    (hf : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ M)
    (hg : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ N) :
    ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖τ (f z * g z)‖ ≤ ‖τ‖ * (M * N) := by
  intro z hz0 hz1
  calc
    _ ≤ ‖τ‖ * ‖f z * g z‖ := τ.le_opNorm _
    _ ≤ ‖τ‖ * (‖f z‖ * ‖g z‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg τ)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hf z hz0 hz1) (hg z hz0 hz1) (norm_nonneg _) hM)
      (norm_nonneg τ)

end Parcet.Analysis
