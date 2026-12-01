import Parcet.Analysis.CalderonAdmissible
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Gaussian scalar factors on the interpolation strip

The factor `exp (δ * (z - θ)^2)` is one at the interpolation point,
is bounded by `exp δ` on the unit strip when `θ ∈ [0,1]`, and tends to
zero on both vertical boundary lines when `δ > 0`.
-/

noncomputable section
namespace Parcet.Analysis

open Complex Filter Set
open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

/-- A Gaussian normalized at the real interpolation point. -/
noncomputable def calderonGaussian (θ δ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((δ : ℂ) * (z - (θ : ℂ)) ^ 2)

theorem calderonGaussian_differentiable (θ δ : ℝ) :
    Differentiable ℂ (calderonGaussian θ δ) :=
  Complex.differentiable_exp.comp
    ((differentiable_const (δ : ℂ)).mul
      ((differentiable_id.sub (differentiable_const (θ : ℂ))).pow 2))

@[simp] theorem calderonGaussian_center (θ δ : ℝ) :
    calderonGaussian θ δ (θ : ℂ) = 1 := by
  simp [calderonGaussian]

theorem calderonGaussian_norm (θ δ : ℝ) (z : ℂ) :
    ‖calderonGaussian θ δ z‖ =
      Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
  unfold calderonGaussian
  rw [Complex.norm_exp]
  congr 1
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem calderonGaussian_norm_le {θ δ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖calderonGaussian θ δ z‖ ≤ Real.exp δ := by
  rw [calderonGaussian_norm]
  apply Real.exp_le_exp.mpr
  have hr : |z.re - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2, hz.1],
    by linarith [hθ.1, hz.2]⟩
  have hs : (z.re - θ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (z.re - θ)).mpr hr
  have h : (z.re - θ) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg z.im]
  exact (mul_le_mul_of_nonneg_left h hδ).trans_eq (mul_one δ)

theorem calderonGaussian_boundary_norm (θ δ k t : ℝ) :
    ‖calderonGaussian θ δ ((k : ℂ) + (t : ℂ) * I)‖ =
      Real.exp (δ * ((k - θ) ^ 2 - t ^ 2)) := by
  rw [calderonGaussian_norm]
  simp [Complex.mul_re, Complex.mul_im]

/-- Decay holds at both ends of every vertical line, in the cocompact sense. -/
theorem calderonGaussian_boundary_tendsto_zero
    (θ δ k : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => calderonGaussian θ δ ((k : ℂ) + (t : ℂ) * I))
      (cocompact ℝ) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => t ^ 2) (cocompact ℝ) atTop := by
    simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using
      (tendsto_pow_atTop (n := 2) two_ne_zero).comp
        (tendsto_norm_cocompact_atTop (E := ℝ))
  have he : Tendsto (fun t : ℝ => δ * ((k - θ) ^ 2 - t ^ 2))
      (cocompact ℝ) atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [ht.eventually_ge_atTop ((δ * (k - θ) ^ 2 - b) / δ)] with t hb
    have hm := (div_le_iff₀ hδ).mp hb
    nlinarith
  simpa only [Function.comp_def, calderonGaussian_boundary_norm] using
    Real.tendsto_exp_atBot.comp he

/-- The scalar Gaussian with the closed-strip encoding used by Calderón families. -/
noncomputable def calderonGaussianStrip (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) : BoundedHolomorphicStrip ℂ :=
  boundedHolomorphicStripOfFunction (calderonGaussian θ δ)
    (calderonGaussian_differentiable θ δ).continuous.continuousOn
    (calderonGaussian_differentiable θ δ).differentiableOn
    (Real.exp δ) (fun _ hz => calderonGaussian_norm_le hθ hδ hz)

@[simp] theorem calderonGaussianStrip_apply (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    (calderonGaussianStrip θ δ hθ hδ : ℂ →ᵇ ℂ) z = calderonGaussian θ δ z :=
  boundedHolomorphicStripOfFunction_apply (calderonGaussian θ δ)
    (calderonGaussian_differentiable θ δ).continuous.continuousOn
    (calderonGaussian_differentiable θ δ).differentiableOn
    (Real.exp δ) (fun _ hw => calderonGaussian_norm_le hθ hδ hw) hz

end Parcet.Analysis
