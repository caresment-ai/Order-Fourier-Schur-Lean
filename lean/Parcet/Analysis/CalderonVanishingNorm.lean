import Parcet.Analysis.CalderonVanishingFamily
import Parcet.Analysis.CalderonSpaceInstances

/-!
# The exact Calderón norm from boundary functions vanishing at infinity

The existing quotient norm is also the infimum over genuine families with
both boundary functions in `C₀`. Every quotient class has such representatives
arbitrarily close to its norm. The carrier and every previously constructed
map are unchanged.
-/

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonQuotientNormedGroup calderonQuotientNorm

/-- An arbitrarily small positive Gaussian exponent preserves every strict upper bound. -/
theorem calderonGaussian_exists_pos_scale_lt {C r : ℝ} (hCr : C < r) :
    ∃ δ : ℝ, 0 < δ ∧ Real.exp δ * C < r := by
  have hc : ContinuousAt (fun δ : ℝ => Real.exp δ * C) 0 :=
    (Real.continuous_exp.mul continuous_const).continuousAt
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), Real.exp δ * C < r :=
    hc.eventually_lt continuousAt_const (by simpa only [Real.exp_zero, one_mul] using hCr)
  exact hs.exists_gt

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- The quotient norm is exactly the infimum of norms of representatives
whose two actual endpoint boundaries vanish at infinity. -/
theorem calderonInterpolation_norm_lt_iff_vanishing
    (j : E₀ →L[ℂ] E₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (u : CalderonInterpolation j (θ : ℂ)) (r : ℝ) :
    ‖u‖ < r ↔ ∃ f : CalderonFamily j,
      CalderonVanishingBoundary j f ∧ calderonClass j (θ : ℂ) f = u ∧ ‖f‖ < r := by
  constructor
  · intro hu
    obtain ⟨f, hf, hfr⟩ := (calderonInterpolation_norm_lt_iff j (θ : ℂ) u r).mp hu
    obtain ⟨δ, hδ, hδr⟩ := calderonGaussian_exists_pos_scale_lt hfr
    refine ⟨calderonGaussianFamily j θ δ hθ hδ f,
      calderonGaussianFamily_vanishing j θ δ hθ hδ f,
      (calderonGaussianFamily_class j θ δ hθ hδ f).trans hf, ?_⟩
    exact (calderonGaussianFamily_norm_le j θ δ hθ hδ f).trans_lt hδr
  · rintro ⟨f, _, hf, hfr⟩
    exact (calderonInterpolation_norm_lt_iff j (θ : ℂ) u r).mpr ⟨f, hf, hfr⟩

/-- The same characterization at a literal complex point on the real unit interval. -/
theorem calderonInterpolation_norm_lt_iff_vanishing_of_im_eq_zero
    (j : E₀ →L[ℂ] E₁) {z : ℂ} (hz : z.im = 0) (hre : z.re ∈ Icc (0 : ℝ) 1)
    (u : CalderonInterpolation j z) (r : ℝ) :
    ‖u‖ < r ↔ ∃ f : CalderonFamily j,
      CalderonVanishingBoundary j f ∧ calderonClass j z f = u ∧ ‖f‖ < r := by
  have he : (z.re : ℂ) = z := by
    apply Complex.ext
    · rfl
    · exact hz.symm
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, (θ : ℂ) = z := ⟨z.re, he⟩
  exact calderonInterpolation_norm_lt_iff_vanishing j hre u r

/-- Every element of the entire quotient has near-minimal vanishing representatives. -/
theorem calderonInterpolation_exists_vanishing_near_minimal_family
    (j : E₀ →L[ℂ] E₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (u : CalderonInterpolation j (θ : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CalderonFamily j,
      CalderonVanishingBoundary j f ∧ calderonClass j (θ : ℂ) f = u ∧ ‖f‖ < ‖u‖ + ε :=
  (calderonInterpolation_norm_lt_iff_vanishing j hθ u (‖u‖ + ε)).mp
    (lt_add_of_pos_right ‖u‖ hε)

end Parcet.Analysis
