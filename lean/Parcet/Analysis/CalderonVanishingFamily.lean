import Parcet.Analysis.CalderonGaussian
import Parcet.Analysis.CalderonInterpolation

/-!
# Representatives whose two boundary functions vanish at infinity

Multiplication by a normalized Gaussian preserves the interpolation value
exactly. It produces vanishing boundary functions and increases the family
norm by at most `exp δ`. No uniform approximation of bounded boundary
functions by vanishing functions is asserted.
-/

noncomputable section
namespace Parcet.Analysis

open Complex Filter Set
open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- Both actual endpoint boundary functions tend to zero at infinity. -/
def CalderonVanishingBoundary (j : E₀ →L[ℂ] E₁) (f : CalderonFamily j) : Prop :=
  Tendsto (fun t : ℝ => f.val.1 t) (cocompact ℝ) (𝓝 0) ∧
    Tendsto (fun t : ℝ => f.val.2 t) (cocompact ℝ) (𝓝 0)

/-- Pointwise multiplication of a compatible raw family by a scalar strip function. -/
noncomputable def calderonRawScalarMul (j : E₀ →L[ℂ] E₁)
    (φ : BoundedHolomorphicStrip ℂ) (p : CalderonRawFamily j) : CalderonRawFamily j := by
  let g : ℝ →ᵇ E₀ :=
    ((φ : ℂ →ᵇ ℂ).compContinuous stripLeftBoundary) • p.val.1
  let F : BoundedHolomorphicStrip E₁ :=
    ⟨(φ : ℂ →ᵇ ℂ) • (p.val.2 : ℂ →ᵇ E₁), ⟨by
      change DifferentiableOn ℂ
        (fun z => (φ : ℂ →ᵇ ℂ) z • (p.val.2 : ℂ →ᵇ E₁) z) (verticalStrip 0 1)
      exact φ.property.1.smul p.val.2.property.1, by
      intro z
      change (φ : ℂ →ᵇ ℂ) (closedStripProjection z) •
          (p.val.2 : ℂ →ᵇ E₁) (closedStripProjection z) =
        (φ : ℂ →ᵇ ℂ) z • (p.val.2 : ℂ →ᵇ E₁) z
      rw [φ.property.2 z, p.val.2.property.2 z]⟩⟩
  refine ⟨(g, F), fun t => ?_⟩
  change j ((φ : ℂ →ᵇ ℂ) (stripLeftBoundary t) • p.val.1 t) =
    (φ : ℂ →ᵇ ℂ) (stripLeftBoundary t) • (p.val.2 : ℂ →ᵇ E₁) (stripLeftBoundary t)
  rw [map_smul, p.property t]

/-- A Gaussian-regularized representative in the existing family space. -/
noncomputable def calderonGaussianFamily (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) : CalderonFamily j :=
  calderonBoundaryEquiv j
    (calderonRawScalarMul j (calderonGaussianStrip θ δ hθ hδ.le) (calderonRecover j f))

theorem calderonGaussianFamily_left (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) (t : ℝ) :
    (calderonGaussianFamily j θ δ hθ hδ f).val.1 t =
      calderonGaussian θ δ (stripLeftBoundary t) • f.val.1 t := by
  change (calderonGaussianStrip θ δ hθ hδ.le : ℂ →ᵇ ℂ) (stripLeftBoundary t) •
      (calderonRecover j f).val.1 t = _
  rw [calderonGaussianStrip_apply θ δ hθ hδ.le
    (z := stripLeftBoundary t) (by simp [verticalClosedStrip])]
  exact congrArg (fun b : (ℝ →ᵇ E₀) × (ℝ →ᵇ E₁) =>
    calderonGaussian θ δ (stripLeftBoundary t) • b.1 t)
    (calderonRecover_boundary j f)

theorem calderonGaussianFamily_right (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) (t : ℝ) :
    (calderonGaussianFamily j θ δ hθ hδ f).val.2 t =
      calderonGaussian θ δ (stripRightBoundary t) • f.val.2 t := by
  change (calderonGaussianStrip θ δ hθ hδ.le : ℂ →ᵇ ℂ) (stripRightBoundary t) •
      ((calderonRecover j f).val.2 : ℂ →ᵇ E₁) (stripRightBoundary t) = _
  rw [calderonGaussianStrip_apply θ δ hθ hδ.le
    (z := stripRightBoundary t) (by simp [verticalClosedStrip])]
  exact congrArg (fun b : (ℝ →ᵇ E₀) × (ℝ →ᵇ E₁) =>
    calderonGaussian θ δ (stripRightBoundary t) • b.2 t)
    (calderonRecover_boundary j f)

theorem calderonGaussianFamily_norm_le (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) :
    ‖calderonGaussianFamily j θ δ hθ hδ f‖ ≤ Real.exp δ * ‖f‖ := by
  have hC : 0 ≤ Real.exp δ * ‖f‖ := mul_nonneg (Real.exp_pos δ).le (norm_nonneg f)
  change max ‖(calderonGaussianFamily j θ δ hθ hδ f).val.1‖
    ‖(calderonGaussianFamily j θ δ hθ hδ f).val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le hC).mpr
    intro t
    rw [calderonGaussianFamily_left]
    exact (norm_smul_le _ _).trans
      (mul_le_mul (calderonGaussian_norm_le hθ hδ.le
          (z := stripLeftBoundary t) (by simp [verticalClosedStrip]))
        ((f.val.1.norm_coe_le_norm t).trans (le_max_left _ _))
        (norm_nonneg _) (Real.exp_pos δ).le)
  · apply (BoundedContinuousFunction.norm_le hC).mpr
    intro t
    rw [calderonGaussianFamily_right]
    exact (norm_smul_le _ _).trans
      (mul_le_mul (calderonGaussian_norm_le hθ hδ.le
          (z := stripRightBoundary t) (by simp [verticalClosedStrip]))
        ((f.val.2.norm_coe_le_norm t).trans (le_max_right _ _))
        (norm_nonneg _) (Real.exp_pos δ).le)

theorem calderonGaussianFamily_vanishing (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) :
    CalderonVanishingBoundary j (calderonGaussianFamily j θ δ hθ hδ f) := by
  have hl : Tendsto (fun t : ℝ => calderonGaussian θ δ (stripLeftBoundary t))
      (cocompact ℝ) (𝓝 0) := by
    simpa [stripLeftBoundary] using calderonGaussian_boundary_tendsto_zero θ δ 0 hδ
  have hr : Tendsto (fun t : ℝ => calderonGaussian θ δ (stripRightBoundary t))
      (cocompact ℝ) (𝓝 0) := by
    simpa [stripRightBoundary] using calderonGaussian_boundary_tendsto_zero θ δ 1 hδ
  have hbl : IsBoundedUnder (· ≤ ·) (cocompact ℝ) (fun t : ℝ => ‖f.val.1 t‖) :=
    isBoundedUnder_of_eventually_le (f := cocompact ℝ)
      (u := fun t : ℝ => ‖f.val.1 t‖)
      (Eventually.of_forall (fun t => f.val.1.norm_coe_le_norm t))
  have hbr : IsBoundedUnder (· ≤ ·) (cocompact ℝ) (fun t : ℝ => ‖f.val.2 t‖) :=
    isBoundedUnder_of_eventually_le (f := cocompact ℝ)
      (u := fun t : ℝ => ‖f.val.2 t‖)
      (Eventually.of_forall (fun t => f.val.2.norm_coe_le_norm t))
  constructor
  · simpa only [calderonGaussianFamily_left] using hl.zero_smul_isBoundedUnder_le hbl
  · simpa only [calderonGaussianFamily_right] using hr.zero_smul_isBoundedUnder_le hbr

/-- Normalization preserves the actual interior value exactly. -/
theorem calderonGaussianFamily_evaluation (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) :
    calderonEvaluation j (θ : ℂ) (calderonGaussianFamily j θ δ hθ hδ f) =
      calderonEvaluation j (θ : ℂ) f := by
  have hv := calderonValue_fromRaw j (θ : ℂ)
    (calderonRawScalarMul j (calderonGaussianStrip θ δ hθ hδ.le) (calderonRecover j f))
  change calderonEvaluation j (θ : ℂ) (calderonGaussianFamily j θ δ hθ hδ f) =
    (calderonGaussianStrip θ δ hθ hδ.le : ℂ →ᵇ ℂ) (θ : ℂ) •
      ((calderonRecover j f).val.2 : ℂ →ᵇ E₁) (θ : ℂ) at hv
  have hz : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by simpa [verticalClosedStrip] using hθ
  rw [calderonGaussianStrip_apply θ δ hθ hδ.le hz, calderonGaussian_center, one_smul] at hv
  exact hv

/-- Thus the Gaussian representative belongs to exactly the same quotient class. -/
theorem calderonGaussianFamily_class (j : E₀ →L[ℂ] E₁) (θ δ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (f : CalderonFamily j) :
    calderonClass j (θ : ℂ) (calderonGaussianFamily j θ δ hθ hδ f) =
      calderonClass j (θ : ℂ) f := by
  apply calderonValue_injective j (θ : ℂ)
  rw [calderonValue_class, calderonValue_class]
  exact calderonGaussianFamily_evaluation j θ δ hθ hδ f

end Parcet.Analysis
