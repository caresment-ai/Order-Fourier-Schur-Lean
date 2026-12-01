import Parcet.Analysis.CalderonFamily

/-! # Actual analytic functions as admissible Calderón families -/

noncomputable section

namespace Parcet.Analysis

open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every ordinary bounded continuous holomorphic function on the closed
strip has the concrete strip encoding used by our family space. -/
def boundedHolomorphicStripOfFunction (f : ℂ → E)
    (hc : ContinuousOn f (verticalClosedStrip 0 1))
    (hd : DifferentiableOn ℂ f (verticalStrip 0 1)) (C : ℝ)
    (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ C) : BoundedHolomorphicStrip E := by
  let F : ℂ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => f (closedStripProjection z))
    (hc.comp_continuous closedStripProjection_continuous closedStripProjection_mem) C
    (fun z => hb _ (closedStripProjection_mem z))
  refine ⟨F, ⟨?_, ?_⟩⟩
  · exact hd.congr (fun z hz => by
      change f (closedStripProjection z) = f z
      rw [closedStripProjection_eq ⟨hz.1.le, hz.2.le⟩])
  · intro z
    change f (closedStripProjection (closedStripProjection z)) = f (closedStripProjection z)
    rw [closedStripProjection_eq (closedStripProjection_mem z)]

@[simp] theorem boundedHolomorphicStripOfFunction_apply (f : ℂ → E)
    (hc : ContinuousOn f (verticalClosedStrip 0 1))
    (hd : DifferentiableOn ℂ f (verticalStrip 0 1)) (C : ℝ)
    (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    (boundedHolomorphicStripOfFunction f hc hd C hb : ℂ →ᵇ E) z = f z := by
  change f (closedStripProjection z) = f z
  rw [closedStripProjection_eq hz]

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

def calderonRawOfCoreFunction (j : E₀ →L[ℂ] E₁) (F : ℂ → E₀)
    (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M) : CalderonRawFamily j := by
  let g : ℝ →ᵇ E₀ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => F (stripLeftBoundary t)) (hF.continuous.comp stripLeftBoundary.continuous) M
    (fun t => hM _ (by simp [verticalClosedStrip]))
  let f : BoundedHolomorphicStrip E₁ := boundedHolomorphicStripOfFunction
    (fun z => j (F z)) (j.continuous.comp hF.continuous).continuousOn
    (j.differentiable.comp hF).differentiableOn (‖j‖ * M)
    (fun z hz => (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg j)))
  refine ⟨(g, f), fun t => ?_⟩
  change j (F (stripLeftBoundary t)) = j (F (closedStripProjection (stripLeftBoundary t)))
  rw [closedStripProjection_eq (by simp [verticalClosedStrip])]

@[simp] theorem calderonRawOfCoreFunction_left (j : E₀ →L[ℂ] E₁) (F : ℂ → E₀)
    (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M) (t : ℝ) :
    (calderonRawOfCoreFunction j F hF M hM).val.1 t = F (stripLeftBoundary t) := rfl

@[simp] theorem calderonRawOfCoreFunction_strip (j : E₀ →L[ℂ] E₁) (F : ℂ → E₀)
    (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ((calderonRawOfCoreFunction j F hF M hM).val.2 : ℂ →ᵇ E₁) z = j (F z) := by
  change j (F (closedStripProjection z)) = j (F z)
  rw [closedStripProjection_eq hz]

theorem calderonRawOfCoreFunction_boundary_bound
    (j : E₀ →L[ℂ] E₁) (F : ℂ → E₀) (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hleft : ∀ t : ℝ, ‖F (stripLeftBoundary t)‖ ≤ a)
    (hright : ∀ t : ℝ, ‖j (F (stripRightBoundary t))‖ ≤ b) :
    ‖calderonBoundaryEquiv j (calderonRawOfCoreFunction j F hF M hM)‖ ≤ max a b := by
  apply max_le_max
  · apply (BoundedContinuousFunction.norm_le ha).mpr
    intro t
    change ‖(calderonRawOfCoreFunction j F hF M hM).val.1 t‖ ≤ a
    rw [calderonRawOfCoreFunction_left]
    exact hleft t
  · apply (BoundedContinuousFunction.norm_le hb).mpr
    intro t
    change ‖((calderonRawOfCoreFunction j F hF M hM).val.2 : ℂ →ᵇ E₁)
      (stripRightBoundary t)‖ ≤ b
    rw [calderonRawOfCoreFunction_strip _ _ _ _ _ (by simp [verticalClosedStrip])]
    exact hright t

end Parcet.Analysis
