import Parcet.Analysis.TraceDensityPullback
import Parcet.Analysis.DualIsometryEquiv

/-! # Isometric transport of actual closed density subspaces -/

noncomputable section
namespace Parcet.Analysis

variable {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]

def cstarEquivLinearIsometryEquiv (e : E ≃⋆ₐ[ℂ] F) : E ≃ₗᵢ[ℂ] F where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := e.map_add
  map_smul' := e.map_smul'
  norm_map' := StarAlgEquiv.norm_map e

@[simp] theorem cstarEquivLinearIsometryEquiv_apply (e : E ≃⋆ₐ[ℂ] F) (x : E) :
    cstarEquivLinearIsometryEquiv e x = e x := rfl

theorem traceDensity_starEquiv_pullback_inclusion
    (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ) (e : E ≃⋆ₐ[ℂ] F)
    (ht : ∀ x, σ (e x) = τ x) (Y : E) :
    dualPullbackIsometryEquiv (cstarEquivLinearIsometryEquiv e).symm
      (traceDensityFunctional τ Y) = traceDensityFunctional σ (e Y) := by
  apply ContinuousLinearMap.ext
  intro X
  change τ (Y * e.symm X) = σ (e Y * X)
  rw [← ht, map_mul, e.apply_symm_apply]

theorem traceDensity_starEquiv_pullback_mem
    (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ) (e : E ≃⋆ₐ[ℂ] F)
    (ht : ∀ x, σ (e x) = τ x) (f : TraceDensitySpace τ) :
    dualPullbackIsometryEquiv (cstarEquivLinearIsometryEquiv e).symm
      (f : E →L[ℂ] ℂ) ∈ traceDensityClosedSubmodule σ := by
  apply traceDensityPullback_mem τ σ
    (cstarEquivLinearIsometryEquiv e).symm.toContinuousLinearEquiv.toContinuousLinearMap _ f
  intro Y
  change dualPullbackIsometryEquiv (cstarEquivLinearIsometryEquiv e).symm
    (traceDensityFunctional τ Y) ∈ _
  rw [traceDensity_starEquiv_pullback_inclusion τ σ e ht Y]
  exact (traceDensityToSpace σ (e Y)).property

/-- The restriction of an actual dual isometry; bounded densities and their
norm closures are transported through a trace-preserving star equivalence. -/
def traceDensityStarEquiv (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ)
    (e : E ≃⋆ₐ[ℂ] F) (ht : ∀ x, σ (e x) = τ x) :
    TraceDensitySpace τ ≃ₗᵢ[ℂ] TraceDensitySpace σ where
  toFun f := ⟨dualPullbackIsometryEquiv (cstarEquivLinearIsometryEquiv e).symm
    (f : E →L[ℂ] ℂ), traceDensity_starEquiv_pullback_mem τ σ e ht f⟩
  invFun g := ⟨dualPullbackIsometryEquiv (cstarEquivLinearIsometryEquiv e)
    (g : F →L[ℂ] ℂ), traceDensity_starEquiv_pullback_mem σ τ e.symm
      (fun y => by simpa only [e.apply_symm_apply] using (ht (e.symm y)).symm) g⟩
  left_inv f := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro X
    change (f : E →L[ℂ] ℂ) (e.symm (e X)) = (f : E →L[ℂ] ℂ) X
    rw [e.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro X
    change (g : F →L[ℂ] ℂ) (e (e.symm X)) = (g : F →L[ℂ] ℂ) X
    rw [e.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := (dualPullbackIsometryEquiv (cstarEquivLinearIsometryEquiv e).symm).norm_map
    (f : E →L[ℂ] ℂ)

theorem traceDensityStarEquiv_apply (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ)
    (e : E ≃⋆ₐ[ℂ] F) (ht : ∀ x, σ (e x) = τ x)
    (f : TraceDensitySpace τ) (X : F) :
    (traceDensityStarEquiv τ σ e ht f : F →L[ℂ] ℂ) X = (f : E →L[ℂ] ℂ) (e.symm X) := rfl

theorem traceDensityStarEquiv_inclusion (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ)
    (e : E ≃⋆ₐ[ℂ] F) (ht : ∀ x, σ (e x) = τ x) (Y : E) :
    traceDensityStarEquiv τ σ e ht (traceDensityToSpace τ Y) =
      traceDensityToSpace σ (e Y) := by
  apply Subtype.ext
  exact traceDensity_starEquiv_pullback_inclusion τ σ e ht Y

end Parcet.Analysis
