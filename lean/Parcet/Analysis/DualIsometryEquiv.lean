import Mathlib.Analysis.Normed.Module.Dual

/-! # Isometric transport of the ordinary continuous dual -/

noncomputable section

namespace Parcet.Analysis

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pullback along an actual linear isometry equivalence is a linear
isometry equivalence of the ordinary continuous duals. -/
def dualPullbackIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) :
    (F →L[𝕜] 𝕜) ≃ₗᵢ[𝕜] (E →L[𝕜] 𝕜) where
  toFun φ := φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun ψ := ψ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv φ := by
    apply ContinuousLinearMap.ext
    intro x
    change φ (e (e.symm x)) = φ x
    rw [e.apply_symm_apply]
  right_inv ψ := by
    apply ContinuousLinearMap.ext
    intro x
    change ψ (e.symm (e x)) = ψ x
    rw [e.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ)
      intro x
      change ‖φ (e x)‖ ≤ ‖φ‖ * ‖x‖
      simpa only [e.norm_map] using φ.le_opNorm (e x)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have h := (φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm x)
      change ‖φ (e (e.symm x))‖ ≤
        ‖φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖e.symm x‖ at h
      simpa only [e.apply_symm_apply, e.symm.norm_map] using h

@[simp] theorem dualPullbackIsometryEquiv_apply (e : E ≃ₗᵢ[𝕜] F)
    (φ : F →L[𝕜] 𝕜) (x : E) :
    dualPullbackIsometryEquiv e φ x = φ (e x) := rfl

end Parcet.Analysis
