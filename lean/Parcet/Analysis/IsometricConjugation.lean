import Mathlib.Analysis.Normed.Module.Dual

/-! # Exact operator-norm transport through an independently proved isometry -/

noncomputable section
namespace Parcet.Analysis

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugation of an actual continuous linear action by a linear isometric equivalence. -/
def isometricConjugate (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) : F →L[𝕜] F :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem isometricConjugate_apply (e : E ≃ₗᵢ[𝕜] F)
    (T : E →L[𝕜] E) (y : F) :
    isometricConjugate e T y = e (T (e.symm y)) := rfl

@[simp] theorem isometricConjugate_apply_image (e : E ≃ₗᵢ[𝕜] F)
    (T : E →L[𝕜] E) (x : E) :
    isometricConjugate e T (e x) = e (T x) := by
  rw [isometricConjugate_apply, e.symm_apply_apply]

/-- The operator norm is exactly preserved, in both directions. -/
theorem isometricConjugate_norm (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    ‖isometricConjugate e T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro y
    simpa only [isometricConjugate_apply, e.norm_map, e.symm.norm_map] using
      T.le_opNorm (e.symm y)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (isometricConjugate e T).le_opNorm (e x)
    simpa only [isometricConjugate_apply_image, e.norm_map] using h

end Parcet.Analysis
