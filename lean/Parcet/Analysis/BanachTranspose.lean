import Mathlib.Analysis.Normed.Module.Dual

/-!
# The Banach transpose with its exact norm

This is the transpose on continuous linear functionals. Its norm equality
uses the actual norming functionals provided by Hahn--Banach. This module
does not identify a Banach dual with a noncommutative Lp space.
-/

noncomputable section

namespace Parcet.Analysis

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pull a continuous linear functional back along a bounded linear map. -/
def banachTranspose (T : E →L[𝕜] F) :
    NormedSpace.Dual 𝕜 F →L[𝕜] NormedSpace.Dual 𝕜 E :=
  (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip T

@[simp] theorem banachTranspose_apply (T : E →L[𝕜] F)
    (f : NormedSpace.Dual 𝕜 F) (x : E) :
    banachTranspose T f x = f (T x) := rfl

theorem banachTranspose_opNorm_le (T : E →L[𝕜] F) :
    ‖banachTranspose T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro f
  exact (ContinuousLinearMap.opNorm_comp_le f T).trans_eq (mul_comm _ _)

/-- No reflexivity or finite-dimensional hypothesis is needed. -/
theorem banachTranspose_opNorm (T : E →L[𝕜] F) :
    ‖banachTranspose T‖ = ‖T‖ := by
  apply le_antisymm (banachTranspose_opNorm_le T)
  refine T.opNorm_le_bound (norm_nonneg (banachTranspose T)) ?_
  intro x
  refine NormedSpace.norm_le_dual_bound 𝕜 (T x)
    (M := ‖banachTranspose T‖ * ‖x‖)
    (mul_nonneg (norm_nonneg (banachTranspose T)) (norm_nonneg x)) ?_
  intro f
  calc
    ‖f (T x)‖ = ‖banachTranspose T f x‖ := rfl
    _ ≤ ‖banachTranspose T f‖ * ‖x‖ := (banachTranspose T f).le_opNorm x
    _ ≤ (‖banachTranspose T‖ * ‖f‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right ((banachTranspose T).le_opNorm f) (norm_nonneg x)
    _ = (‖banachTranspose T‖ * ‖x‖) * ‖f‖ := by ac_rfl

end Parcet.Analysis
