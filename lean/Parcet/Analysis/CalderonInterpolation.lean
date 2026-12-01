import Parcet.Analysis.CalderonFamily
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# The independent interpolation quotient and its exact norm

Evaluation of genuine Calderón families is continuous. We take its
closed-kernel quotient with the ordinary quotient norm. Consequently the
norm is the infimum of the actual boundary norms of all holomorphic
families with the prescribed value. The quotient is a Banach space and
embeds injectively into the common ambient space. Nothing in this
construction refers to Schatten or sandwich norms.
-/

noncomputable section

namespace Parcet.Analysis

open Set
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

def calderonRawEvaluationLinear (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    CalderonRawFamily j →ₗ[ℂ] E₁ where
  toFun p := (p.val.2 : ℂ →ᵇ E₁) z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem calderonRawEvaluationLinear_bound (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (p : CalderonRawFamily j) : ‖calderonRawEvaluationLinear j z p‖ ≤ ‖p‖ :=
  ((p.val.2 : ℂ →ᵇ E₁).norm_coe_le_norm z).trans (le_max_right _ _)

def calderonRawEvaluation (j : E₀ →L[ℂ] E₁) (z : ℂ) : CalderonRawFamily j →L[ℂ] E₁ :=
  (calderonRawEvaluationLinear j z).mkContinuous 1 (fun p : CalderonRawFamily j => by
    change ‖calderonRawEvaluationLinear j z p‖ ≤ 1 * ‖p‖
    rw [one_mul]
    exact calderonRawEvaluationLinear_bound j z p)

def calderonEvaluation (j : E₀ →L[ℂ] E₁) (z : ℂ) : CalderonFamily j →L[ℂ] E₁ :=
  (calderonRawEvaluation j z).comp (calderonRecover j)

@[simp] theorem calderonEvaluation_apply (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (f : CalderonFamily j) :
    calderonEvaluation j z f = ((calderonRecover j f).val.2 : ℂ →ᵇ E₁) z := rfl

theorem calderonEvaluation_bound (j : E₀ →L[ℂ] E₁) (z : ℂ) (f : CalderonFamily j) :
    ‖calderonEvaluation j z f‖ ≤ max ‖j‖ 1 * ‖f‖ :=
  (calderonRawEvaluationLinear_bound j z (calderonRecover j f)).trans
    (calderonBoundaryEquiv_symm_bound j f)

def calderonEvaluationKernel (j : E₀ →L[ℂ] E₁) (z : ℂ) : Submodule ℂ (CalderonFamily j) :=
  LinearMap.ker (calderonEvaluation j z).toLinearMap

instance calderonEvaluationKernelClosed (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    IsClosed (calderonEvaluationKernel j z : Set (CalderonFamily j)) :=
  ContinuousLinearMap.isClosed_ker (calderonEvaluation j z)

/-- The ordinary closed-kernel quotient, with its pre-existing quotient norm. -/
abbrev CalderonInterpolation (j : E₀ →L[ℂ] E₁) (z : ℂ) :=
  CalderonFamily j ⧸ calderonEvaluationKernel j z

instance calderonInterpolationComplete (j : E₀ →L[ℂ] E₁) (z : ℂ)
    [CompleteSpace E₀] [CompleteSpace E₁] : CompleteSpace (CalderonInterpolation j z) :=
  inferInstance

def calderonClass (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    CalderonFamily j →ₗ[ℂ] CalderonInterpolation j z :=
  (calderonEvaluationKernel j z).mkQ

theorem calderonClass_norm_le (j : E₀ →L[ℂ] E₁) (z : ℂ) (f : CalderonFamily j) :
    ‖calderonClass j z f‖ ≤ ‖f‖ :=
  Submodule.Quotient.norm_mk_le _ f

/-- Every interpolation element has arbitrarily near-minimal actual
holomorphic representatives, not merely formal matrix-norm witnesses. -/
theorem calderonInterpolation_exists_near_minimal_family
    (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : CalderonInterpolation j z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CalderonFamily j, calderonClass j z f = x ∧ ‖f‖ < ‖x‖ + ε :=
  Submodule.Quotient.norm_mk_lt x hε

theorem calderonInterpolation_norm_lt_iff (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (x : CalderonInterpolation j z) (r : ℝ) :
    ‖x‖ < r ↔ ∃ f : CalderonFamily j, calderonClass j z f = x ∧ ‖f‖ < r :=
  QuotientAddGroup.norm_lt_iff

def calderonValueLinear (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    CalderonInterpolation j z →ₗ[ℂ] E₁ :=
  (calderonEvaluationKernel j z).liftQ (calderonEvaluation j z).toLinearMap le_rfl

@[simp] theorem calderonValueLinear_class (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (f : CalderonFamily j) :
    calderonValueLinear j z (calderonClass j z f) = calderonEvaluation j z f := rfl

theorem calderonValueLinear_bound (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (x : CalderonInterpolation j z) :
    ‖calderonValueLinear j z x‖ ≤ max ‖j‖ 1 * ‖x‖ := by
  have hK : 0 < max ‖j‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [mul_comm (max ‖j‖ 1) ‖x‖]
  apply (div_le_iff₀ hK).mp
  apply QuotientAddGroup.le_norm_iff.mpr
  intro f hf
  change calderonClass j z f = x at hf
  rw [← hf, calderonValueLinear_class]
  exact (div_le_iff₀ hK).mpr (by
    simpa only [mul_comm] using calderonEvaluation_bound j z f)

/-- The interpolation quotient is realized injectively in the original
ambient Banach space by the value of its holomorphic representatives. -/
def calderonValue (j : E₀ →L[ℂ] E₁) (z : ℂ) : CalderonInterpolation j z →L[ℂ] E₁ :=
  (calderonValueLinear j z).mkContinuous (max ‖j‖ 1)
    (fun x : CalderonInterpolation j z => calderonValueLinear_bound j z x)

@[simp] theorem calderonValue_class (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (f : CalderonFamily j) :
    calderonValue j z (calderonClass j z f) = calderonEvaluation j z f := rfl

theorem calderonValue_injective (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    Function.Injective (calderonValue j z) := by
  change Function.Injective (calderonValueLinear j z)
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl

def calderonFromRaw (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    CalderonRawFamily j →ₗ[ℂ] CalderonInterpolation j z :=
  (calderonClass j z).comp (calderonBoundaryEquiv j).toLinearMap

theorem calderonFromRaw_norm_le (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (p : CalderonRawFamily j) :
    ‖calderonFromRaw j z p‖ ≤
      max ‖p.val.1‖ ‖(p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary‖ :=
  calderonClass_norm_le j z (calderonBoundaryEquiv j p)

@[simp] theorem calderonValue_fromRaw (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (p : CalderonRawFamily j) :
    calderonValue j z (calderonFromRaw j z p) = (p.val.2 : ℂ →ᵇ E₁) z := by
  change calderonRawEvaluation j z
    ((calderonBoundaryEquiv j).symm (calderonBoundaryEquiv j p)) = _
  rw [(calderonBoundaryEquiv j).symm_apply_apply]
  rfl

end Parcet.Analysis
