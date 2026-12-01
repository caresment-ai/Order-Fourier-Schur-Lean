import Parcet.Analysis.CalderonInterpolation
import Parcet.Analysis.CalderonAdmissible

/-!
# The bounded core inside the genuine interpolation quotient

The inclusion is defined by constant families. Injectivity of evaluation
identifies it with the value of every other admissible family at the same
point. Thus all such families give bounds for one independently defined
norm on the core.
-/

noncomputable section

namespace Parcet.Analysis

open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

def calderonConstantRaw (j : E₀ →L[ℂ] E₁) (x : E₀) : CalderonRawFamily j :=
  calderonRawOfCoreFunction j (fun _ : ℂ => x) (differentiable_const x) ‖x‖
    (fun _ _ => le_rfl)

/-- The independently specified constant-family inclusion of the core. -/
def calderonCore (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) : CalderonInterpolation j z :=
  calderonFromRaw j z (calderonConstantRaw j x)

@[simp] theorem calderonValue_core (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) :
    calderonValue j z (calderonCore j z x) = j x := by
  rw [calderonCore, calderonValue_fromRaw]
  rfl

def calderonCoreLinear (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    E₀ →ₗ[ℂ] CalderonInterpolation j z where
  toFun := calderonCore j z
  map_add' x y := by
    apply calderonValue_injective j z
    rw [map_add, calderonValue_core, calderonValue_core, calderonValue_core, map_add]
  map_smul' c x := by
    apply calderonValue_injective j z
    rw [map_smul, calderonValue_core, calderonValue_core, map_smul]
    rfl

theorem calderonCore_norm_le (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) :
    ‖calderonCore j z x‖ ≤ max ‖x‖ ‖j x‖ := by
  have hg : (calderonConstantRaw j x).val.1 = BoundedContinuousFunction.const ℝ x := by
    ext t
    rfl
  have hh : ((calderonConstantRaw j x).val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary =
      BoundedContinuousFunction.const ℝ (j x) := by
    ext t
    rfl
  have h := calderonFromRaw_norm_le j z (calderonConstantRaw j x)
  simpa only [hg, hh, BoundedContinuousFunction.norm_const_eq] using h

theorem calderonCore_norm_le_operator_bound (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) :
    ‖calderonCore j z x‖ ≤ max ‖j‖ 1 * ‖x‖ := by
  apply (calderonCore_norm_le j z x).trans
  apply max_le
  · have h := le_max_right ‖j‖ 1
    nlinarith [norm_nonneg x]
  · exact (j.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))

def calderonCoreInclusion (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    E₀ →L[ℂ] CalderonInterpolation j z :=
  (calderonCoreLinear j z).mkContinuous (max ‖j‖ 1)
    (fun x : E₀ => calderonCore_norm_le_operator_bound j z x)

@[simp] theorem calderonCoreInclusion_apply (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) :
    calderonCoreInclusion j z x = calderonCore j z x := rfl

theorem calderonCore_injective (j : E₀ →L[ℂ] E₁) (hj : Function.Injective j) (z : ℂ) :
    Function.Injective (calderonCore j z) := by
  intro x y h
  apply hj
  simpa only [calderonValue_core] using congrArg (calderonValue j z) h

/-- Every genuine admissible family with the same value represents the
same core element; this uses the independently proved evaluation injection. -/
theorem calderonCore_eq_of_value (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (f : CalderonFamily j) (x : E₀) (h : calderonEvaluation j z f = j x) :
    calderonClass j z f = calderonCore j z x := by
  apply calderonValue_injective j z
  rw [calderonValue_class, calderonValue_core]
  exact h

theorem calderonCore_norm_le_of_analytic_family (j : E₀ →L[ℂ] E₁)
    (F : ℂ → E₀) (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hleft : ∀ t : ℝ, ‖F (stripLeftBoundary t)‖ ≤ a)
    (hright : ∀ t : ℝ, ‖j (F (stripRightBoundary t))‖ ≤ b) :
    ‖calderonCore j z (F z)‖ ≤ max a b := by
  let p := calderonRawOfCoreFunction j F hF M hM
  have he : calderonFromRaw j z p = calderonCore j z (F z) := by
    apply calderonValue_injective j z
    rw [calderonValue_fromRaw, calderonValue_core]
    exact calderonRawOfCoreFunction_strip j F hF M hM hz
  calc
    ‖calderonCore j z (F z)‖ = ‖calderonFromRaw j z p‖ := congrArg norm he.symm
    _ ≤ ‖calderonBoundaryEquiv j p‖ := calderonClass_norm_le j z _
    _ ≤ max a b := calderonRawOfCoreFunction_boundary_bound j F hF M hM ha hb hleft hright

end Parcet.Analysis
