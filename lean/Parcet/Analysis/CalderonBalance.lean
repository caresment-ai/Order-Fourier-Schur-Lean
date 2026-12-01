import Parcet.Analysis.CalderonCore

/-!
# Geometric endpoint bounds for the independent interpolation norm

An explicit scalar exponential balances the two boundary norms while
preserving the value at the interpolation point. This is a bound in the
actual quotient of all admissible families, not a new norm definition.
-/

noncomputable section

namespace Parcet.Analysis

open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

def calderonBalanceFactor (θ C : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((θ : ℂ) - z) * (Real.log C : ℂ))

theorem calderonBalanceFactor_differentiable (θ C : ℝ) :
    Differentiable ℂ (calderonBalanceFactor θ C) :=
  Complex.differentiable_exp.comp
    (((differentiable_const (θ : ℂ)).sub differentiable_id).mul_const (Real.log C : ℂ))

@[simp] theorem calderonBalanceFactor_self (θ C : ℝ) :
    calderonBalanceFactor θ C (θ : ℂ) = 1 := by
  simp [calderonBalanceFactor]

theorem calderonBalanceFactor_norm_exp (θ C : ℝ) (z : ℂ) :
    ‖calderonBalanceFactor θ C z‖ = Real.exp ((θ - z.re) * Real.log C) := by
  simp [calderonBalanceFactor, Complex.norm_exp, Complex.mul_re]

theorem calderonBalanceFactor_norm (θ : ℝ) {C : ℝ} (hC : 0 < C) (z : ℂ) :
    ‖calderonBalanceFactor θ C z‖ = C ^ (θ - z.re) := by
  rw [calderonBalanceFactor_norm_exp, Real.rpow_def_of_pos hC, mul_comm]

theorem calderonBalanceFactor_strip_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (C : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖calderonBalanceFactor θ C z‖ ≤ Real.exp |Real.log C| := by
  have hd : |θ - z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [calderonBalanceFactor_norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (θ - z.re) * Real.log C ≤ |(θ - z.re) * Real.log C| := le_abs_self _
    _ = |θ - z.re| * |Real.log C| := abs_mul _ _
    _ ≤ 1 * |Real.log C| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ = |Real.log C| := one_mul _

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- An entire core-valued family with operator boundary at most one and
the other boundary at most `C` yields the exact geometric interpolation
bound for the independently defined constant-family inclusion. -/
theorem calderonCore_norm_le_geometric (j : E₀ →L[ℂ] E₁)
    (F : ℂ → E₀) (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M)
    {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hleft : ∀ t : ℝ, ‖F (stripLeftBoundary t)‖ ≤ 1)
    (hright : ∀ t : ℝ, ‖j (F (stripRightBoundary t))‖ ≤ C) :
    ‖calderonCore j (θ : ℂ) (F (θ : ℂ))‖ ≤ C ^ θ := by
  let B : ℂ → E₀ := fun z => calderonBalanceFactor θ C z • F z
  have hB : Differentiable ℂ B := (calderonBalanceFactor_differentiable θ C).smul hF
  have hbound : ∀ z ∈ verticalClosedStrip 0 1,
      ‖B z‖ ≤ Real.exp |Real.log C| * M := by
    intro z hz
    change ‖calderonBalanceFactor θ C z • F z‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (calderonBalanceFactor_strip_bound hθ0 hθ1 C hz) (hM z hz)
      (norm_nonneg _) (Real.exp_nonneg _)
  have hBL (t : ℝ) : ‖B (stripLeftBoundary t)‖ ≤ C ^ θ := by
    change ‖calderonBalanceFactor θ C (stripLeftBoundary t) • F (stripLeftBoundary t)‖ ≤ _
    rw [norm_smul, calderonBalanceFactor_norm θ hC, stripLeftBoundary_re, sub_zero]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hleft t) (Real.rpow_nonneg hC.le θ)
  have hBR (t : ℝ) : ‖j (B (stripRightBoundary t))‖ ≤ C ^ θ := by
    change ‖j (calderonBalanceFactor θ C (stripRightBoundary t) • F (stripRightBoundary t))‖ ≤ _
    rw [map_smul, norm_smul, calderonBalanceFactor_norm θ hC, stripRightBoundary_re]
    calc
      C ^ (θ - 1) * ‖j (F (stripRightBoundary t))‖ ≤ C ^ (θ - 1) * C :=
        mul_le_mul_of_nonneg_left (hright t) (Real.rpow_nonneg hC.le _)
      _ = C ^ θ := by
        simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add hC (θ - 1) 1).symm
  have h := calderonCore_norm_le_of_analytic_family j B hB
    (Real.exp |Real.log C| * M) hbound
    (z := (θ : ℂ)) ⟨hθ0, hθ1⟩ (Real.rpow_nonneg hC.le θ) (Real.rpow_nonneg hC.le θ) hBL hBR
  simpa only [B, calderonBalanceFactor_self, one_smul, max_self] using h

theorem calderonCore_quarter_bound (j : E₀ →L[ℂ] E₁)
    (F : ℂ → E₀) (hF : Differentiable ℂ F) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M)
    {C : ℝ} (hC : 0 < C)
    (hleft : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1)
    (hright : ∀ z : ℂ, z.re = 1 → ‖j (F z)‖ ≤ C) :
    ‖calderonCore j ((1 / 4 : ℝ) : ℂ) (F ((1 / 4 : ℝ) : ℂ))‖ ≤ C ^ (1 / 4 : ℝ) :=
  calderonCore_norm_le_geometric j F hF M hM
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hC
    (fun t => hleft _ (stripLeftBoundary_re t))
    (fun t => hright _ (stripRightBoundary_re t))

end Parcet.Analysis
