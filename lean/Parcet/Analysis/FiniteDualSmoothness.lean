import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-!
# Quadratic smoothness controls the finite-dimensional dual midpoint gap

The norming vectors are obtained by actual compactness of the unit ball.
No dual representation or reflexivity hypothesis is used.
-/

noncomputable section

namespace Parcet.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem finite_dual_exists_norming_vector (f : NormedSpace.Dual ℂ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ f x = (‖f‖ : ℂ) := by
  letI finiteDualNormingProperSpace : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (by exact ⟨0, by simp⟩) f.continuous.norm.continuousOn
  have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hop : ‖f‖ ≤ ‖f x‖ := by
    have h := ContinuousLinearMap.opNorm_le_of_unit_norm
      (f := f.restrictScalars ℝ) (norm_nonneg (f x)) (fun y hy =>
        hmax (by simpa only [Metric.mem_closedBall, dist_zero_right, hy] using (le_refl (1 : ℝ))))
    simpa only [ContinuousLinearMap.norm_restrictScalars] using h
  have hnorm : ‖f x‖ = ‖f‖ := le_antisymm (f.unit_le_opNorm x hxnorm) hop
  obtain ⟨c, hc, hcf⟩ := Complex.exists_norm_eq_mul_self (f x)
  refine ⟨c • x, ?_, ?_⟩
  · simpa only [norm_smul, hc, one_mul] using hxnorm
  · rw [map_smul, smul_eq_mul, ← hcf, hnorm]

theorem finite_dual_quadratic_gap
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      ‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖ ≤ 2 + 4 * t ^ 2)
    (f g : NormedSpace.Dual ℂ E) (C : ℝ) (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖f + g‖ + t * ‖f - g‖ ≤ C * (2 + 4 * t ^ 2) := by
  obtain ⟨x, hx, hfx⟩ := finite_dual_exists_norming_vector (f + g)
  obtain ⟨y, hy, hgy⟩ := finite_dual_exists_norming_vector (f - g)
  have hvalue : f (x + (t : ℂ) • y) + g (x - (t : ℂ) • y) =
      (‖f + g‖ : ℂ) + (t : ℂ) * (‖f - g‖ : ℂ) := by
    calc
      _ = (f + g) x + (t : ℂ) * ((f - g) y) := by
        simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.sub_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hfx, hgy]
  have hC : 0 ≤ C := (norm_nonneg f).trans hf
  calc
    ‖f + g‖ + t * ‖f - g‖ =
        (f (x + (t : ℂ) • y) + g (x - (t : ℂ) • y)).re := by
      rw [hvalue]
      simp
    _ ≤ ‖f (x + (t : ℂ) • y)‖ + ‖g (x - (t : ℂ) • y)‖ := by
      rw [Complex.add_re]
      exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ C * ‖x + (t : ℂ) • y‖ + C * ‖x - (t : ℂ) • y‖ :=
      add_le_add (f.le_of_opNorm_le hf _) (g.le_of_opNorm_le hg _)
    _ = C * (‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖) := by ring
    _ ≤ C * (2 + 4 * t ^ 2) := mul_le_mul_of_nonneg_left (hsmooth x y hx hy t ht) hC

end Parcet.Analysis
