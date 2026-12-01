import Parcet.Analysis.DualRootComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Parcet.Analysis

/-- The actual nonnegative real cube root satisfies the required cube relation. -/
theorem dual_real_cube_root_cube (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Right endpoint scalar bound on the original nonnegative Gram spectrum. -/
theorem dual_right_real_power_bound (x ε : ℝ)
    (hx : 0 ≤ x) (hε : 0 < ε) :
    x / ((x + ε) ^ (1 / 3 : ℝ)) ≤
      (x ^ (1 / 3 : ℝ)) ^ 2 := by
  have hp : 0 < x + ε := by linarith
  have ha := dual_real_cube_root_cube x hx
  have hb := dual_real_cube_root_cube (x + ε) hp.le
  have hbp := Real.rpow_pos_of_pos hp (1 / 3 : ℝ)
  have hr : ((x + ε) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
      (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) + ε := by rw [ha, hb]
  have h := dual_right_bound_of_cube_relation _ _ ε hbp hε.le hr
  rw [ha] at h
  exact h

/-- Left endpoint squared Gram comparison on the same spectrum. -/
theorem dual_left_real_power_bound (x ε : ℝ)
    (hx : 0 ≤ x) (hε : 0 < ε) :
    x * ((x + ε) ^ (1 / 3 : ℝ)) ≤
      ((x + ε) ^ (1 / 3 : ℝ)) ^ 4 := by
  have hp : 0 < x + ε := by linarith
  exact dual_left_bound_of_cube_relation x _ ε
    (Real.rpow_nonneg hp.le _) hε.le
    (dual_real_cube_root_cube _ hp.le)

end Parcet.Analysis
