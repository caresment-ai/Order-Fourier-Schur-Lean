import Parcet.Analysis.BoundaryMoments
import Mathlib.Tactic

namespace Parcet.Analysis

/-- Root-coordinate form of the right dual Gram bound, valid also at zero. -/
theorem dual_right_scalar_bound (a b : ℝ)
    (hb : 0 < b) (hab : a ≤ b) :
    a ^ 3 / b ≤ a ^ 2 := by
  apply (div_le_iff₀ hb).2
  calc
    a ^ 3 = a ^ 2 * a := by ring
    _ ≤ a ^ 2 * b := mul_le_mul_of_nonneg_left hab (sq_nonneg a)

/-- Left dual Gram bound in root coordinates. -/
theorem dual_left_scalar_bound (x b : ℝ)
    (hb : 0 ≤ b) (hx : x ≤ b ^ 3) :
    x * b ≤ b ^ 4 := by
  calc
    x * b ≤ b ^ 3 * b := mul_le_mul_of_nonneg_right hx hb
    _ = b ^ 4 := by ring

/-- The square-root step needed for the trace norm, in ordered real coordinates. -/
theorem dual_left_sqrt_bound (u b : ℝ)
    (h : u ^ 2 ≤ b ^ 4) :
    u ≤ b ^ 2 := by
  by_contra hn
  have hlt : b ^ 2 < u := lt_of_not_ge hn
  have hp : 0 < u - b ^ 2 := sub_pos.mpr hlt
  have hs : 0 < u + b ^ 2 := by
    nlinarith [sq_nonneg b]
  have hm := mul_pos hp hs
  nlinarith

end Parcet.Analysis
