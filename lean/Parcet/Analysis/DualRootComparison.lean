import Parcet.Analysis.DualScalarBounds

namespace Parcet.Analysis

/-- Cube comparison implies root comparison on the nonnegative cone. -/
theorem dual_cube_root_le (a b : ℝ) (hb : 0 ≤ b)
    (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hn
  have hba : b < a := lt_of_not_ge hn
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have h1 : 0 < a - b := sub_pos.mpr hba
  have h2 : 0 < a ^ 2 + a * b + b ^ 2 := by
    have hab : 0 ≤ a * b := mul_nonneg ha.le hb
    have hsq : 0 < a ^ 2 := pow_pos ha 2
    linarith [sq_nonneg b]
  have hp := mul_pos h1 h2
  nlinarith

/-- The right regularized Gram comparison without an assumed root ordering. -/
theorem dual_right_bound_of_cube_relation (a b ε : ℝ)
    (hb : 0 < b) (hε : 0 ≤ ε)
    (h : b ^ 3 = a ^ 3 + ε) :
    a ^ 3 / b ≤ a ^ 2 := by
  apply dual_right_scalar_bound a b hb
  apply dual_cube_root_le a b hb.le
  linarith

/-- The left regularized Gram comparison in the same root coordinates. -/
theorem dual_left_bound_of_cube_relation (x b ε : ℝ)
    (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (h : b ^ 3 = x + ε) :
    x * b ≤ b ^ 4 := by
  apply dual_left_scalar_bound x b hb
  linarith

/-- The square root of the left Gram is bounded by the regularized root square. -/
theorem dual_left_sqrt_of_cube_relation (x b ε : ℝ)
    (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (h : b ^ 3 = x + ε) (u : ℝ) (hu : u ^ 2 = x * b) :
    u ≤ b ^ 2 := by
  apply dual_left_sqrt_bound u b
  rw [hu]
  exact dual_left_bound_of_cube_relation x b ε hb hε h

end Parcet.Analysis
