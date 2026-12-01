import Parcet.Analysis.InverseQuarterLimit

/-!
# Removing a scalar error from a fourth-root interpolation bound

The fixed error coefficient may be arbitrary. Only continuity at zero and
nonnegativity of the prescribed fourth norm are used.
-/

namespace Parcet.Analysis

open Filter Set
open scoped Topology

/-- A family of fourth-root bounds with a vanishing linear error recovers
exactly the prescribed nonnegative norm. -/
theorem le_of_regularized_fourth_root_bound {r s K : ℝ} (hs : 0 ≤ s)
    (h : ∀ ε : ℝ, 0 < ε → r ≤ (s ^ 4 + ε * K) ^ (1 / 4 : ℝ)) : r ≤ s := by
  have ht : Tendsto (fun ε : ℝ => (s ^ 4 + ε * K) ^ (1 / 4 : ℝ))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((s ^ 4) ^ (1 / 4 : ℝ))) := by
    have hc : Continuous (fun ε : ℝ => (s ^ 4 + ε * K) ^ (1 / 4 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
        (continuous_const.add (continuous_id.mul continuous_const))
    simpa only [zero_mul, add_zero] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  have he : (s ^ 4) ^ (1 / 4 : ℝ) = s := by
    simpa only [one_div] using Real.pow_rpow_inv_natCast hs (by norm_num : (4 : ℕ) ≠ 0)
  rw [he] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

end Parcet.Analysis
