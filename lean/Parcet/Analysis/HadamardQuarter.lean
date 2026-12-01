import Parcet.Analysis.HadamardMidpoint

/-!
# Three-lines estimate at the quarter point

The infinity--trace interpolation route to exponent four uses parameter
one quarter. This adapter retains the actual strip and endpoint
obligations and permits vanishing endpoint constants.
-/

noncomputable section
namespace Parcet.Analysis

open Set Complex.HadamardThreeLines

theorem hadamard_quarter_rpow
    (h : ℂ → ℂ) (a b M : ℝ)
    (hd : DiffContOnCl ℂ h (verticalStrip 0 1))
    (hM : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖h z‖ ≤ M)
    (ha : ∀ z : ℂ, z.re = 0 → ‖h z‖ ≤ a)
    (hb : ∀ z : ℂ, z.re = 1 → ‖h z‖ ≤ b) :
    ‖h ((1 / 4 : ℝ) : ℂ)‖ ≤ a ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
  have hz : ((1 / 4 : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ (((1 / 4 : ℝ) : ℂ)).re ∧ (((1 / 4 : ℝ) : ℂ)).re ≤ 1
    rw [Complex.ofReal_re]
    norm_num
  have hB : BddAbove ((norm ∘ h) '' verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hM z hz.1 hz.2
  have hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖h z‖ ≤ a := by
    intro z hz
    exact ha z hz
  have hright : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖h z‖ ≤ b := by
    intro z hz
    exact hb z hz
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' h hz hd hB hleft hright
  simpa only [Complex.ofReal_re, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h

end Parcet.Analysis
