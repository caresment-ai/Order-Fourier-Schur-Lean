import Mathlib.Analysis.Complex.Hadamard

/-!
# Midpoint form of Hadamard's three-lines theorem for D025

This file uses the actual scalar theorem in the pinned Mathlib revision.
The boundedness, differentiability, and boundary estimates of the
particular operator-valued families are separate obligations; this
adapter does not assume or establish their existence.
-/

noncomputable section

namespace Parcet.Analysis

open Set
open Complex.HadamardThreeLines

/-- The scalar midpoint estimate on the closed unit vertical strip,
with explicit uniform and boundary bounds and no positivity restriction
on the boundary constants. -/
theorem hadamard_midpoint_sqrt
    (h : ℂ → ℂ) (a b M : ℝ)
    (hd : DiffContOnCl ℂ h (verticalStrip 0 1))
    (hM : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖h z‖ ≤ M)
    (ha : ∀ z : ℂ, z.re = 0 → ‖h z‖ ≤ a)
    (hb : ∀ z : ℂ, z.re = 1 → ‖h z‖ ≤ b) :
    ‖h ((1 / 2 : ℝ) : ℂ)‖ ≤ Real.sqrt a * Real.sqrt b := by
  have hz : ((1 / 2 : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ (((1 / 2 : ℝ) : ℂ)).re ∧ (((1 / 2 : ℝ) : ℂ)).re ≤ 1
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
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' h hz hd hB hleft hright
  simpa only [Complex.ofReal_re, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] using hi

/-- Constant in the regularized fourth-moment interpolation argument.
The center value and the two boundary estimates must be supplied by
the actual holomorphic families in the subsequent operator proof. -/
theorem hadamard_fourth_moment_bound
    (h : ℂ → ℂ) (a b m M c : ℝ)
    (hd : DiffContOnCl ℂ h (verticalStrip 0 1))
    (hM : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖h z‖ ≤ M)
    (ha : ∀ z : ℂ, z.re = 0 → ‖h z‖ ≤ a)
    (hb : ∀ z : ℂ, z.re = 1 → ‖h z‖ ≤ b * Real.sqrt m)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hc : ‖h ((1 / 2 : ℝ) : ℂ)‖ = c) :
    c ≤ Real.sqrt (a * b) * Real.sqrt (Real.sqrt m) := by
  have hi := hadamard_midpoint_sqrt h a (b * Real.sqrt m) M hd hM ha hb
  rw [hc, Real.sqrt_mul hb0, ← mul_assoc, ← Real.sqrt_mul ha0] at hi
  exact hi

end Parcet.Analysis
