import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A strict scalar gain in a kernel direction

Normalizing a fourth-norm perturbation costs only fourth order in its
parameter. A positive linear trace term therefore yields a strict gain
near zero. The proof uses the actual derivative at zero and works for
arbitrary values of the unregularized objective.
-/

noncomputable section
namespace Parcet.Analysis

open Filter
open scoped Topology

def fourthKernelNormalizer (t : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (1 + t ^ 4)))⁻¹

@[simp] theorem fourthKernelNormalizer_zero : fourthKernelNormalizer 0 = 1 := by
  norm_num [fourthKernelNormalizer]

theorem fourthKernelNormalizer_pos (t : ℝ) : 0 < fourthKernelNormalizer t := by
  unfold fourthKernelNormalizer
  positivity

theorem fourthKernelNormalizer_mul_root (t : ℝ) :
    fourthKernelNormalizer t * Real.sqrt (Real.sqrt (1 + t ^ 4)) = 1 := by
  apply inv_mul_cancel₀
  positivity

theorem fourthKernelNormalizer_hasDerivAt :
    HasDerivAt fourthKernelNormalizer 0 0 := by
  have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 4) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 4).const_add 1
  have hs := hp.sqrt (by norm_num)
  have hss := hs.sqrt (by norm_num)
  have hi := hss.inv (by norm_num)
  simpa [fourthKernelNormalizer] using hi

/-- A strictly positive linear penalty beats fourth-order normalization.
No sign condition on the original objective or trace value is needed. -/
theorem exists_fourthKernelNormalizer_gain (a b c : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ a + b * c <
      fourthKernelNormalizer t ^ 2 * a + b * fourthKernelNormalizer t * (c + t) := by
  let g : ℝ → ℝ := fun t =>
    fourthKernelNormalizer t ^ 2 * a + b * fourthKernelNormalizer t * (c + t)
  have hg0 : g 0 = a + b * c := by simp [g]
  have hd : HasDerivAt g b 0 := by
    have h := ((fourthKernelNormalizer_hasDerivAt.pow 2).mul_const a).add
      ((fourthKernelNormalizer_hasDerivAt.const_mul b).mul
        ((hasDerivAt_id (0 : ℝ)).const_add c))
    simpa [g] using h
  by_contra h
  push_neg at h
  have hle : b ≤ 0 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t⁻¹ * (g (0 + t) - g 0) ≤ 0
    rw [zero_add, hg0]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr (h t ht))
  exact (not_le_of_gt hb) hle

end Parcet.Analysis
