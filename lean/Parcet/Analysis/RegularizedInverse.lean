import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The negative exponential is a right inverse of the positive exponential. -/
theorem exp_mul_exp_neg_eq_one (L : A) :
    NormedSpace.exp ℂ L * NormedSpace.exp ℂ (-L) = 1 := by
  have hc : Commute L (-L) := (Commute.refl L).neg_right
  rw [← NormedSpace.exp_add_of_commute hc, add_neg_cancel, NormedSpace.exp_zero]

/-- The negative exponential is also a left inverse. -/
theorem exp_neg_mul_exp_eq_one (L : A) :
    NormedSpace.exp ℂ (-L) * NormedSpace.exp ℂ L = 1 := by
  have hc : Commute (-L) L := (Commute.refl L).neg_left
  rw [← NormedSpace.exp_add_of_commute hc, neg_add_cancel, NormedSpace.exp_zero]

variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

/-- The actual CFC logarithm supplies a right inverse, without an inverse hypothesis. -/
theorem regularizedGram_exp_neg_right (F : A) {ε : ℝ} (hε : 0 < ε) :
    regularizedGram F ε *
      NormedSpace.exp ℂ (-CFC.log (regularizedGram F ε)) = 1 := by
  calc
    _ = NormedSpace.exp ℂ (CFC.log (regularizedGram F ε)) *
        NormedSpace.exp ℂ (-CFC.log (regularizedGram F ε)) := by
          rw [regularizedGram_exp_log F hε]
    _ = 1 := exp_mul_exp_neg_eq_one _

end Parcet.Analysis
