import Parcet.Analysis.LeftBoundaryAlgebra
import Parcet.Analysis.RegularizedInverse
import Parcet.Analysis.InversePositivity
import Parcet.Analysis.SourceGram

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Actual left boundary Gram identity. -/
theorem sourceFamily_left_gram (F : A) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 0) :
    star (sourceFamily F (CFC.log (regularizedGram F ε)) z) *
      sourceFamily F (CFC.log (regularizedGram F ε)) z =
      (star F * F) * NormedSpace.exp ℂ (-CFC.log (regularizedGram F ε)) := by
  rw [sourceFamily_gram F _ z (regularizedGram_log_selfAdjoint F ε)
    (regularizedGram_log_commute F ε (regularizedGram_exp_log F hε)), hz]
  norm_num

/-- The left boundary Gram is bounded above by the identity. -/
theorem sourceFamily_left_gram_le_one [IsOrderedAddMonoid A]
    (F : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    star (sourceFamily F (CFC.log (regularizedGram F ε)) z) *
      sourceFamily F (CFC.log (regularizedGram F ε)) z ≤ 1 := by
  rw [sourceFamily_left_gram F hε z hz]
  apply leftGram_le_one
  · exact regularizedGram_exp_neg_right F hε
  · let K := NormedSpace.exp ℂ (-CFC.log (regularizedGram F ε))
    change 0 ≤ (ε : ℂ) • K
    have he : (ε : ℂ) • K = ε • K := by
      exact IsScalarTower.algebraMap_smul ℂ ε K
    rw [he]
    exact smul_nonneg hε.le (regularizedGram_exp_neg_nonneg F ε)

end Parcet.Analysis
