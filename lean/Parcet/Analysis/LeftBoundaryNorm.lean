import Parcet.Analysis.LeftBoundary
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A] in
/-- A Gram norm bound implies the required operator norm bound. -/
theorem norm_le_one_of_gram_norm (B : A)
    (h : ‖star B * B‖ ≤ 1) : ‖B‖ ≤ 1 := by
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg B]

/-- Left boundary norm, using monotonicity of the norm on the positive cone. -/
theorem sourceFamily_left_norm (F : A) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 0) :
    ‖sourceFamily F (CFC.log (regularizedGram F ε)) z‖ ≤ 1 := by
  apply norm_le_one_of_gram_norm
  have h := sourceFamily_left_gram_le_one F hε z hz
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).2 h

end Parcet.Analysis
