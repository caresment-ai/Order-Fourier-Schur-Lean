import Parcet.Analysis.DualGram
import Parcet.Analysis.RightTrace
import Parcet.Analysis.SourceGram

noncomputable section
namespace Parcet.Analysis
variable {A : Type*} [CStarAlgebra A]

theorem dualTestFamily_left_gram (G L : A) (z : ℂ)
    (hL : IsSelfAdjoint L) (hc : Commute (star G * G) L)
    (hz : z.re = 0) :
    star (dualTestFamily G L z) * dualTestFamily G L z =
      (star G * G) * NormedSpace.exp ℂ ((1 / 3 : ℂ) • L) := by
  rw [dualTestFamily_gram G L z hL hc, dualTestFamily_parameter_re, hz]
  norm_num

theorem dualTestFamily_right_gram (G L : A) (z : ℂ)
    (hL : IsSelfAdjoint L) (hc : Commute (star G * G) L)
    (hz : z.re = 1) :
    star (dualTestFamily G L z) * dualTestFamily G L z =
      (star G * G) * NormedSpace.exp ℂ ((-1 / 3 : ℂ) • L) := by
  rw [dualTestFamily_gram G L z hL hc, dualTestFamily_parameter_re, hz]
  norm_num

variable [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

theorem sourceFamily_right_trace_moment (τ : A →ₗ[ℂ] ℂ)
    (F : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    (τ (star (sourceFamily F (CFC.log (regularizedGram F ε)) z) *
      sourceFamily F (CFC.log (regularizedGram F ε)) z)).re =
      (τ ((star F * F) * (star F * F))).re +
        ε * (τ (star F * F)).re := by
  exact rightBoundary_trace_re τ F _ ε
    (sourceFamily_right_gram F ε (regularizedGram_exp_log F hε) z hz)

end Parcet.Analysis
