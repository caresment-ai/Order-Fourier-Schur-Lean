import Parcet.Analysis.DualFamily
import Parcet.Analysis.SourceGram

noncomputable section
namespace Parcet.Analysis
variable {A : Type*} [CStarAlgebra A]

theorem dualTestFamily_gram (G L : A) (z : ℂ)
    (hL : IsSelfAdjoint L) (hc : Commute (star G * G) L) :
    star (dualTestFamily G L z) * dualTestFamily G L z =
      (star G * G) * NormedSpace.exp ℂ
        (((2 * (((2 - z) / 3 : ℂ).re : ℂ) - 1) : ℂ) • L) := by
  unfold dualTestFamily
  exact sourceFamily_gram G L _ hL hc

end Parcet.Analysis
