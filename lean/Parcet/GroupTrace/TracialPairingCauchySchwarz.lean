import Parcet.GroupTrace.TracialHolderCore
import Parcet.Analysis.ActualPairingInterpolation

noncomputable section
namespace Parcet.GroupTrace

universe uG uι
variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

/-- Actual trace pairing, bounded by the two concrete quadratic moments.
Cyclicity is needed to turn the left Gram of the first factor into
its right Gram. -/
theorem representedTrace_pairing_cauchy_schwarz
    (X Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (X * Y)‖ ≤
      Real.sqrt (representedTrace (star X * X)).re *
        Real.sqrt (representedTrace (star Y * Y)).re := by
  have hx : ‖representedCoefficientHilbert (star X)‖ =
      Real.sqrt (representedTrace (star X * X)).re := by
    rw [← representedTrace_mul X (star X)]
    have h := representedCoefficientHilbert_norm_sq (star X)
    rw [star_star] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hy : ‖representedCoefficientHilbert Y‖ =
      Real.sqrt (representedTrace (star Y * Y)).re := by
    rw [← representedCoefficientHilbert_norm_sq Y, Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖representedTrace (X * Y)‖ =
        ‖@inner ℂ _ _ (representedCoefficientHilbert (star X))
          (representedCoefficientHilbert Y)‖ := by
      rw [representedCoefficientHilbert_inner, star_star]
    _ ≤ ‖representedCoefficientHilbert (star X)‖ *
        ‖representedCoefficientHilbert Y‖ := norm_inner_le_norm _ _
    _ = _ := by rw [hx, hy]

end Parcet.GroupTrace
