import Parcet.Analysis.AbsolutePairingClosure
import Parcet.GroupTrace.ConcretePairingInterpolation

noncomputable section
namespace Parcet.GroupTrace

universe uG uι
variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

variable [Nontrivial (matrixActionRange (G := G) (ι := ι))]
variable [PartialOrder (matrixActionRange (G := G) (ι := ι))]
variable [StarOrderedRing (matrixActionRange (G := G) (ι := ι))]
variable [IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι))]

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

omit [Nontrivial (matrixActionRange (G := G) (ι := ι))]
  [IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι))] in
theorem representedTraceCLM_absolute_pairing
    (X Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceCLM (G := G) (ι := ι) (X * Y)‖ ≤
      ‖X‖ * (representedTraceCLM (G := G) (ι := ι) (CFC.sqrt (star Y * Y))).re := by
  exact Parcet.Analysis.absolute_trace_pairing
    (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι)) X Y

/-- The concrete unregularized trace inequality, without any pairing
hypothesis. Compatible order and nontriviality remain explicit instances. -/
theorem represented_pairing_unconditional
    (F H : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceCLM (G := G) (ι := ι) (F * H)‖ ≤
      Real.sqrt (Parcet.Analysis.dualTraceMoment
        (representedTraceCLM (G := G) (ι := ι)).toLinearMap H 0) *
      Real.sqrt (Real.sqrt (Parcet.Analysis.dualTraceMoment
        (representedTraceCLM (G := G) (ι := ι)).toLinearMap H 0)) *
      Real.sqrt (Real.sqrt (representedTraceCLM (G := G) (ι := ι)
        ((star F * F) * (star F * F))).re) := by
  exact represented_pairing_unregularized (G := G) (ι := ι)
    (representedTraceCLM_absolute_pairing (G := G) (ι := ι)) F H

end Parcet.GroupTrace
