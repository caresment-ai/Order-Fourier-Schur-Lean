import Parcet.GroupTrace.RepresentedTraceContinuity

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

set_option maxHeartbeats 2000000 in
/-- Discharge positivity and quadratic pairing for the actual continuous
represented trace. Only the operator/absolute-trace pairing remains. -/
theorem represented_pairing_unregularized
    (hpair : ∀ X Y : matrixActionRange (G := G) (ι := ι), ‖representedTraceCLM (G := G) (ι := ι) (X * Y)‖ ≤
      ‖X‖ * (representedTraceCLM (G := G) (ι := ι) (CFC.sqrt (star Y * Y))).re)
    (F H : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceCLM (G := G) (ι := ι) (F * H)‖ ≤
      Real.sqrt (Parcet.Analysis.dualTraceMoment
        (representedTraceCLM (G := G) (ι := ι)).toLinearMap H 0) *
      Real.sqrt (Real.sqrt (Parcet.Analysis.dualTraceMoment
        (representedTraceCLM (G := G) (ι := ι)).toLinearMap H 0)) *
      Real.sqrt (Real.sqrt (representedTraceCLM (G := G) (ι := ι)
        ((star F * F) * (star F * F))).re) := by
  exact Parcet.Analysis.actual_pairing_unregularized
    (representedTraceCLM (G := G) (ι := ι))
    (representedTraceCLM_positive (G := G) (ι := ι))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι)) hpair F H

end Parcet.GroupTrace
