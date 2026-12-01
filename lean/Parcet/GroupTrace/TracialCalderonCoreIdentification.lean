import Parcet.GroupTrace.TraceDensityCalderonEndpoint
import Parcet.GroupTrace.RepresentedCalderonDirect
import Parcet.GroupTrace.TracialCalderonOptimizedBound

/-!
# The independent Calderón norm equals the fourth sandwich norm on the core

Both endpoints are concrete: the represented operator norm and the proved
supremum of matrix-functional amplification norms. The two analytic
inequalities are instantiated here without an endpoint-bound hypothesis.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedRing
  calderonDirectRangeNormedGroup calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexNormedAlgebra calderonDirectRangeComplexModule
  calderonDirectRangeComplexNormedSpace calderonDirectDualNormedGroup
  calderonDirectDualSeminormedGroup calderonDirectDualComplexNormedSpace
  calderonDirectL4NormedGroup calderonDirectL4SeminormedGroup calderonDirectL4Norm
  calderonDirectL4ComplexModule calderonDirectL4ComplexNormedSpace
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

/-- The full, independently normed Calderón quotient of the two actual endpoints. -/
abbrev representedTracialCalderonSpace (G : Type*) [Group G]
    (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  CalderonInterpolation (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)

/-- Every genuine family representing a bounded density dominates its sandwich norm. -/
theorem representedTracialCalderon_sandwich_le_family
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι)))
    (X : matrixActionRange (G := G) (ι := ι))
    (hf : calderonEvaluation (representedL1CbInclusion (G := G) (ι := ι))
      (1 / 4 : ℂ) f = representedL1CbInclusion (G := G) (ι := ι) X) :
    representedTracialL4SandwichNorm (G := G) (ι := ι)
      (representedTracialL4Inclusion (G := G) (ι := ι) X) ≤ ‖f‖ :=
  representedCalderon_sandwich_le_family_of_endpoint (G := G) (ι := ι)
    (representedL1CbInclusion (G := G) (ι := ι))
    (representedL1CbEvaluation (G := G) (ι := ι))
    (representedL1CbEvaluation_inclusion (G := G) (ι := ι))
    (representedL1CbEvaluation_scalarSandwich_bound (G := G) (ι := ι)) f X hf

/-- Exact equality of the independent quotient norm and the concrete matrix norm. -/
theorem representedTracialCalderonCore_norm
    (X : matrixActionRange (G := G) (ι := ι)) :
    ‖calderonCore (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ) X‖ =
      representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) := by
  apply le_antisymm
  · have h := represented_calderonCore_le_sandwich_of_amplifications (G := G) (ι := ι)
      (representedL1CbInclusion (G := G) (ι := ι))
      (representedL1CbInclusion_bound_of_amplifications (G := G) (ι := ι)) X
    have hquarter : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
    rw [hquarter] at h
    exact h
  · exact representedCalderon_sandwich_le_core_of_endpoint (G := G) (ι := ι)
      (representedL1CbInclusion (G := G) (ι := ι))
      (representedL1CbEvaluation (G := G) (ι := ι))
      (representedL1CbEvaluation_inclusion (G := G) (ι := ι))
      (representedL1CbEvaluation_scalarSandwich_bound (G := G) (ι := ι)) X

end Parcet.GroupTrace
