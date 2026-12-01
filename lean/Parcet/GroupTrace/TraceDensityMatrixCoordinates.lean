import Parcet.GroupTrace.TraceDensityMatrixUnits
import Parcet.Analysis.MatrixCoordinateEquiv

/-! # Onto finite matrix coordinates for all closed trace densities -/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] densityCoordinatesGroupDecidable
open scoped BigOperators

attribute [local instance] representedL1CbDensityNormedGroup representedL1CbDensitySeminormedGroup
  representedL1CbDensityAddCommGroup representedL1CbDensityAddCommMonoid
  representedL1CbDensityNormedSpace representedL1CbDensityModule
attribute [local instance] densityCoordinatesRangeCStar densityCoordinatesRangeNormed
  densityCoordinatesRangeSeminormed densityCoordinatesRangeAddGroup densityCoordinatesRangeAddMonoid
  densityCoordinatesRangeNormedSpace densityCoordinatesRangeModule

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- A closed matrix density is the finite sum of its inserted scalar entries.
The equality is pointwise in the operator dual, with no approximation premise. -/
theorem representedTraceDensityMatrixUnit_sum_entry
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    (∑ i : ι, ∑ j : ι, representedTraceDensityMatrixUnit (G := G) (ι := ι) i j
      (representedTraceDensityEntry (G := G) (ι := ι) i j f)) = f := by
  exact closedDual_matrixUnit_reconstruction
    (traceDensityClosedSubmodule (representedTraceCLM (G := G) (ι := ι)))
    (traceDensityClosedSubmodule (representedTraceCLM (G := G) (ι := Fin 1)))
    (representedTraceDensityEntry (G := G) (ι := ι))
    (representedTraceDensityMatrixUnit (G := G) (ι := ι))
    (representedScalarEntry (G := G) (ι := ι))
    (representedScalarMatrixUnit (G := G) (ι := ι))
    (representedTraceDensityEntry_apply (G := G) (ι := ι))
    (representedTraceDensityMatrixUnit_apply (G := G) (ι := ι))
    (representedScalarMatrixUnit_sum_entry (G := G) (ι := ι)) f

/-- Actual coordinate coherence with every matrix over the scalar closed trace-density space.
This is a continuous linear equivalence, with no product-norm isometry assertion. -/
noncomputable def representedTraceDensityMatrixCoordinatesEquiv :
    representedTraceDensitySpace (G := G) (ι := ι) ≃L[ℂ]
      Matrix ι ι (representedTraceDensitySpace (G := G) (ι := Fin 1)) :=
  matrixCoordinateEquiv (representedTraceDensityEntry (G := G) (ι := ι))
    (representedTraceDensityMatrixUnit (G := G) (ι := ι))
    (representedTraceDensityEntry_matrixUnit_apply (G := G) (ι := ι))
    (representedTraceDensityMatrixUnit_sum_entry (G := G) (ι := ι))

@[simp] theorem representedTraceDensityMatrixCoordinatesEquiv_apply
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (i j : ι) :
    representedTraceDensityMatrixCoordinatesEquiv (G := G) (ι := ι) f i j =
      representedTraceDensityEntry (G := G) (ι := ι) i j f := rfl

end Parcet.GroupTrace
