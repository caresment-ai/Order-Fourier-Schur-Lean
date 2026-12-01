import Parcet.GroupTrace.TraceDensityScalarComposition
import Parcet.GroupTrace.TraceDensityFinOne
import Parcet.GroupTrace.ScalarMatrixCoordinates
import Parcet.GroupTrace.TraceDensityCbCarrier
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

/-!
# Matrix entries and matrix units in the closed trace-density spaces

Extraction and insertion are the already constructed continuous density
sandwiches. Their coordinate identity is proved pointwise in the actual
operator dual, using only the literal bounded matrix-unit identity.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis
open scoped BigOperators

universe uG uι
variable {G : Type uG} [Group G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance densityCoordinatesGroupDecidable : DecidableEq G := Classical.decEq G

abbrev densityCoordinatesRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance
abbrev densityCoordinatesRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance
abbrev densityCoordinatesRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) :=
  (densityCoordinatesRangeNormed (G := G) (j := j)).toSeminormedAddCommGroup
abbrev densityCoordinatesRangeAddGroup {j : Type*} [Fintype j] [DecidableEq j] :
    AddCommGroup (matrixActionRange (G := G) (ι := j)) :=
  (densityCoordinatesRangeNormed (G := G) (j := j)).toAddCommGroup
abbrev densityCoordinatesRangeAddMonoid {j : Type*} [Fintype j] [DecidableEq j] :
    AddCommMonoid (matrixActionRange (G := G) (ι := j)) :=
  (densityCoordinatesRangeNormed (G := G) (j := j)).toAddCommMonoid
attribute [local instance] densityCoordinatesRangeCStar densityCoordinatesRangeNormed
  densityCoordinatesRangeSeminormed densityCoordinatesRangeAddGroup densityCoordinatesRangeAddMonoid
abbrev densityCoordinatesRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance
abbrev densityCoordinatesRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) :=
  (densityCoordinatesRangeNormedSpace (G := G) (j := j)).toModule
attribute [local instance] densityCoordinatesRangeNormedSpace densityCoordinatesRangeModule

attribute [local instance] representedL1CbDensityNormedGroup representedL1CbDensitySeminormedGroup
  representedL1CbDensityAddCommGroup representedL1CbDensityAddCommMonoid
  representedL1CbDensityNormedSpace representedL1CbDensityModule

/-- One matrix entry of a closed trace-density element, obtained by scalar rows and columns. -/
def representedTraceDensityEntry (i j : ι) :
    representedTraceDensitySpace (G := G) (ι := ι) →L[ℂ]
      representedTraceDensitySpace (G := G) (ι := Fin 1) :=
  representedTraceDensityScalarSandwich (G := G) (scalarCoordinateRow i) (scalarCoordinateColumn j)

/-- Insert a one-by-one closed trace-density element in a prescribed matrix position. -/
def representedTraceDensityMatrixUnit (i j : ι) :
    representedTraceDensitySpace (G := G) (ι := Fin 1) →L[ℂ]
      representedTraceDensitySpace (G := G) (ι := ι) :=
  representedTraceDensityScalarSandwich (G := G) (scalarCoordinateColumn i) (scalarCoordinateRow j)

/-- Entry extraction is the literal dual pullback with reversed test indices. -/
@[simp] theorem representedTraceDensityEntry_apply (i j : ι)
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := Fin 1)) :
    (representedTraceDensityEntry (G := G) i j f :
      matrixActionRange (G := G) (ι := Fin 1) →L[ℂ] ℂ) X =
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
        (representedScalarMatrixUnit (G := G) j i X) := rfl

/-- Insertion is the literal dual pullback by the reversed matrix entry. -/
@[simp] theorem representedTraceDensityMatrixUnit_apply (i j : ι)
    (f : representedTraceDensitySpace (G := G) (ι := Fin 1))
    (X : matrixActionRange (G := G) (ι := ι)) :
    (representedTraceDensityMatrixUnit (G := G) i j f :
      matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) X =
      (f : matrixActionRange (G := G) (ι := Fin 1) →L[ℂ] ℂ)
        (representedScalarEntry (G := G) j i X) := rfl

/-- All closed densities satisfy the Kronecker identity directly as functionals. -/
theorem representedTraceDensityEntry_matrixUnit_apply (i j k l : ι)
    (f : representedTraceDensitySpace (G := G) (ι := Fin 1)) :
    representedTraceDensityEntry (G := G) i j (representedTraceDensityMatrixUnit (G := G) k l f) =
      if i = k ∧ j = l then f else 0 := by
  apply closedDual_ext (E := matrixActionRange (G := G) (ι := Fin 1))
    (traceDensityClosedSubmodule (representedTraceCLM (G := G) (ι := Fin 1)))
  intro X
  by_cases h : i = k ∧ j = l
  · rcases h with ⟨rfl, rfl⟩
    simp [representedTraceDensityEntry_apply,
      representedTraceDensityMatrixUnit_apply, representedScalarEntry_matrixUnit]
  · have h' : ¬ (l = j ∧ k = i) := fun h' => h ⟨h'.2.symm, h'.1.symm⟩
    simp [h, h', representedTraceDensityEntry_apply,
      representedTraceDensityMatrixUnit_apply, representedScalarEntry_matrixUnit,
      map_zero]

end Parcet.GroupTrace
