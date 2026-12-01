import Parcet.GroupTrace.ScalarMatrixCoordinates
import Parcet.GroupTrace.TracialFourThirdsSandwichTests
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

/-!
# Actual matrix coordinates for the completed tracial L4/3 levels

Coordinate extraction and matrix-unit insertion are continuous scalar
sandwiches. Their literal bounded block identities extend by density and
finite summation to an equivalence between a completed matrix level and
matrices over the one-by-one completed level. The coordinates are literal matrix entries, extended by continuity.

The target has its ordinary finite product topology. No assertion is made
that its product norm equals the tracial or S8 sandwich norm.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance fourThirdCoordinatesCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore G ι)).toModule

/-- One matrix entry of a completed tracial L4/3 element, obtained by scalar rows and columns. -/
def representedTracialFourThirdsEntry (i j : ι) :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := Fin 1) :=
  representedTracialFourThirdsScalarSandwich (G := G) (scalarCoordinateRow i) (scalarCoordinateColumn j)

/-- Insert a one-by-one completed L4/3 element in a prescribed matrix position. -/
def representedTracialFourThirdsMatrixUnit (i j : ι) :
    representedTracialFourThirdsCompletion (G := G) (ι := Fin 1) →L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  representedTracialFourThirdsScalarSandwich (G := G) (scalarCoordinateColumn i) (scalarCoordinateRow j)

theorem representedTracialFourThirdsEntry_inclusion (i j : ι)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsEntry (G := G) i j (representedTracialFourThirdsInclusion T) =
      representedTracialFourThirdsInclusion (representedScalarEntry (G := G) i j T) :=
  representedTracialFourThirdsScalarSandwich_inclusion (G := G)
    (scalarCoordinateRow i) (scalarCoordinateColumn j) T

theorem representedTracialFourThirdsMatrixUnit_inclusion (i j : ι)
    (T : matrixActionRange (G := G) (ι := Fin 1)) :
    representedTracialFourThirdsMatrixUnit (G := G) i j (representedTracialFourThirdsInclusion T) =
      representedTracialFourThirdsInclusion (representedScalarMatrixUnit (G := G) i j T) :=
  representedTracialFourThirdsScalarSandwich_inclusion (G := G)
    (scalarCoordinateColumn i) (scalarCoordinateRow j) T

/-- The Kronecker identity for actual completed matrix entries and matrix units. -/
theorem representedTracialFourThirdsEntry_matrixUnit (i j k l : ι) :
    (representedTracialFourThirdsEntry (G := G) i j).comp
        (representedTracialFourThirdsMatrixUnit (G := G) k l) =
      if i = k ∧ j = l then
        ContinuousLinearMap.id ℂ (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1))
      else 0 := by
  apply representedTracialFourThirds_continuousLinearMap_ext
  intro T
  simp only [ContinuousLinearMap.comp_apply, representedTracialFourThirdsMatrixUnit_inclusion,
    representedTracialFourThirdsEntry_inclusion, representedScalarEntry_matrixUnit]
  split_ifs <;> simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
    representedTracialFourThirdsInclusion_zero]

theorem representedTracialFourThirdsEntry_matrixUnit_apply (i j k l : ι)
    (x : representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) :
    representedTracialFourThirdsEntry (G := G) i j (representedTracialFourThirdsMatrixUnit (G := G) k l x) =
      if i = k ∧ j = l then x else 0 := by
  have h := congrArg (fun f => f x) (representedTracialFourThirdsEntry_matrixUnit (G := G) i j k l)
  split_ifs with hidx <;> simpa only [hidx, if_true, if_false,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] using h

/-- All actual entries as a continuous map into the ordinary finite product. -/
def representedTracialFourThirdsCoordinates :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi
    (fun j => representedTracialFourThirdsEntry (G := G) i j))

@[simp] theorem representedTracialFourThirdsCoordinates_apply
    (x : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (i j : ι) :
    representedTracialFourThirdsCoordinates (G := G) (ι := ι) x i j =
      representedTracialFourThirdsEntry (G := G) i j x := rfl

/-- A matrix of completed scalar entries reconstructs by a finite sum of matrix units. -/
def representedTracialFourThirdsReconstruction :
    Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) →L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  ∑ i, ∑ j, (representedTracialFourThirdsMatrixUnit (G := G) i j).comp
    ((ContinuousLinearMap.proj j :
        (ι → representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) →L[ℂ]
          representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)).comp
      (ContinuousLinearMap.proj i :
        Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) →L[ℂ]
          (ι → representedTracialFourThirdsCompletion (G := G) (ι := Fin 1))))

theorem representedTracialFourThirdsReconstruction_apply
    (X : Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1))) :
    representedTracialFourThirdsReconstruction (G := G) (ι := ι) X =
      ∑ i, ∑ j, representedTracialFourThirdsMatrixUnit (G := G) i j (X i j) := by
  simp only [representedTracialFourThirdsReconstruction, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

/-- Every matrix of completed entries is recovered by extraction after insertion. -/
theorem representedTracialFourThirdsCoordinates_reconstruction
    (X : Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1))) :
    representedTracialFourThirdsCoordinates (G := G) (ι := ι)
      (representedTracialFourThirdsReconstruction (G := G) (ι := ι) X) = X := by
  apply Matrix.ext
  intro i j
  rw [representedTracialFourThirdsCoordinates_apply, representedTracialFourThirdsReconstruction_apply]
  simp only [map_sum, representedTracialFourThirdsEntry_matrixUnit_apply]
  simp [ite_and]

/-- The reverse identity first follows from the literal bounded block reconstruction. -/
theorem representedTracialFourThirdsReconstruction_coordinates_inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsReconstruction (G := G) (ι := ι)
        (representedTracialFourThirdsCoordinates (G := G) (ι := ι) (representedTracialFourThirdsInclusion T)) =
      representedTracialFourThirdsInclusion T := by
  calc
    representedTracialFourThirdsReconstruction (G := G) (ι := ι)
        (representedTracialFourThirdsCoordinates (G := G) (ι := ι) (representedTracialFourThirdsInclusion T)) =
        ∑ i, ∑ j, representedTracialFourThirdsInclusion
          (representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) i j T)) := by
      rw [representedTracialFourThirdsReconstruction_apply]
      simp only [representedTracialFourThirdsCoordinates_apply, representedTracialFourThirdsEntry_inclusion,
        representedTracialFourThirdsMatrixUnit_inclusion]
    _ = representedTracialFourThirdsInclusion (∑ i, ∑ j,
        representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) i j T)) := by
      change (∑ i, ∑ j, representedTracialFourThirdsInclusionLinear (G := G) (ι := ι)
        (representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) i j T))) =
          representedTracialFourThirdsInclusionLinear (G := G) (ι := ι)
            (∑ i, ∑ j, representedScalarMatrixUnit (G := G) i j
              (representedScalarEntry (G := G) i j T))
      simp only [map_sum]
    _ = representedTracialFourThirdsInclusion T :=
      congrArg (representedTracialFourThirdsInclusion (G := G) (ι := ι))
        (representedScalarMatrixUnit_sum_entry T)

/-- Density proves reconstruction of every completed matrix-level element. -/
theorem representedTracialFourThirdsReconstruction_coordinates :
    (representedTracialFourThirdsReconstruction (G := G) (ι := ι)).comp
        (representedTracialFourThirdsCoordinates (G := G) (ι := ι)) =
      ContinuousLinearMap.id ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) := by
  apply representedTracialFourThirds_continuousLinearMap_ext
  intro T
  exact representedTracialFourThirdsReconstruction_coordinates_inclusion T

/-- Actual coordinate coherence with matrices over the scalar completed L4/3 space.
This is a continuous linear equivalence, with no product-norm isometry assertion. -/
def representedTracialFourThirdsMatrixCoordinatesEquiv :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) ≃L[ℂ]
      Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) where
  toFun := representedTracialFourThirdsCoordinates (G := G) (ι := ι)
  invFun := representedTracialFourThirdsReconstruction (G := G) (ι := ι)
  left_inv x := congrArg (fun f => f x)
    (representedTracialFourThirdsReconstruction_coordinates (G := G) (ι := ι))
  right_inv := representedTracialFourThirdsCoordinates_reconstruction
  map_add' := (representedTracialFourThirdsCoordinates (G := G) (ι := ι)).map_add
  map_smul' := (representedTracialFourThirdsCoordinates (G := G) (ι := ι)).map_smul
  continuous_toFun := (representedTracialFourThirdsCoordinates (G := G) (ι := ι)).continuous
  continuous_invFun := (representedTracialFourThirdsReconstruction (G := G) (ι := ι)).continuous

end Parcet.GroupTrace
