import Parcet.GroupTrace.ScalarMatrixCoordinates
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

/-!
# Actual matrix coordinates for the completed tracial L4 levels

Coordinate extraction and matrix-unit insertion are continuous scalar
sandwiches. Their literal bounded block identities extend by density and
finite summation to an equivalence between a completed matrix level and
matrices over the one-by-one completed level. The Fourier action becomes
the entrywise scalar-level action under this equivalence.

The target has its ordinary finite product topology. No assertion is made
that its product norm equals the tracial or S8 sandwich norm.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance tracialCoordinatesCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule

/-- One matrix entry of a completed tracial L4 element, obtained by scalar rows and columns. -/
def representedTracialL4Entry (i j : ι) :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := G) (ι := Fin 1) :=
  representedTracialL4ScalarSandwich (G := G) (scalarCoordinateRow i) (scalarCoordinateColumn j)

/-- Insert a one-by-one completed L4 element in a prescribed matrix position. -/
def representedTracialL4MatrixUnit (i j : ι) :
    representedTracialL4Completion (G := G) (ι := Fin 1) →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  representedTracialL4ScalarSandwich (G := G) (scalarCoordinateColumn i) (scalarCoordinateRow j)

theorem representedTracialL4Entry_inclusion (i j : ι)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Entry (G := G) i j (representedTracialL4Inclusion T) =
      representedTracialL4Inclusion (representedScalarEntry (G := G) i j T) :=
  representedTracialL4ScalarSandwich_inclusion (G := G)
    (scalarCoordinateRow i) (scalarCoordinateColumn j) T

theorem representedTracialL4MatrixUnit_inclusion (i j : ι)
    (T : matrixActionRange (G := G) (ι := Fin 1)) :
    representedTracialL4MatrixUnit (G := G) i j (representedTracialL4Inclusion T) =
      representedTracialL4Inclusion (representedScalarMatrixUnit (G := G) i j T) :=
  representedTracialL4ScalarSandwich_inclusion (G := G)
    (scalarCoordinateColumn i) (scalarCoordinateRow j) T

@[simp] theorem representedTracialL4Inclusion_zero :
    representedTracialL4Inclusion (0 : matrixActionRange (G := G) (ι := ι)) = 0 :=
  (representedTracialL4InclusionLinear (G := G) (ι := ι)).map_zero

/-- The Kronecker identity for actual completed matrix entries and matrix units. -/
theorem representedTracialL4Entry_matrixUnit (i j k l : ι) :
    (representedTracialL4Entry (G := G) i j).comp
        (representedTracialL4MatrixUnit (G := G) k l) =
      if i = k ∧ j = l then
        ContinuousLinearMap.id ℂ (representedTracialL4Completion (G := G) (ι := Fin 1))
      else 0 := by
  apply representedTracialL4_continuousLinearMap_ext
  intro T
  simp only [ContinuousLinearMap.comp_apply, representedTracialL4MatrixUnit_inclusion,
    representedTracialL4Entry_inclusion, representedScalarEntry_matrixUnit]
  split_ifs <;> simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
    representedTracialL4Inclusion_zero]

theorem representedTracialL4Entry_matrixUnit_apply (i j k l : ι)
    (x : representedTracialL4Completion (G := G) (ι := Fin 1)) :
    representedTracialL4Entry (G := G) i j (representedTracialL4MatrixUnit (G := G) k l x) =
      if i = k ∧ j = l then x else 0 := by
  have h := congrArg (fun f => f x) (representedTracialL4Entry_matrixUnit (G := G) i j k l)
  split_ifs with hidx <;> simpa only [hidx, if_true, if_false,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] using h

/-- All actual entries as a continuous map into the ordinary finite product. -/
def representedTracialL4Coordinates :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      Matrix ι ι (representedTracialL4Completion (G := G) (ι := Fin 1)) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi
    (fun j => representedTracialL4Entry (G := G) i j))

@[simp] theorem representedTracialL4Coordinates_apply
    (x : representedTracialL4Completion (G := G) (ι := ι)) (i j : ι) :
    representedTracialL4Coordinates (G := G) (ι := ι) x i j =
      representedTracialL4Entry (G := G) i j x := rfl

/-- A matrix of completed scalar entries reconstructs by a finite sum of matrix units. -/
def representedTracialL4Reconstruction :
    Matrix ι ι (representedTracialL4Completion (G := G) (ι := Fin 1)) →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  ∑ i, ∑ j, (representedTracialL4MatrixUnit (G := G) i j).comp
    ((ContinuousLinearMap.proj j :
        (ι → representedTracialL4Completion (G := G) (ι := Fin 1)) →L[ℂ]
          representedTracialL4Completion (G := G) (ι := Fin 1)).comp
      (ContinuousLinearMap.proj i :
        Matrix ι ι (representedTracialL4Completion (G := G) (ι := Fin 1)) →L[ℂ]
          (ι → representedTracialL4Completion (G := G) (ι := Fin 1))))

theorem representedTracialL4Reconstruction_apply
    (X : Matrix ι ι (representedTracialL4Completion (G := G) (ι := Fin 1))) :
    representedTracialL4Reconstruction (G := G) (ι := ι) X =
      ∑ i, ∑ j, representedTracialL4MatrixUnit (G := G) i j (X i j) := by
  simp only [representedTracialL4Reconstruction, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

/-- Every matrix of completed entries is recovered by extraction after insertion. -/
theorem representedTracialL4Coordinates_reconstruction
    (X : Matrix ι ι (representedTracialL4Completion (G := G) (ι := Fin 1))) :
    representedTracialL4Coordinates (G := G) (ι := ι)
      (representedTracialL4Reconstruction (G := G) (ι := ι) X) = X := by
  apply Matrix.ext
  intro i j
  rw [representedTracialL4Coordinates_apply, representedTracialL4Reconstruction_apply]
  simp only [map_sum, representedTracialL4Entry_matrixUnit_apply]
  simp [ite_and]

/-- The reverse identity first follows from the literal bounded block reconstruction. -/
theorem representedTracialL4Reconstruction_coordinates_inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Reconstruction (G := G) (ι := ι)
        (representedTracialL4Coordinates (G := G) (ι := ι) (representedTracialL4Inclusion T)) =
      representedTracialL4Inclusion T := by
  calc
    representedTracialL4Reconstruction (G := G) (ι := ι)
        (representedTracialL4Coordinates (G := G) (ι := ι) (representedTracialL4Inclusion T)) =
        ∑ i, ∑ j, representedTracialL4Inclusion
          (representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) i j T)) := by
      rw [representedTracialL4Reconstruction_apply]
      simp only [representedTracialL4Coordinates_apply, representedTracialL4Entry_inclusion,
        representedTracialL4MatrixUnit_inclusion]
    _ = representedTracialL4Inclusion (∑ i, ∑ j,
        representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) i j T)) := by
      change (∑ i, ∑ j, representedTracialL4InclusionLinear (G := G) (ι := ι)
        (representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) i j T))) =
          representedTracialL4InclusionLinear (G := G) (ι := ι)
            (∑ i, ∑ j, representedScalarMatrixUnit (G := G) i j
              (representedScalarEntry (G := G) i j T))
      simp only [map_sum]
    _ = representedTracialL4Inclusion T :=
      congrArg (representedTracialL4Inclusion (G := G) (ι := ι))
        (representedScalarMatrixUnit_sum_entry T)

/-- Density proves reconstruction of every completed matrix-level element. -/
theorem representedTracialL4Reconstruction_coordinates :
    (representedTracialL4Reconstruction (G := G) (ι := ι)).comp
        (representedTracialL4Coordinates (G := G) (ι := ι)) =
      ContinuousLinearMap.id ℂ (representedTracialL4Completion (G := G) (ι := ι)) := by
  apply representedTracialL4_continuousLinearMap_ext
  intro T
  exact representedTracialL4Reconstruction_coordinates_inclusion T

/-- Actual coordinate coherence with matrices over the scalar completed L4 space.
This is a continuous linear equivalence, with no product-norm isometry assertion. -/
def representedTracialL4MatrixCoordinatesEquiv :
    representedTracialL4Completion (G := G) (ι := ι) ≃L[ℂ]
      Matrix ι ι (representedTracialL4Completion (G := G) (ι := Fin 1)) where
  toFun := representedTracialL4Coordinates (G := G) (ι := ι)
  invFun := representedTracialL4Reconstruction (G := G) (ι := ι)
  left_inv x := congrArg (fun f => f x)
    (representedTracialL4Reconstruction_coordinates (G := G) (ι := ι))
  right_inv := representedTracialL4Coordinates_reconstruction
  map_add' := (representedTracialL4Coordinates (G := G) (ι := ι)).map_add
  map_smul' := (representedTracialL4Coordinates (G := G) (ι := ι)).map_smul
  continuous_toFun := (representedTracialL4Coordinates (G := G) (ι := ι)).continuous
  continuous_invFun := (representedTracialL4Reconstruction (G := G) (ι := ι)).continuous

section Fourier

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Under the genuine coordinate equivalence, the completed Fourier map is entrywise. -/
theorem representedTracialL4MatrixCoordinatesEquiv_symbol_entry
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) (i j : ι) :
    representedTracialL4MatrixCoordinatesEquiv (G := FreeGroup α) (ι := ι)
        (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x) i j =
      representedTracialL4SymbolLocal (α := α) (ι := Fin 1) N a ha
        (representedTracialL4MatrixCoordinatesEquiv (G := FreeGroup α) (ι := ι) x i j) :=
  (representedTracialL4SymbolLocal_scalarSandwich N a ha
    (scalarCoordinateRow i) (scalarCoordinateColumn j) x).symm

theorem representedTracialL4MatrixCoordinatesEquiv_symbol_entrywise
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    representedTracialL4MatrixCoordinatesEquiv (G := FreeGroup α) (ι := ι)
        (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x) =
      fun i j => representedTracialL4SymbolLocal (α := α) (ι := Fin 1) N a ha
        (representedTracialL4MatrixCoordinatesEquiv (G := FreeGroup α) (ι := ι) x i j) := by
  apply Matrix.ext
  intro i j
  exact representedTracialL4MatrixCoordinatesEquiv_symbol_entry N a ha x i j

end Fourier

end Parcet.GroupTrace
