import Parcet.GroupTrace.TracialL4SandwichNorm

/-!
# Literal matrix coordinates of the represented block algebra

One-row and one-column scalar matrix units extract a bounded group-operator
entry as a represented one-by-one block. Reverse scalar sandwiches insert
that entry. The inverse identities are proved on the actual block matrices,
including empty matrix levels.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators

universe uG uι

variable {G : Type uG} [Group G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

/-- A scalar row selecting one coordinate. -/
def scalarCoordinateRow (i : ι) : Matrix (Fin 1) ι ℂ :=
  fun _ k => if k = i then 1 else 0

/-- A scalar column inserting one coordinate. -/
def scalarCoordinateColumn (i : ι) : Matrix ι (Fin 1) ℂ :=
  fun k _ => if k = i then 1 else 0

/-- The literal represented one-by-one block containing one matrix entry. -/
def representedScalarEntry (i j : ι)
    (T : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := Fin 1) :=
  representedScalarSandwich (scalarCoordinateRow i) (scalarCoordinateColumn j) T

/-- Insert a represented one-by-one block into one prescribed matrix position. -/
def representedScalarMatrixUnit (i j : ι)
    (T : matrixActionRange (G := G) (ι := Fin 1)) :
    matrixActionRange (G := G) (ι := ι) :=
  representedScalarSandwich (scalarCoordinateColumn i) (scalarCoordinateRow j) T

theorem representedScalarEntry_matrix (i j : ι)
    (T : matrixActionRange (G := G) (ι := ι)) (p q : Fin 1) :
    representedMatrix (representedScalarEntry (G := G) i j T) p q = representedMatrix T i j := by
  rw [representedScalarEntry, representedScalarSandwich_matrix]
  simp [scalarMatrixLift, scalarCoordinateRow, scalarCoordinateColumn, Matrix.mul_apply]

theorem representedScalarMatrixUnit_matrix (i j k l : ι)
    (T : matrixActionRange (G := G) (ι := Fin 1)) :
    representedMatrix (representedScalarMatrixUnit (G := G) i j T) k l =
      if k = i ∧ l = j then representedMatrix T 0 0 else 0 := by
  rw [representedScalarMatrixUnit, representedScalarSandwich_matrix]
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [scalarMatrixLift, scalarCoordinateRow, scalarCoordinateColumn,
      Matrix.mul_apply, Fin.sum_univ_one, hk, hl]

/-- Extracting an inserted entry is exactly the Kronecker coordinate identity. -/
theorem representedScalarEntry_matrixUnit (i j k l : ι)
    (T : matrixActionRange (G := G) (ι := Fin 1)) :
    representedScalarEntry (G := G) i j (representedScalarMatrixUnit (G := G) k l T) =
      if i = k ∧ j = l then T else 0 := by
  apply representedMatrix_injective
  apply Matrix.ext
  intro p q
  have hp : p = 0 := Subsingleton.elim _ _
  have hq : q = 0 := Subsingleton.elim _ _
  subst p
  subst q
  rw [representedScalarEntry_matrix, representedScalarMatrixUnit_matrix]
  split_ifs <;> simp only [representedMatrix_zero, Matrix.zero_apply]

private def representedMatrixCoordinateLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] Matrix ι ι (groupVonNeumann G) where
  toFun := representedMatrix
  map_add' := representedMatrix_add
  map_smul' := representedMatrix_smul

private theorem representedMatrixCoordinateLinear_apply
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedMatrixCoordinateLinear (G := G) (ι := ι) T = representedMatrix T := rfl

/-- A represented block operator is the finite sum of its actual inserted entries. -/
theorem representedScalarMatrixUnit_sum_entry
    (T : matrixActionRange (G := G) (ι := ι)) :
    (∑ i, ∑ j, representedScalarMatrixUnit (G := G) i j
      (representedScalarEntry (G := G) i j T)) = T := by
  apply representedMatrix_injective
  change representedMatrixCoordinateLinear (G := G) (ι := ι)
      (∑ i, ∑ j, representedScalarMatrixUnit (G := G) i j
        (representedScalarEntry (G := G) i j T)) = representedMatrix T
  simp only [map_sum]
  simp only [representedMatrixCoordinateLinear_apply]
  apply Matrix.ext
  intro k l
  simp only [Matrix.sum_apply, representedScalarMatrixUnit_matrix, representedScalarEntry_matrix]
  simp [ite_and]

end Parcet.GroupTrace
