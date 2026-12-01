import Parcet.GroupTrace.TracialFourThirdsMatrixCoordinates
import Parcet.GroupTrace.RepresentedMatrixPairingTranspose

/-!
# Literal transpose of completed tracial q matrices

The transpose is the continuous permutation of the actual completed
matrix coordinates. Its agreement with bounded represented transpose
and its involution law are proved. No partial-transpose isometry is
asserted or needed.
-/

noncomputable section
namespace Parcet.GroupTrace

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- Continuous literal transposition of the matrix of completed scalar entries. -/
def representedFourThirdsCoordinateTranspose :
    Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) →L[ℂ]
      Matrix ι ι (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1)) where
  toLinearMap := (Matrix.transposeLinearEquiv ι ι ℂ
    (representedTracialFourThirdsCompletion (G := G) (ι := Fin 1))).toLinearMap
  cont := continuous_id.matrix_transpose

/-- Transpose of actual q matrix levels, through their proved coordinate equivalence. -/
def representedTracialFourThirdsMatrixTranspose :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  (representedTracialFourThirdsReconstruction (G := G) (ι := ι)).comp
    ((representedFourThirdsCoordinateTranspose (G := G) (ι := ι)).comp
      (representedTracialFourThirdsCoordinates (G := G) (ι := ι)))

omit [DecidableEq G] in
theorem representedScalarEntry_transpose (i j : ι)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedScalarEntry i j (representedMatrixTranspose Y) =
      representedScalarEntry j i Y := by
  apply representedMatrix_injective
  apply Matrix.ext
  intro p q
  simp only [representedScalarEntry_matrix, representedMatrixTranspose_matrix,
    Matrix.transpose_apply]

theorem representedTracialFourThirdsCoordinates_transpose_inclusion
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsCoordinates (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) =
      (representedTracialFourThirdsCoordinates (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y)).transpose := by
  apply Matrix.ext
  intro i j
  simp only [representedTracialFourThirdsCoordinates_apply, Matrix.transpose_apply,
    representedTracialFourThirdsEntry_inclusion, representedScalarEntry_transpose]

/-- The completed transpose has literally transposed scalar coordinates. -/
theorem representedTracialFourThirdsMatrixTranspose_coordinates
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsCoordinates (G := G) (ι := ι)
        (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) =
      (representedTracialFourThirdsCoordinates (G := G) (ι := ι) y).transpose := by
  change representedTracialFourThirdsCoordinates (G := G) (ι := ι)
      (representedTracialFourThirdsReconstruction (G := G) (ι := ι)
        ((representedTracialFourThirdsCoordinates (G := G) (ι := ι) y).transpose)) = _
  exact representedTracialFourThirdsCoordinates_reconstruction _

/-- Agreement with the actual bounded represented matrix transpose. -/
theorem representedTracialFourThirdsMatrixTranspose_inclusion
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y) =
      representedTracialFourThirdsInclusion (representedMatrixTranspose Y) := by
  apply (representedTracialFourThirdsMatrixCoordinatesEquiv (G := G) (ι := ι)).injective
  change representedTracialFourThirdsCoordinates (G := G) (ι := ι) _ =
    representedTracialFourThirdsCoordinates (G := G) (ι := ι) _
  rw [representedTracialFourThirdsMatrixTranspose_coordinates,
    representedTracialFourThirdsCoordinates_transpose_inclusion]

@[simp] theorem representedTracialFourThirdsMatrixTranspose_transpose
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) = y := by
  apply (representedTracialFourThirdsMatrixCoordinatesEquiv (G := G) (ι := ι)).injective
  change representedTracialFourThirdsCoordinates (G := G) (ι := ι) _ =
    representedTracialFourThirdsCoordinates (G := G) (ι := ι) _
  rw [representedTracialFourThirdsMatrixTranspose_coordinates,
    representedTracialFourThirdsMatrixTranspose_coordinates, Matrix.transpose_transpose]

end Parcet.GroupTrace
