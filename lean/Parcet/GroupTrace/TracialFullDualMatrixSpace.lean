import Parcet.GroupTrace.TracialFullDualMatrixNorm
import Parcet.GroupTrace.TracialFourThirdsSandwichSpace

/-!
# Complete matrix spaces for the literal full-dual norms

The norm on a matrix of scalar L4 functionals is its actual cb supremum,
as defined independently in `TracialFullDualMatrixNorm`. The proven norm
axioms give a normed carrier, and the full-dual representation proves it
complete. The q realization uses explicitly transposed density coordinates.
-/

noncomputable section
namespace Parcet.GroupTrace

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}

/-- Matrices of full scalar L4 functionals, with a separate normed carrier. -/
abbrev representedFullDualMatrixSpace (G : Type*) [Group G] [DecidableEq G] (n : ℕ) :=
  WithLp 0 (Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
    (representedTracialL4Completion (G := G) (ι := Fin 1))))

instance representedFullDualMatrixSpaceNorm : Norm (representedFullDualMatrixSpace G n) where
  norm Y := representedFullDualMatrixNorm (G := G)
    ((WithLp.equiv 0 (Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1))))) Y)

private def representedFullDualMatrixSpaceCore :
    NormedSpace.Core ℂ (representedFullDualMatrixSpace G n) where
  norm_nonneg _Y := representedFullDualMatrixNorm_nonneg _
  norm_smul c _Y := representedFullDualMatrixNorm_smul c _
  norm_triangle _Y _Z := representedFullDualMatrixNorm_add_le _ _
  norm_eq_zero_iff _Y := representedFullDualMatrixNorm_eq_zero_iff _

instance representedFullDualMatrixSpaceNormedAddCommGroup :
    NormedAddCommGroup (representedFullDualMatrixSpace G n) :=
  NormedAddCommGroup.ofCore (representedFullDualMatrixSpaceCore (G := G) (n := n))

instance representedFullDualMatrixSpaceNormedSpace :
    NormedSpace ℂ (representedFullDualMatrixSpace G n) :=
  NormedSpace.ofCore (representedFullDualMatrixSpaceCore (G := G) (n := n))

/-- Forget only the normed carrier, retaining the literal functional matrix. -/
def representedFullDualMatrixSpaceLinearEquiv :
    representedFullDualMatrixSpace G n ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
        (representedTracialL4Completion (G := G) (ι := Fin 1))) :=
  WithLp.linearEquiv 0 ℂ _

@[simp] theorem representedFullDualMatrixSpace_norm (Y : representedFullDualMatrixSpace G n) :
    ‖Y‖ = representedFullDualMatrixNorm (G := G)
      (representedFullDualMatrixSpaceLinearEquiv (G := G) (n := n) Y) := rfl

/-- A finite product coordinate equivalence, with transposition explicit. -/
def representedTracialFourThirdsFullDualTransposedCoordinates :
    representedTracialFourThirdsCompletion (G := G) (ι := Fin n) ≃L[ℂ]
      Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
        (representedTracialL4Completion (G := G) (ι := Fin 1))) :=
  (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n)).trans
    { toLinearEquiv := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ _
      continuous_toFun := continuous_id.matrix_transpose
      continuous_invFun := continuous_id.matrix_transpose }

@[simp] theorem representedTracialFourThirdsFullDualTransposedCoordinates_apply
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedTracialFourThirdsFullDualTransposedCoordinates (G := G) (n := n) y =
      (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n) y).transpose := rfl

/-- The genuine q sandwich level is isometric onto the entire ordinary matrix dual,
with density coordinates transposed rather than a hidden opposite-norm assumption. -/
def representedTracialFourThirdsFullDualMatrixEquiv :
    representedTracialFourThirdsSandwichSpace G (Fin n) ≃ₗᵢ[ℂ]
      representedFullDualMatrixSpace G n where
  toLinearEquiv :=
    ((representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := Fin n)).trans
      (representedTracialFourThirdsFullDualTransposedCoordinates (G := G) (n := n)).toLinearEquiv).trans
        (representedFullDualMatrixSpaceLinearEquiv (G := G) (n := n)).symm
  norm_map' y := representedFullDualMatrixNorm_transposed_coordinates
    (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := Fin n) y)

@[simp] theorem representedTracialFourThirdsFullDualMatrixEquiv_coordinates
    (y : representedTracialFourThirdsSandwichSpace G (Fin n)) :
    representedFullDualMatrixSpaceLinearEquiv (G := G) (n := n)
        (representedTracialFourThirdsFullDualMatrixEquiv (G := G) (n := n) y) =
      (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n)
        (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := Fin n) y)).transpose := rfl

/-- Completeness follows from the proved surjective isometry. -/
instance representedFullDualMatrixSpaceCompleteSpace : CompleteSpace (representedFullDualMatrixSpace G n) :=
  (representedTracialFourThirdsFullDualMatrixEquiv (G := G) (n := n)).toIsometryEquiv.completeSpace_iff.mp
    inferInstance

end Parcet.GroupTrace
