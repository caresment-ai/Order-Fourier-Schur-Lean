import Parcet.GroupTrace.RepresentedScalarSandwich
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Actual block diagonals of represented group operators

The two-block diagonal is constructed in the concrete C-star range by
transporting the literal matrix of group operators. It is a faithful
unital star algebra map. Consequently its operator norm is the maximum
of the two operator norms. No finite-dimensional approximation of the
group algebra is used.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι uκ

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance representedBlockDiagonalCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance representedBlockDiagonalCoefficientStarOrder :
    StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- The actual two-block diagonal, represented on the sum of the two matrix levels. -/
def representedBlockDiagonal
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    matrixActionRange (G := G) (ι := ι ⊕ κ) :=
  (matrixActionCStarEquiv (G := G) (ι := ι ⊕ κ)) (CStarMatrix.ofMatrix
    (Matrix.fromBlocks (representedMatrix X) 0 0 (representedMatrix Y)))

@[simp] theorem representedBlockDiagonal_matrix
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    representedMatrix (representedBlockDiagonal X Y) =
      Matrix.fromBlocks (representedMatrix X) 0 0 (representedMatrix Y) :=
  representedMatrix_matrixActionCStarEquiv_ofMatrix _

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem representedMatrix_one :
    representedMatrix (1 : matrixActionRange (G := G) (ι := ι)) = 1 := by
  change (CStarMatrix.ofMatrixStarAlgEquiv (n := ι) (A := groupVonNeumann G)).symm
    ((matrixActionCStarEquiv (G := G) (ι := ι)).symm 1) = 1
  have h : (matrixActionCStarEquiv (G := G) (ι := ι)).symm
      (1 : matrixActionRange (G := G) (ι := ι)) = 1 :=
    (matrixActionCStarEquiv (G := G) (ι := ι)).symm.map_one
  rw [h]
  rfl

@[simp] theorem representedBlockDiagonal_zero :
    representedBlockDiagonal (G := G)
      (0 : matrixActionRange (G := G) (ι := ι))
      (0 : matrixActionRange (G := G) (ι := κ)) = 0 := by
  apply representedMatrix_injective
  simp only [representedBlockDiagonal_matrix, representedMatrix_zero, Matrix.fromBlocks_zero]

@[simp] theorem representedBlockDiagonal_one :
    representedBlockDiagonal (G := G)
      (1 : matrixActionRange (G := G) (ι := ι))
      (1 : matrixActionRange (G := G) (ι := κ)) = 1 := by
  apply representedMatrix_injective
  simp only [representedBlockDiagonal_matrix, representedMatrix_one, Matrix.fromBlocks_one]

@[simp] theorem representedBlockDiagonal_add
    (X X' : matrixActionRange (G := G) (ι := ι))
    (Y Y' : matrixActionRange (G := G) (ι := κ)) :
    representedBlockDiagonal (X + X') (Y + Y') =
      representedBlockDiagonal X Y + representedBlockDiagonal X' Y' := by
  apply representedMatrix_injective
  simp only [representedBlockDiagonal_matrix, representedMatrix_add,
    Matrix.fromBlocks_add, add_zero]

@[simp] theorem representedBlockDiagonal_smul (c : ℂ)
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    representedBlockDiagonal (c • X) (c • Y) = c • representedBlockDiagonal X Y := by
  apply representedMatrix_injective
  simp only [representedBlockDiagonal_matrix, representedMatrix_smul]
  ext i j
  cases i <;> cases j <;> simp only [Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.zero_apply, smul_zero]

@[simp] theorem representedBlockDiagonal_mul
    (X X' : matrixActionRange (G := G) (ι := ι))
    (Y Y' : matrixActionRange (G := G) (ι := κ)) :
    representedBlockDiagonal X Y * representedBlockDiagonal X' Y' =
      representedBlockDiagonal (X * X') (Y * Y') := by
  apply representedMatrix_injective
  simp only [representedBlockDiagonal_matrix, representedMatrix_mul,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

@[simp] theorem representedBlockDiagonal_star
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    star (representedBlockDiagonal X Y) = representedBlockDiagonal (star X) (star Y) := by
  apply representedMatrix_injective
  simp only [representedBlockDiagonal_matrix, representedMatrix_star,
    Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

theorem representedBlockDiagonal_algebraMap (c : ℂ) :
    representedBlockDiagonal (algebraMap ℂ (matrixActionRange (G := G) (ι := ι)) c)
      (algebraMap ℂ (matrixActionRange (G := G) (ι := κ)) c) =
      algebraMap ℂ (matrixActionRange (G := G) (ι := ι ⊕ κ)) c := by
  simp only [Algebra.algebraMap_eq_smul_one, representedBlockDiagonal_smul,
    representedBlockDiagonal_one]

/-- The literal represented diagonal is a unital complex star algebra map. -/
def representedBlockDiagonalStarAlgHom :
    (matrixActionRange (G := G) (ι := ι) × matrixActionRange (G := G) (ι := κ)) →⋆ₐ[ℂ]
      matrixActionRange (G := G) (ι := ι ⊕ κ) where
  toFun XY := representedBlockDiagonal XY.1 XY.2
  map_one' := representedBlockDiagonal_one
  map_mul' X Y := (representedBlockDiagonal_mul X.1 Y.1 X.2 Y.2).symm
  map_zero' := representedBlockDiagonal_zero
  map_add' X Y := representedBlockDiagonal_add X.1 Y.1 X.2 Y.2
  commutes' c := representedBlockDiagonal_algebraMap (G := G) (ι := ι) (κ := κ) c
  map_star' X := (representedBlockDiagonal_star X.1 X.2).symm

@[simp] theorem representedBlockDiagonalStarAlgHom_apply
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ) (X, Y) =
      representedBlockDiagonal X Y := rfl

theorem representedBlockDiagonalStarAlgHom_injective :
    Function.Injective (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ)) := by
  intro X Y h
  change representedBlockDiagonal X.1 X.2 = representedBlockDiagonal Y.1 Y.2 at h
  have hm := congrArg representedMatrix h
  rw [representedBlockDiagonal_matrix, representedBlockDiagonal_matrix] at hm
  have hb := Matrix.fromBlocks_inj.mp hm
  exact Prod.ext (representedMatrix_injective hb.1) (representedMatrix_injective hb.2.2.2)

/-- The diagonal operator norm is exactly the maximum, including empty matrix levels. -/
theorem representedBlockDiagonal_norm
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    ‖representedBlockDiagonal X Y‖ = max ‖X‖ ‖Y‖ := by
  exact NonUnitalStarAlgHom.norm_map representedBlockDiagonalStarAlgHom
    representedBlockDiagonalStarAlgHom_injective (X, Y)

theorem representedBlockDiagonalStarAlgHom_continuous :
    Continuous (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ)) := by
  apply AddMonoidHomClass.continuous_of_bound
    (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ)) 1
  intro a
  simpa only [one_mul] using NonUnitalStarAlgHom.nnnorm_apply_le
    (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ)) a

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixTrace_fromBlocks_diagonal
    (X : Matrix ι ι (groupVonNeumann G)) (Y : Matrix κ κ (groupVonNeumann G)) :
    matrixTrace (Matrix.fromBlocks X 0 0 Y) = matrixTrace X + matrixTrace Y := by
  simp only [matrixTrace_eq_sum, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- Exact additivity of the unnormalized represented trace. -/
theorem representedBlockDiagonal_trace
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    representedTrace (representedBlockDiagonal X Y) = representedTrace X + representedTrace Y := by
  simp only [representedTrace, representedBlockDiagonal_matrix, matrixTrace_fromBlocks_diagonal]

end Parcet.GroupTrace
