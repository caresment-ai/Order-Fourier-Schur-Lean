import Parcet.GroupTrace.TracialL4SandwichNorm
import Parcet.GroupTrace.RepresentedBlockDiagonal

/-!
# The actual scalar matrix embedding as a C-star homomorphism

Scalar coefficients multiply the identity of the concrete group algebra.
The resulting unital star algebra map into the represented range is
contractive in the actual operator norms and commutes with exponentials.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

universe uG uι uκ uμ

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ} {μ : Type uμ}

theorem scalarMatrixLift_zero :
    scalarMatrixLift (G := G) (0 : Matrix ι κ ℂ) = 0 := by
  ext i j
  simp only [scalarMatrixLift, Matrix.zero_apply, zero_smul]

theorem scalarMatrixLift_mul [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    scalarMatrixLift (G := G) (A * B) = scalarMatrixLift (G := G) A * scalarMatrixLift (G := G) B := by
  apply Matrix.ext
  intro i j
  simp only [scalarMatrixLift, Matrix.mul_apply, Finset.sum_smul,
    smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (A i k) (B k j)]

theorem scalarMatrixLift_fromBlocks
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    scalarMatrixLift (G := G) (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (scalarMatrixLift A) (scalarMatrixLift B)
        (scalarMatrixLift C) (scalarMatrixLift D) := by
  ext i j
  cases i <;> cases j <;> rfl

section Square

variable [Fintype ι] [DecidableEq ι]

local instance representedScalarStarHomCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance representedScalarStarHomCoefficientStarOrder : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- The actual scalar matrix as an element of the represented C-star range. -/
def representedScalarMatrix (A : Matrix ι ι ℂ) : matrixActionRange (G := G) (ι := ι) :=
  (matrixActionCStarEquiv (G := G) (ι := ι)) (CStarMatrix.ofMatrix (scalarMatrixLift A))

@[simp] theorem representedScalarMatrix_matrix (A : Matrix ι ι ℂ) :
    representedMatrix (representedScalarMatrix (G := G) A) = scalarMatrixLift A :=
  representedMatrix_matrixActionCStarEquiv_ofMatrix _

@[simp] theorem representedScalarMatrix_zero :
    representedScalarMatrix (G := G) (0 : Matrix ι ι ℂ) = 0 := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedMatrix_zero, scalarMatrixLift_zero]

@[simp] theorem representedScalarMatrix_one :
    representedScalarMatrix (G := G) (1 : Matrix ι ι ℂ) = 1 := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedMatrix_one, scalarMatrixLift_one]

@[simp] theorem representedScalarMatrix_add (A B : Matrix ι ι ℂ) :
    representedScalarMatrix (G := G) (A + B) =
      representedScalarMatrix A + representedScalarMatrix B := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedMatrix_add, scalarMatrixLift_add]

@[simp] theorem representedScalarMatrix_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    representedScalarMatrix (G := G) (c • A) = c • representedScalarMatrix A := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedMatrix_smul, scalarMatrixLift_smul]

@[simp] theorem representedScalarMatrix_mul (A B : Matrix ι ι ℂ) :
    representedScalarMatrix (G := G) (A * B) =
      representedScalarMatrix A * representedScalarMatrix B := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedMatrix_mul, scalarMatrixLift_mul]

@[simp] theorem representedScalarMatrix_star (A : Matrix ι ι ℂ) :
    representedScalarMatrix (G := G) (star A) = star (representedScalarMatrix A) := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedMatrix_star,
    Matrix.star_eq_conjTranspose, scalarMatrixLift_conjTranspose]

theorem representedScalarMatrix_algebraMap (c : ℂ) :
    representedScalarMatrix (G := G) (algebraMap ℂ (Matrix ι ι ℂ) c) =
      algebraMap ℂ (matrixActionRange (G := G) (ι := ι)) c := by
  simp only [Algebra.algebraMap_eq_smul_one, representedScalarMatrix_smul,
    representedScalarMatrix_one]

/-- Scalar multiplication by identities is a genuine unital C-star homomorphism. -/
def representedScalarMatrixStarAlgHom :
    Matrix ι ι ℂ →⋆ₐ[ℂ] matrixActionRange (G := G) (ι := ι) where
  toFun := representedScalarMatrix
  map_one' := representedScalarMatrix_one
  map_mul' := representedScalarMatrix_mul
  map_zero' := representedScalarMatrix_zero
  map_add' := representedScalarMatrix_add
  commutes' := representedScalarMatrix_algebraMap
  map_star' := representedScalarMatrix_star

@[simp] theorem representedScalarMatrixStarAlgHom_apply (A : Matrix ι ι ℂ) :
    representedScalarMatrixStarAlgHom (G := G) A = representedScalarMatrix A := rfl

theorem representedScalarMatrix_norm_le (A : Matrix ι ι ℂ) :
    ‖representedScalarMatrix (G := G) A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (representedScalarMatrixStarAlgHom (G := G) (ι := ι)) A

theorem representedScalarMatrixStarAlgHom_continuous :
    Continuous (representedScalarMatrixStarAlgHom (G := G) (ι := ι)) := by
  apply AddMonoidHomClass.continuous_of_bound
    (representedScalarMatrixStarAlgHom (G := G) (ι := ι)) 1
  intro a
  simpa only [one_mul] using NonUnitalStarAlgHom.nnnorm_apply_le
    (representedScalarMatrixStarAlgHom (G := G) (ι := ι)) a

theorem representedScalarMatrix_exp (A : Matrix ι ι ℂ) :
    representedScalarMatrix (G := G) (NormedSpace.exp ℂ A) =
      NormedSpace.exp ℂ (representedScalarMatrix (G := G) A) :=
  NormedSpace.map_exp ℂ (representedScalarMatrixStarAlgHom (G := G) (ι := ι))
    (representedScalarMatrixStarAlgHom_continuous (G := G) (ι := ι)) A

theorem representedScalarMatrix_selfAdjoint (A : Matrix ι ι ℂ) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (representedScalarMatrix (G := G) A) :=
  hA.map (representedScalarMatrixStarAlgHom (G := G) (ι := ι))

/-- Square scalar sandwiches are multiplication by the actual embedded scalar operators. -/
theorem representedScalarSandwich_eq_mul (A B : Matrix ι ι ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich A B T =
      representedScalarMatrix A * T * representedScalarMatrix B := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_mul,
    representedScalarMatrix_matrix]

theorem representedScalarMatrix_fromBlocks_diagonal
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    representedScalarMatrix (G := G) (Matrix.fromBlocks A 0 0 B) =
      representedBlockDiagonal (representedScalarMatrix A) (representedScalarMatrix B) := by
  apply representedMatrix_injective
  simp only [representedScalarMatrix_matrix, representedBlockDiagonal_matrix,
    scalarMatrixLift_fromBlocks, scalarMatrixLift_zero]

end Square

end Parcet.GroupTrace
