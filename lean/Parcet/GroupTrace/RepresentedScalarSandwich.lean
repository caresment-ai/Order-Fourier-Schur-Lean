import Parcet.GroupTrace.FiniteSymbolMultiplier

/-!
# Actual scalar matrix sandwiches of represented group operators

Scalar matrices are embedded entrywise as multiples of the identity in the
concrete group algebra. Their rectangular products are transported through
the proved C-star block representation. Fourier coefficient linearity then
proves naturality of the supported Fourier action across matrix sizes.

No operator-space norm or scalar-sandwich compatibility is assumed here.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι uκ uμ

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ} {μ : Type uμ}

/-- The actual scalar block embedding into matrices of group operators. -/
def scalarMatrixLift (A : Matrix ι κ ℂ) : Matrix ι κ (groupVonNeumann G) :=
  fun i j => A i j • (1 : groupVonNeumann G)

@[simp] theorem scalarMatrixLift_apply (A : Matrix ι κ ℂ) (i : ι) (j : κ) :
    scalarMatrixLift (G := G) A i j = A i j • (1 : groupVonNeumann G) := rfl

@[simp] theorem scalarMatrixLift_conjTranspose (A : Matrix ι κ ℂ) :
    scalarMatrixLift (G := G) A.conjTranspose =
      (scalarMatrixLift (G := G) A).conjTranspose := by
  ext i j
  simp only [scalarMatrixLift, Matrix.conjTranspose_apply, star_smul, star_one]

/-- Multiplication by a left scalar block has the expected Fourier coefficients. -/
theorem matrixFourierCoefficient_scalarMatrixLift_mul [Fintype κ]
    (A : Matrix ι κ ℂ) (X : Matrix κ μ (groupVonNeumann G)) (g : G) :
    matrixFourierCoefficient (scalarMatrixLift A * X) g =
      A * matrixFourierCoefficient X g := by
  ext i j
  simp only [matrixFourierCoefficient, Matrix.mul_apply, scalarMatrixLift,
    fourierCoefficient_sum, smul_mul_assoc, one_mul, fourierCoefficient_smul]

/-- Multiplication by a right scalar block has the expected Fourier coefficients. -/
theorem matrixFourierCoefficient_mul_scalarMatrixLift [Fintype κ]
    (X : Matrix ι κ (groupVonNeumann G)) (B : Matrix κ μ ℂ) (g : G) :
    matrixFourierCoefficient (X * scalarMatrixLift B) g =
      matrixFourierCoefficient X g * B := by
  ext i j
  simp only [matrixFourierCoefficient, Matrix.mul_apply, scalarMatrixLift,
    fourierCoefficient_sum, mul_smul_comm, mul_one, fourierCoefficient_smul]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- The coefficient map separates rectangular matrices of actual group operators. -/
theorem matrixFourierCoefficient_ext
    {X Y : Matrix ι κ (groupVonNeumann G)}
    (h : ∀ g, matrixFourierCoefficient X g = matrixFourierCoefficient Y g) : X = Y := by
  apply Matrix.ext
  intro i j
  apply fourierCoefficient_ext
  intro g
  exact congrFun (congrFun (h g) i) j

section Represented

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance representedScalarSandwichSpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance representedScalarSandwichStarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- Rectangular scalar sandwiching, represented on the output Hilbert sum. -/
def representedScalarSandwich (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := κ) :=
  (matrixActionCStarEquiv (G := G) (ι := κ))
    (CStarMatrix.ofMatrix
      (scalarMatrixLift (G := G) A * representedMatrix T * scalarMatrixLift (G := G) B))

/-- The construction recovers the literal product of the three block matrices. -/
@[simp] theorem representedScalarSandwich_matrix
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedMatrix (representedScalarSandwich A B T) =
      scalarMatrixLift (G := G) A * representedMatrix T * scalarMatrixLift (G := G) B :=
  representedMatrix_matrixActionCStarEquiv_ofMatrix _

/-- Concrete coefficient naturality, valid even for infinite Fourier support. -/
theorem representedScalarSandwich_coefficient
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) (g : G) :
    matrixFourierCoefficient (representedMatrix (representedScalarSandwich A B T)) g =
      A * matrixFourierCoefficient (representedMatrix T) g * B := by
  rw [representedScalarSandwich_matrix, matrixFourierCoefficient_mul_scalarMatrixLift,
    matrixFourierCoefficient_scalarMatrixLift_mul]

@[simp] theorem representedScalarSandwich_add
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich A B (T + U) =
      representedScalarSandwich A B T + representedScalarSandwich A B U := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_add,
    Matrix.mul_add, Matrix.add_mul]

@[simp] theorem representedScalarSandwich_smul
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (c : ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich A B (c • T) = c • representedScalarSandwich A B T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_smul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Scalar sandwiching is complex linear in the represented input. -/
def representedScalarSandwichLinear (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ]
      matrixActionRange (G := G) (ι := κ) where
  toFun := representedScalarSandwich A B
  map_add' := representedScalarSandwich_add A B
  map_smul' c T := representedScalarSandwich_smul A B c T

end Represented

section FreeSymbol

variable {α : Type*} [DecidableEq α] [Fintype α]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The actual Fourier action commutes with every rectangular scalar sandwich.
Both sides live in the represented algebra at the output matrix size. -/
theorem representedFreeSymbolOutput_scalarSandwich
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedFreeSymbolOutput N a (representedScalarSandwich A B T) =
      representedScalarSandwich A B (representedFreeSymbolOutput N a T) := by
  apply representedMatrix_injective
  apply matrixFourierCoefficient_ext
  intro g
  rw [representedFreeSymbolOutput_coefficient N a ha,
    representedScalarSandwich_coefficient, representedScalarSandwich_coefficient,
    representedFreeSymbolOutput_coefficient N a ha]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

end FreeSymbol

end Parcet.GroupTrace
