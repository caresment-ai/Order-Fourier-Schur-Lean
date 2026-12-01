import Parcet.GroupTrace.RepresentedScalarSandwich
import Parcet.GroupTrace.TracialFourthPower
import Parcet.Recovery.SchattenOperatorIdeal

/-!
# Scalar operator-ideal bounds for concrete tracial fourth moments

The Hilbert--Schmidt operator-ideal bound is applied to every actual Fourier
coefficient and summed by Plancherel. The fourth-moment bound follows by
applying that quadratic estimate to the Gram matrix. All matrix sizes may
be rectangular and all traces are the unnormalized concrete group traces.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped BigOperators Matrix.L2OpNorm

universe uG uι uκ uμ

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ} {μ : Type uμ}
variable [Fintype ι] [Fintype κ] [Fintype μ]

/-- Scalar left multiplication is bounded in the actual tracial L2 energy. -/
theorem matrixCoefficientEnergy_scalarMatrixLift_mul [DecidableEq κ]
    (A : Matrix ι κ ℂ) (X : Matrix κ μ (groupVonNeumann G)) :
    matrixCoefficientEnergy (scalarMatrixLift (G := G) A * X) ≤
      ‖A‖ ^ 2 * matrixCoefficientEnergy X := by
  classical
  rw [matrixCoefficientEnergy_eq_tsum_frobeniusSq,
    matrixCoefficientEnergy_eq_tsum_frobeniusSq, ← tsum_mul_left]
  apply Summable.tsum_le_tsum ?_
    (summable_matrixFourierCoefficient_frobeniusSq (scalarMatrixLift (G := G) A * X))
    ((summable_matrixFourierCoefficient_frobeniusSq X).mul_left (‖A‖ ^ 2))
  intro g
  rw [matrixFourierCoefficient_scalarMatrixLift_mul]
  exact frobeniusSq_mul_le_opNorm_left A (matrixFourierCoefficient X g)

/-- Scalar right multiplication is bounded in the actual tracial L2 energy. -/
theorem matrixCoefficientEnergy_mul_scalarMatrixLift [DecidableEq μ]
    (X : Matrix ι κ (groupVonNeumann G)) (B : Matrix κ μ ℂ) :
    matrixCoefficientEnergy (X * scalarMatrixLift (G := G) B) ≤
      matrixCoefficientEnergy X * ‖B‖ ^ 2 := by
  classical
  rw [matrixCoefficientEnergy_eq_tsum_frobeniusSq,
    matrixCoefficientEnergy_eq_tsum_frobeniusSq, ← tsum_mul_right]
  apply Summable.tsum_le_tsum ?_
    (summable_matrixFourierCoefficient_frobeniusSq (X * scalarMatrixLift (G := G) B))
    ((summable_matrixFourierCoefficient_frobeniusSq X).mul_right (‖B‖ ^ 2))
  intro g
  rw [matrixFourierCoefficient_mul_scalarMatrixLift]
  exact frobeniusSq_mul_le_opNorm_right (matrixFourierCoefficient X g) B

omit [Fintype ι] in
/-- The noncommutative rectangular Gram product of a scalar left product. -/
theorem scalarMatrixLift_mul_rowGram
    (A : Matrix ι κ ℂ) (X : Matrix κ μ (groupVonNeumann G)) :
    (scalarMatrixLift (G := G) A * X) * (scalarMatrixLift (G := G) A * X).conjTranspose =
      scalarMatrixLift (G := G) A * (X * X.conjTranspose) * scalarMatrixLift (G := G) A.conjTranspose := by
  simp only [Matrix.conjTranspose_mul, scalarMatrixLift_conjTranspose, Matrix.mul_assoc]

/-- Rectangular cyclicity identifies the two fourth tracial moments. -/
theorem matrixTracialFourthMoment_conjTranspose [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixTracialFourthMoment X.conjTranspose = matrixTracialFourthMoment X := by
  unfold matrixTracialFourthMoment
  rw [Matrix.conjTranspose_conjTranspose]
  apply congrArg Complex.re
  calc
    matrixTrace ((X.conjTranspose * X) * (X.conjTranspose * X)) =
        matrixTrace (X.conjTranspose * ((X * X.conjTranspose) * X)) := by
      simp only [Matrix.mul_assoc]
    _ = matrixTrace (((X * X.conjTranspose) * X) * X.conjTranspose) :=
      matrixTrace_mul X.conjTranspose ((X * X.conjTranspose) * X)
    _ = matrixTrace ((X * X.conjTranspose) * (X * X.conjTranspose)) := by
      simp only [Matrix.mul_assoc]

/-- Left scalar multiplication has the fourth power of its Euclidean operator norm. -/
theorem matrixTracialFourthMoment_scalarMatrixLift_mul [DecidableEq G] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (X : Matrix κ μ (groupVonNeumann G)) :
    matrixTracialFourthMoment (scalarMatrixLift (G := G) A * X) ≤
      ‖A‖ ^ 4 * matrixTracialFourthMoment X := by
  classical
  rw [matrixTracialFourthMoment_eq_energy, scalarMatrixLift_mul_rowGram,
    matrixTracialFourthMoment_eq_energy]
  calc
    matrixCoefficientEnergy
        (scalarMatrixLift (G := G) A * (X * X.conjTranspose) * scalarMatrixLift (G := G) A.conjTranspose) ≤
        matrixCoefficientEnergy (scalarMatrixLift (G := G) A * (X * X.conjTranspose)) *
          ‖A.conjTranspose‖ ^ 2 :=
      matrixCoefficientEnergy_mul_scalarMatrixLift _ _
    _ ≤ (‖A‖ ^ 2 * matrixCoefficientEnergy (X * X.conjTranspose)) * ‖A‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right
        (matrixCoefficientEnergy_scalarMatrixLift_mul A (X * X.conjTranspose)) (sq_nonneg _)
    _ = ‖A‖ ^ 4 * matrixCoefficientEnergy (X * X.conjTranspose) := by ring

/-- Right scalar multiplication has the fourth power of its Euclidean operator norm. -/
theorem matrixTracialFourthMoment_mul_scalarMatrixLift [DecidableEq G] [DecidableEq μ]
    (X : Matrix ι κ (groupVonNeumann G)) (B : Matrix κ μ ℂ) :
    matrixTracialFourthMoment (X * scalarMatrixLift (G := G) B) ≤
      matrixTracialFourthMoment X * ‖B‖ ^ 4 := by
  classical
  calc
    matrixTracialFourthMoment (X * scalarMatrixLift (G := G) B) =
        matrixTracialFourthMoment (scalarMatrixLift (G := G) B.conjTranspose * X.conjTranspose) := by
      rw [scalarMatrixLift_conjTranspose, ← Matrix.conjTranspose_mul,
        matrixTracialFourthMoment_conjTranspose]
    _ ≤ ‖B.conjTranspose‖ ^ 4 * matrixTracialFourthMoment X.conjTranspose :=
      matrixTracialFourthMoment_scalarMatrixLift_mul _ _
    _ = matrixTracialFourthMoment X * ‖B‖ ^ 4 := by
      rw [Matrix.l2_opNorm_conjTranspose, matrixTracialFourthMoment_conjTranspose, mul_comm]

section Represented

variable [DecidableEq G] [DecidableEq ι] [DecidableEq κ]

/-- The old represented fourth power is precisely the matrix fourth moment. -/
theorem representedTracialFourthPower_eq_matrixMoment
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthPower T = matrixTracialFourthMoment (representedMatrix T) := by
  rw [representedTracialFourthPower_eq_energy, matrixTracialFourthMoment_eq_energy]

/-- The exact, dimension-independent scalar sandwich bound on the bounded L4 core. -/
theorem representedTracialFourthRoot_scalarSandwich
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot (representedScalarSandwich A B T) ≤
      ‖A‖ * representedTracialFourthRoot T * ‖B‖ := by
  apply (pow_le_pow_iff_left₀ (representedTracialFourthRoot_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg A)
      (representedTracialFourthRoot_nonneg T)) (norm_nonneg B))
      (by decide : (4 : ℕ) ≠ 0)).mp
  rw [representedTracialFourthRoot_pow_four, mul_pow, mul_pow,
    representedTracialFourthRoot_pow_four, representedTracialFourthPower_eq_matrixMoment,
    representedScalarSandwich_matrix, representedTracialFourthPower_eq_matrixMoment]
  exact (matrixTracialFourthMoment_mul_scalarMatrixLift _ _).trans
    (mul_le_mul_of_nonneg_right
      (matrixTracialFourthMoment_scalarMatrixLift_mul A (representedMatrix T))
      (pow_nonneg (norm_nonneg B) 4))

end Represented

end Parcet.GroupTrace
