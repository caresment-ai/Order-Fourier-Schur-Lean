import Parcet.Recovery.SchattenFourSandwich
import Parcet.Recovery.SchattenOperatorIdeal
import Mathlib.Data.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rectangular scalar action on the finite S8--S4 sandwich norm

Rectangular scalar tests reduce exactly to square tests by replacing their
two scalar weights by positive square roots of their Gram matrices. This
proves the full rectangular scalar-action inequality for the finite
sandwich norm. The direct-sum axiom and the converse factorization theorem
are separate questions and are not asserted here.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix Matrix.L2OpNorm Kronecker ComplexOrder

variable {A ι κ μ ν : Type*}
  [Fintype A] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem schattenFour_mul_eq_of_left_gram
    (L : Matrix κ ι ℂ) (H : Matrix μ ι ℂ)
    (h : L.conjTranspose * L = H.conjTranspose * H) (X : Matrix ι ν ℂ) :
    schattenFour (L * X) = schattenFour (H * X) := by
  have hg : (L * X).conjTranspose * (L * X) =
      (H * X).conjTranspose * (H * X) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg (fun C => X.conjTranspose * C * X) h
  simp only [schattenFour, fourthMoment_eq_col_trace, hg]

theorem schattenFour_mul_eq_of_right_gram
    (R : Matrix ι κ ℂ) (K : Matrix ι μ ℂ)
    (h : R * R.conjTranspose = K * K.conjTranspose) (X : Matrix ν ι ℂ) :
    schattenFour (X * R) = schattenFour (X * K) := by
  have hg : rowGram (X * R) = rowGram (X * K) := by
    simpa only [rowGram, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg (fun C => X * C * X.conjTranspose) h
  simp only [schattenFour, fourthMoment_eq_frobeniusSq, hg]

theorem schattenEight_eq_of_left_gram
    (L : Matrix κ ι ℂ) (H : Matrix μ ι ℂ)
    (h : L.conjTranspose * L = H.conjTranspose * H) :
    schattenEight L = schattenEight H := by
  rw [← schattenEight_conjTranspose L, ← schattenEight_conjTranspose H]
  simp only [schattenEight, rowGram, Matrix.conjTranspose_conjTranspose, h]

/-- A rectangular scalar matrix has a square positive Gram factor of
exactly the same Schatten-eight norm. -/
theorem exists_schattenEight_gram_square (L : Matrix κ ι ℂ) :
    ∃ H : Matrix ι ι ℂ, H.conjTranspose = H ∧
      H * H = L.conjTranspose * L ∧ schattenEight H = schattenEight L := by
  classical
  let hL := Matrix.posSemidef_conjTranspose_mul_self L
  let H := hL.sqrt
  have hH : H.conjTranspose = H := hL.posSemidef_sqrt.isHermitian
  have hsq : H * H = L.conjTranspose * L := hL.sqrt_mul_self
  refine ⟨H, hH, hsq, ?_⟩
  apply schattenEight_eq_of_left_gram
  rw [hH, hsq]

/-- The scalar matrix acting identically on the base finite space. -/
def scalarBlockLift [DecidableEq A] (L : Matrix κ ι ℂ) :
    Matrix (A × κ) (A × ι) ℂ := (1 : Matrix A A ℂ) ⊗ₖ L

omit [Fintype A] [Fintype ι] [Fintype κ] in
@[simp] theorem scalarBlockLift_apply [DecidableEq A] (L : Matrix κ ι ℂ)
    (a b : A) (i : κ) (j : ι) :
    scalarBlockLift L (a, i) (b, j) = if a = b then L i j else 0 := by
  simp [scalarBlockLift, Matrix.one_apply]

omit [Fintype A] [Fintype ι] [Fintype κ] in
@[simp] theorem scalarBlockLift_conjTranspose [DecidableEq A] (L : Matrix κ ι ℂ) :
    (scalarBlockLift (A := A) L).conjTranspose = scalarBlockLift L.conjTranspose := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · simp [Matrix.conjTranspose_apply, h]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

omit [Fintype κ] [Fintype μ] in
theorem scalarBlockLift_mul [DecidableEq A] (L : Matrix κ ι ℂ) (R : Matrix ι μ ℂ) :
    scalarBlockLift (A := A) (L * R) = scalarBlockLift L * scalarBlockLift R := by
  simpa only [scalarBlockLift, Matrix.one_mul] using
    Matrix.mul_kronecker_mul (1 : Matrix A A ℂ) 1 L R

omit [Fintype κ] in
theorem scalarBlockSandwich_eq_lift_mul [DecidableEq A]
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich L R X = scalarBlockLift L * X * scalarBlockLift R := by
  rw [Matrix.mul_assoc]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [scalarBlockSandwich, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

omit [Fintype μ] in
theorem scalarBlockSandwich_comp
    (P : Matrix μ κ ℂ) (Q : Matrix κ μ ℂ)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich P Q (scalarBlockSandwich L R X) =
      scalarBlockSandwich (P * L) (R * Q) X := by
  classical
  simp only [scalarBlockSandwich_eq_lift_mul, scalarBlockLift_mul, Matrix.mul_assoc]

/-- Every rectangular scalar test is controlled by the square-test
sandwich norm, with the exact constant one. -/
theorem schattenFourSandwichNorm_rectangular_bound
    (X : Matrix (A × ι) (A × ι) ℂ) (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) :
    schattenFour (scalarBlockSandwich L R X) ≤
      schattenFourSandwichNorm X * schattenEight L * schattenEight R := by
  classical
  obtain ⟨H, hHstar, hHsq, hHnorm⟩ := exists_schattenEight_gram_square L
  obtain ⟨K, hKstar, hKsq, hKnorm⟩ := exists_schattenEight_gram_square R.conjTranspose
  have hL : L.conjTranspose * L = H.conjTranspose * H := by rw [hHstar, hHsq]
  have hR : R * R.conjTranspose = K * K.conjTranspose := by
    rw [hKstar, hKsq, Matrix.conjTranspose_conjTranspose]
  have hLiftL : (scalarBlockLift (A := A) L).conjTranspose * scalarBlockLift L =
      (scalarBlockLift (A := A) H).conjTranspose * scalarBlockLift H := by
    rw [scalarBlockLift_conjTranspose, scalarBlockLift_conjTranspose,
      ← scalarBlockLift_mul, ← scalarBlockLift_mul, hL]
  have hLiftR : scalarBlockLift (A := A) R * (scalarBlockLift R).conjTranspose =
      scalarBlockLift (A := A) K * (scalarBlockLift K).conjTranspose := by
    rw [scalarBlockLift_conjTranspose, scalarBlockLift_conjTranspose,
      ← scalarBlockLift_mul, ← scalarBlockLift_mul, hR]
  have heq : schattenFour (scalarBlockSandwich L R X) =
      schattenFour (scalarBlockSandwich H K X) := by
    rw [scalarBlockSandwich_eq_lift_mul, scalarBlockSandwich_eq_lift_mul,
      Matrix.mul_assoc]
    rw [schattenFour_mul_eq_of_left_gram _ _ hLiftL]
    rw [← Matrix.mul_assoc, schattenFour_mul_eq_of_right_gram _ _ hLiftR]
  rw [heq]
  simpa only [hHnorm, hKnorm, schattenEight_conjTranspose] using
    schattenFourSandwichNorm_bound X H K

/-- The rectangular scalar-action inequality for the finite sandwich
norm. The scalar norms are genuine Euclidean operator norms. -/
theorem schattenFourSandwichNorm_scalarBlockSandwich_le
    [DecidableEq ι] [DecidableEq κ]
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm (scalarBlockSandwich L R X) ≤
      ‖L‖ * schattenFourSandwichNorm X * ‖R‖ := by
  apply schattenFourSandwichNorm_le _ _
    (mul_nonneg (mul_nonneg (norm_nonneg L) (schattenFourSandwichNorm_nonneg X)) (norm_nonneg R))
  intro P Q
  rw [scalarBlockSandwich_comp]
  calc
    schattenFour (scalarBlockSandwich (P * L) (R * Q) X) ≤
        schattenFourSandwichNorm X * schattenEight (P * L) * schattenEight (R * Q) :=
      schattenFourSandwichNorm_rectangular_bound X _ _
    _ ≤ (schattenFourSandwichNorm X * (schattenEight P * ‖L‖)) *
        (‖R‖ * schattenEight Q) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (schattenEight_mul_le_opNorm_right P L)
          (schattenFourSandwichNorm_nonneg X))
        (schattenEight_mul_le_opNorm_left R Q)
        (schattenEight_nonneg _) (mul_nonneg (schattenFourSandwichNorm_nonneg X)
          (mul_nonneg (schattenEight_nonneg P) (norm_nonneg L)))
    _ = (‖L‖ * schattenFourSandwichNorm X * ‖R‖) * schattenEight P * schattenEight Q := by ring

end Parcet.Recovery
