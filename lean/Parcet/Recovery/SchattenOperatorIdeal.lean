import Parcet.Recovery.SchattenEight
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator-ideal estimates for the finite S4 and S8 norms

The scalar matrix norms in this file are the Euclidean operator norms.
The initial Hilbert--Schmidt estimate follows by applying a matrix to
each column. Applying that estimate to a Gram matrix proves the S4
ideal property; applying the S4 estimate to a Gram matrix proves the
S8 ideal property. No spectral or operator-space assumptions are used.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix Matrix.L2OpNorm

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem frobeniusSq_mul_le_opNorm_left [DecidableEq κ]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) :
    frobeniusSq (L * X) ≤ ‖L‖ ^ 2 * frobeniusSq X := by
  have hcol (j : μ) :
      (∑ i, Complex.normSq ((L * X) i j)) ≤
        ‖L‖ ^ 2 * ∑ k, Complex.normSq (X k j) := by
    let v : EuclideanSpace ℂ κ := (EuclideanSpace.equiv κ ℂ).symm fun k => X k j
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.l2_opNorm_mulVec L v) 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
    change (∑ i, ‖(L * X) i j‖ ^ 2) ≤ ‖L‖ ^ 2 * ∑ k, ‖X k j‖ ^ 2 at h
    simpa only [Complex.sq_norm] using h
  calc
    frobeniusSq (L * X) = ∑ j, ∑ i, Complex.normSq ((L * X) i j) := Finset.sum_comm
    _ ≤ ∑ j, ‖L‖ ^ 2 * ∑ k, Complex.normSq (X k j) :=
      Finset.sum_le_sum fun j _ => hcol j
    _ = ‖L‖ ^ 2 * frobeniusSq X := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

theorem frobeniusSq_mul_le_opNorm_right [DecidableEq μ]
    (X : Matrix ι κ ℂ) (R : Matrix κ μ ℂ) :
    frobeniusSq (X * R) ≤ frobeniusSq X * ‖R‖ ^ 2 := by
  classical
  calc
    frobeniusSq (X * R) = frobeniusSq (R.conjTranspose * X.conjTranspose) := by
      rw [← Matrix.conjTranspose_mul, frobeniusSq_conjTranspose]
    _ ≤ ‖R.conjTranspose‖ ^ 2 * frobeniusSq X.conjTranspose :=
      frobeniusSq_mul_le_opNorm_left _ _
    _ = frobeniusSq X * ‖R‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose, frobeniusSq_conjTranspose, mul_comm]

omit [Fintype ι] in
theorem rowGram_mul_left (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) :
    rowGram (L * X) = L * rowGram X * L.conjTranspose := by
  simp only [rowGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem fourthMoment_mul_le_opNorm_left [DecidableEq κ]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) :
    fourthMoment (L * X) ≤ ‖L‖ ^ 4 * fourthMoment X := by
  classical
  rw [fourthMoment_eq_frobeniusSq, rowGram_mul_left, fourthMoment_eq_frobeniusSq]
  calc
    frobeniusSq (L * rowGram X * L.conjTranspose) ≤
        frobeniusSq (L * rowGram X) * ‖L.conjTranspose‖ ^ 2 :=
      frobeniusSq_mul_le_opNorm_right _ _
    _ ≤ (‖L‖ ^ 2 * frobeniusSq (rowGram X)) * ‖L‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right
        (frobeniusSq_mul_le_opNorm_left L (rowGram X)) (sq_nonneg _)
    _ = ‖L‖ ^ 4 * frobeniusSq (rowGram X) := by ring

theorem schattenFour_mul_le_opNorm_left [DecidableEq κ]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) :
    schattenFour (L * X) ≤ ‖L‖ * schattenFour X := by
  apply (pow_le_pow_iff_left₀ (schattenFour_nonneg _)
    (mul_nonneg (norm_nonneg _) (schattenFour_nonneg _)) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, schattenFour_pow_four, schattenFour_pow_four]
  exact fourthMoment_mul_le_opNorm_left L X

theorem schattenFour_mul_le_opNorm_right [DecidableEq μ]
    (X : Matrix ι κ ℂ) (R : Matrix κ μ ℂ) :
    schattenFour (X * R) ≤ schattenFour X * ‖R‖ := by
  classical
  calc
    schattenFour (X * R) = schattenFour (R.conjTranspose * X.conjTranspose) := by
      rw [← Matrix.conjTranspose_mul, schattenFour_conjTranspose]
    _ ≤ ‖R.conjTranspose‖ * schattenFour X.conjTranspose :=
      schattenFour_mul_le_opNorm_left _ _
    _ = schattenFour X * ‖R‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, schattenFour_conjTranspose, mul_comm]

theorem schattenFour_mul_mul_le_opNorm [DecidableEq κ] [DecidableEq ν]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) (R : Matrix μ ν ℂ) :
    schattenFour (L * X * R) ≤ ‖L‖ * schattenFour X * ‖R‖ := by
  exact (schattenFour_mul_le_opNorm_right _ _).trans
    (mul_le_mul_of_nonneg_right (schattenFour_mul_le_opNorm_left L X) (norm_nonneg R))

theorem schattenEight_mul_le_opNorm_left [DecidableEq κ]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) :
    schattenEight (L * X) ≤ ‖L‖ * schattenEight X := by
  classical
  apply (sq_le_sq₀ (schattenEight_nonneg _)
    (mul_nonneg (norm_nonneg _) (schattenEight_nonneg _))).mp
  rw [mul_pow, schattenEight_sq, schattenEight_sq, rowGram_mul_left]
  calc
    schattenFour (L * rowGram X * L.conjTranspose) ≤
        ‖L‖ * schattenFour (rowGram X) * ‖L.conjTranspose‖ :=
      schattenFour_mul_mul_le_opNorm _ _ _
    _ = ‖L‖ ^ 2 * schattenFour (rowGram X) := by
      rw [Matrix.l2_opNorm_conjTranspose]
      ring

theorem schattenEight_mul_le_opNorm_right [DecidableEq μ]
    (X : Matrix ι κ ℂ) (R : Matrix κ μ ℂ) :
    schattenEight (X * R) ≤ schattenEight X * ‖R‖ := by
  classical
  calc
    schattenEight (X * R) = schattenEight (R.conjTranspose * X.conjTranspose) := by
      rw [← Matrix.conjTranspose_mul, schattenEight_conjTranspose]
    _ ≤ ‖R.conjTranspose‖ * schattenEight X.conjTranspose :=
      schattenEight_mul_le_opNorm_left _ _
    _ = schattenEight X * ‖R‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, schattenEight_conjTranspose, mul_comm]

theorem schattenEight_mul_mul_le_opNorm [DecidableEq κ] [DecidableEq ν]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ ℂ) (R : Matrix μ ν ℂ) :
    schattenEight (L * X * R) ≤ ‖L‖ * schattenEight X * ‖R‖ := by
  exact (schattenEight_mul_le_opNorm_right _ _).trans
    (mul_le_mul_of_nonneg_right (schattenEight_mul_le_opNorm_left L X) (norm_nonneg R))

end Parcet.Recovery
