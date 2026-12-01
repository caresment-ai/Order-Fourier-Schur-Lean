import Parcet.Recovery.SchattenOperatorIdeal

/-!
# Comparison with the Euclidean operator norm

The concrete finite fourth norm dominates the Euclidean operator norm.
The proof first bounds the operator norm by the Hilbert--Schmidt norm,
then applies this bound to the column Gram matrix and uses the C-star
identity. The estimates include rectangular and empty matrices.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix Matrix.L2OpNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem matrix_opNorm_le_sqrt_frobeniusSq (X : Matrix ι κ ℂ) :
    ‖X‖ ≤ Real.sqrt (frobeniusSq X) := by
  classical
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  change ‖Matrix.toEuclideanLin X v‖ ≤ Real.sqrt (frobeniusSq X) * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (frobeniusSq_nonneg _)]
  let V : Matrix κ Unit ℂ := fun j _ => v j
  have h := frobeniusSq_mul_le X V
  simpa only [frobeniusSq, Matrix.mul_apply, Fintype.sum_unique, V,
    PiLp.norm_sq_eq_of_L2, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Complex.sq_norm] using h

theorem matrix_opNorm_le_schattenFour (X : Matrix ι κ ℂ) :
    ‖X‖ ≤ schattenFour X := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (schattenFour_nonneg _)).mp
  rw [schattenFour_sq, pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  simpa only [frobeniusSq_conjTranspose_mul] using
    matrix_opNorm_le_sqrt_frobeniusSq (X.conjTranspose * X)

theorem matrix_opNorm_le_schattenEight (X : Matrix ι κ ℂ) :
    ‖X‖ ≤ schattenEight X := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (schattenEight_nonneg _)).mp
  have h := matrix_opNorm_le_schattenFour (rowGram X)
  have hGram : ‖rowGram X‖ = ‖X‖ ^ 2 := by
    simpa only [rowGram, Matrix.conjTranspose_conjTranspose,
      Matrix.l2_opNorm_conjTranspose, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self X.conjTranspose
  rwa [hGram, ← schattenEight_sq] at h

end Parcet.Recovery
