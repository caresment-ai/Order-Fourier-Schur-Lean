import Parcet.Recovery.SchattenFourThirdCompression

/-! # Rectangular coordinate restriction for the genuine finite q norm -/

noncomputable section
namespace Parcet.Recovery
open scoped BigOperators

private theorem blockCoordinate_sum_embedding_eq
    {A B : Type*} [Fintype A] [Fintype B]
    {R : Type*} [AddCommMonoid R] (e : A ↪ B) (f : B → R)
    (hf : ∀ b, (¬ ∃ a, e a = b) → f b = 0) :
    (∑ a, f (e a)) = ∑ b, f b := by
  classical
  calc
    (∑ a, f (e a)) = ∑ b ∈ Finset.univ.image e, f b := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => e.injective h
    _ = ∑ b, f b := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      apply hf
      simpa using hb

section Pairing

variable {A B : Type*} [Fintype A] [Fintype B]

theorem trace_mul_rectangularZeroExtend_conjTranspose
    (e f : A ↪ B) (X : Matrix B B ℂ) (Y : Matrix A A ℂ) :
    Matrix.trace (X * (schattenZeroExtend e f Y).conjTranspose) =
      Matrix.trace (X.submatrix e f * Y.conjTranspose) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have hrow := blockCoordinate_sum_embedding_eq e
    (fun i => ∑ j, X i j * star (schattenZeroExtend e f Y i j))
    (by
      intro i hi
      simp only [schattenZeroExtend_zero_off_row e f Y i hi, star_zero,
        mul_zero, Finset.sum_const_zero])
  dsimp only at hrow
  rw [← hrow]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have hcol := blockCoordinate_sum_embedding_eq f
    (fun j => X (e i) j * star (schattenZeroExtend e f Y (e i) j))
    (by
      intro j hj
      change X (e i) j * star (schattenZeroExtend e f Y (e i) j) = 0
      rw [schattenZeroExtend_zero_off_column e f Y (e i) j hj, star_zero, mul_zero])
  dsimp only at hcol
  rw [← hcol]
  simp only [schattenZeroExtend_apply]

theorem trace_rectangularZeroExtend_mul_conjTranspose
    (e f : A ↪ B) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    Matrix.trace (schattenZeroExtend e f X * Y.conjTranspose) =
      Matrix.trace (X * (Y.submatrix e f).conjTranspose) := by
  have h := congrArg star (trace_mul_rectangularZeroExtend_conjTranspose e f Y X)
  simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h

end Pairing

section Norm
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem schattenFourThird_submatrix_two_le (e f : A ↪ B) (Y : Matrix B B ℂ) :
    schattenFourThird (Y.submatrix e f) ≤ schattenFourThird Y := by
  rw [← schattenFourTraceFunctional_norm, ← schattenFourTraceFunctional_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  have h := (schattenFourTraceFunctional Y).le_opNorm (schattenFourZeroExtension e f X)
  rw [(schattenFourZeroExtension e f).norm_map] at h
  change ‖Matrix.trace (schattenZeroExtend e f (schattenFourSpaceLinearEquiv X) *
    Y.conjTranspose)‖ ≤ _ at h
  rw [trace_rectangularZeroExtend_mul_conjTranspose] at h
  exact h

theorem schattenFourThird_rectangularZeroExtend_le (e f : A ↪ B) (Y : Matrix A A ℂ) :
    schattenFourThird (schattenZeroExtend e f Y) ≤ schattenFourThird Y := by
  rw [← schattenFourTraceFunctional_norm, ← schattenFourTraceFunctional_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  change ‖Matrix.trace (schattenFourSpaceLinearEquiv X *
    (schattenZeroExtend e f Y).conjTranspose)‖ ≤ _
  rw [trace_mul_rectangularZeroExtend_conjTranspose]
  have h := (schattenFourTraceFunctional Y).le_opNorm (schattenFourCompression e f X)
  exact h.trans (mul_le_mul_of_nonneg_left
    (schattenFour_submatrix_le e f (schattenFourSpaceLinearEquiv X)) (norm_nonneg _))

theorem schattenFourThird_rectangularZeroExtend (e f : A ↪ B) (Y : Matrix A A ℂ) :
    schattenFourThird (schattenZeroExtend e f Y) = schattenFourThird Y := by
  apply le_antisymm (schattenFourThird_rectangularZeroExtend_le e f Y)
  have h := schattenFourThird_submatrix_two_le e f (schattenZeroExtend e f Y)
  simpa only [schattenZeroExtend_submatrix] using h

end Norm
end Parcet.Recovery
