import Parcet.Recovery.SchattenFourCompression
import Parcet.Recovery.SchattenFourThirdFormula

/-!
# Compression and zero extension for the genuine finite four-thirds norm

The trace pairing makes coordinate compression and extension by zero
adjoint to one another. The proved S4 contraction and isometry therefore
give the corresponding results for the actual fractional S4/3 norm.
No infinite-dimensional dual representation theorem is required.
-/

noncomputable section
namespace Parcet.Recovery

open scoped BigOperators

private theorem fourThird_sum_embedding_eq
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

theorem trace_mul_schattenZeroExtend_conjTranspose
    (e : A ↪ B) (X : Matrix B B ℂ) (Y : Matrix A A ℂ) :
    Matrix.trace (X * (schattenZeroExtend e e Y).conjTranspose) =
      Matrix.trace (X.submatrix e e * Y.conjTranspose) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have hrow := fourThird_sum_embedding_eq e
    (fun i => ∑ j, X i j * star (schattenZeroExtend e e Y i j))
    (by
      intro i hi
      simp only [schattenZeroExtend_zero_off_row e e Y i hi, star_zero,
        mul_zero, Finset.sum_const_zero])
  dsimp only at hrow
  rw [← hrow]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have hcol := fourThird_sum_embedding_eq e
    (fun j => X (e i) j * star (schattenZeroExtend e e Y (e i) j))
    (by
      intro j hj
      change X (e i) j * star (schattenZeroExtend e e Y (e i) j) = 0
      rw [schattenZeroExtend_zero_off_column e e Y (e i) j hj, star_zero, mul_zero])
  dsimp only at hcol
  rw [← hcol]
  simp only [schattenZeroExtend_apply]

theorem trace_schattenZeroExtend_mul_conjTranspose
    (e : A ↪ B) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    Matrix.trace (schattenZeroExtend e e X * Y.conjTranspose) =
      Matrix.trace (X * (Y.submatrix e e).conjTranspose) := by
  have h := congrArg star (trace_mul_schattenZeroExtend_conjTranspose e Y X)
  simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h

end Pairing

section NormAxioms

variable {A : Type*} [Fintype A] [DecidableEq A]

@[simp] theorem schattenFourThird_zero :
    schattenFourThird (0 : Matrix A A ℂ) = 0 := by
  rw [← schattenFourTraceFunctional_norm, schattenFourTraceFunctional_zero, norm_zero]

@[simp] theorem schattenFourThird_eq_zero_iff (X : Matrix A A ℂ) :
    schattenFourThird X = 0 ↔ X = 0 := by
  rw [← schattenFourTraceFunctional_norm, norm_eq_zero]
  constructor
  · intro h
    apply schattenFourTraceFunctional_injective
    rw [h, schattenFourTraceFunctional_zero]
  · rintro rfl
    exact schattenFourTraceFunctional_zero

theorem schattenFourThird_add_le (X Y : Matrix A A ℂ) :
    schattenFourThird (X + Y) ≤ schattenFourThird X + schattenFourThird Y := by
  simp only [← schattenFourTraceFunctional_norm, schattenFourTraceFunctional_add]
  exact norm_add_le _ _

@[simp] theorem schattenFourThird_smul (c : ℂ) (X : Matrix A A ℂ) :
    schattenFourThird (c • X) = ‖c‖ * schattenFourThird X := by
  simp only [← schattenFourTraceFunctional_norm, schattenFourTraceFunctional_smul]
  exact (norm_smul (star c) (schattenFourTraceFunctional X)).trans (by rw [norm_star])

end NormAxioms

section Compression

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem schattenFourThird_submatrix_le (e : A ↪ B) (Y : Matrix B B ℂ) :
    schattenFourThird (Y.submatrix e e) ≤ schattenFourThird Y := by
  rw [← schattenFourTraceFunctional_norm, ← schattenFourTraceFunctional_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  have h := (schattenFourTraceFunctional Y).le_opNorm (schattenFourZeroExtension e e X)
  rw [(schattenFourZeroExtension e e).norm_map] at h
  change ‖Matrix.trace (schattenZeroExtend e e (schattenFourSpaceLinearEquiv X) *
    Y.conjTranspose)‖ ≤ _ at h
  rw [trace_schattenZeroExtend_mul_conjTranspose] at h
  exact h

theorem schattenFourThird_schattenZeroExtend_le (e : A ↪ B) (Y : Matrix A A ℂ) :
    schattenFourThird (schattenZeroExtend e e Y) ≤ schattenFourThird Y := by
  rw [← schattenFourTraceFunctional_norm, ← schattenFourTraceFunctional_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  change ‖Matrix.trace (schattenFourSpaceLinearEquiv X *
    (schattenZeroExtend e e Y).conjTranspose)‖ ≤ _
  rw [trace_mul_schattenZeroExtend_conjTranspose]
  have h := (schattenFourTraceFunctional Y).le_opNorm (schattenFourCompression e e X)
  exact h.trans (mul_le_mul_of_nonneg_left
    (schattenFour_submatrix_le e e (schattenFourSpaceLinearEquiv X)) (norm_nonneg _))

/-- Exact isometry for the actual fractional Schatten norm, including empty indices. -/
theorem schattenFourThird_schattenZeroExtend (e : A ↪ B) (Y : Matrix A A ℂ) :
    schattenFourThird (schattenZeroExtend e e Y) = schattenFourThird Y := by
  apply le_antisymm (schattenFourThird_schattenZeroExtend_le e Y)
  have h := schattenFourThird_submatrix_le e (schattenZeroExtend e e Y)
  simpa only [schattenZeroExtend_submatrix] using h

end Compression

section IntrinsicNorm

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The normed-space form has no decidable-equality parameters. -/
theorem schattenFourTraceFunctional_schattenZeroExtend_norm
    (e : A ↪ B) (Y : Matrix A A ℂ) :
    ‖schattenFourTraceFunctional (schattenZeroExtend e e Y)‖ =
      ‖schattenFourTraceFunctional Y‖ := by
  classical
  rw [schattenFourTraceFunctional_norm, schattenFourTraceFunctional_norm]
  exact schattenFourThird_schattenZeroExtend e Y

theorem schattenFourTraceFunctional_submatrix_norm_le
    (e : A ↪ B) (Y : Matrix B B ℂ) :
    ‖schattenFourTraceFunctional (Y.submatrix e e)‖ ≤
      ‖schattenFourTraceFunctional Y‖ := by
  classical
  rw [schattenFourTraceFunctional_norm, schattenFourTraceFunctional_norm]
  exact schattenFourThird_submatrix_le e Y

end IntrinsicNorm

end Parcet.Recovery
