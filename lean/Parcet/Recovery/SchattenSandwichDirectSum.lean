import Parcet.Recovery.SchattenSandwichMatrixAction

/-!
# Finite block direct sums and coordinate compression

Coordinate compression is contractive for the finite sandwich norm.
The actual S4 and S8 moments have their expected additive block formulas.
These give the lower bound in the Ruan direct-sum identity. An upper
bound by the maximum is not asserted here.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix Matrix.L2OpNorm

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [Fintype κ]

/-- The scalar coordinate restriction associated with an embedding. -/
def scalarCoordinateMatrix [DecidableEq κ] (e : ι ↪ κ) : Matrix ι κ ℂ :=
  fun i k => if e i = k then 1 else 0

omit [Fintype ι] in
theorem scalarCoordinateMatrix_mul_conjTranspose [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) :
    scalarCoordinateMatrix e * (scalarCoordinateMatrix e).conjTranspose = 1 := by
  ext i j
  simp [Matrix.mul_apply, scalarCoordinateMatrix, Matrix.conjTranspose_apply,
    Matrix.one_apply, e.injective.eq_iff, eq_comm]

theorem scalarCoordinateMatrix_opNorm_le [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) : ‖scalarCoordinateMatrix e‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (scalarCoordinateMatrix e).conjTranspose
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
    scalarCoordinateMatrix_mul_conjTranspose] at h
  apply (sq_le_one_iff₀ (norm_nonneg (scalarCoordinateMatrix e))).mp
  rw [pow_two, ← h]
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

omit [Fintype A] [Fintype ι] in
theorem scalarBlockSandwich_coordinate [DecidableEq κ] (e : ι ↪ κ)
    (Z : Matrix (A × κ) (A × κ) ℂ) :
    scalarBlockSandwich (scalarCoordinateMatrix e) (scalarCoordinateMatrix e).conjTranspose Z =
      Z.submatrix (fun p : A × ι => (p.1, e p.2)) (fun p : A × ι => (p.1, e p.2)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [scalarBlockSandwich, scalarCoordinateMatrix, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, eq_comm]

theorem schattenFourSandwichNorm_submatrix_le (e : ι ↪ κ)
    (Z : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm
      (Z.submatrix (fun p : A × ι => (p.1, e p.2)) (fun p : A × ι => (p.1, e p.2))) ≤
      schattenFourSandwichNorm Z := by
  classical
  rw [← scalarBlockSandwich_coordinate e Z]
  have he := scalarCoordinateMatrix_opNorm_le e
  calc
    schattenFourSandwichNorm
        (scalarBlockSandwich (scalarCoordinateMatrix e) (scalarCoordinateMatrix e).conjTranspose Z) ≤
        ‖scalarCoordinateMatrix e‖ * schattenFourSandwichNorm Z *
          ‖(scalarCoordinateMatrix e).conjTranspose‖ :=
      schattenFourSandwichNorm_scalarBlockSandwich_le _ _ _
    _ ≤ 1 * schattenFourSandwichNorm Z * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right he (schattenFourSandwichNorm_nonneg Z)) he
        (norm_nonneg _) (mul_nonneg zero_le_one (schattenFourSandwichNorm_nonneg Z))
    _ = schattenFourSandwichNorm Z := by ring

/-- Direct sum in the scalar matrix level, preserving the base indices. -/
def scalarBlockDirectSum (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) : Matrix (A × (ι ⊕ κ)) (A × (ι ⊕ κ)) ℂ :=
  fun u v => match u.2, v.2 with
    | Sum.inl i, Sum.inl j => X (u.1, i) (v.1, j)
    | Sum.inr i, Sum.inr j => Y (u.1, i) (v.1, j)
    | _, _ => 0

omit [Fintype A] [Fintype ι] [Fintype κ] in
@[simp] theorem scalarBlockDirectSum_inl (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) (a b : A) (i j : ι) :
    scalarBlockDirectSum X Y (a, Sum.inl i) (b, Sum.inl j) = X (a, i) (b, j) := rfl

omit [Fintype A] [Fintype ι] [Fintype κ] in
@[simp] theorem scalarBlockDirectSum_inr (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) (a b : A) (i j : κ) :
    scalarBlockDirectSum X Y (a, Sum.inr i) (b, Sum.inr j) = Y (a, i) (b, j) := rfl

theorem rowGram_scalarBlockDirectSum (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    rowGram (scalarBlockDirectSum X Y) = scalarBlockDirectSum (rowGram X) (rowGram Y) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases i <;> cases j <;>
    simp [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, scalarBlockDirectSum]

theorem frobeniusSq_scalarBlockDirectSum (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    frobeniusSq (scalarBlockDirectSum X Y) = frobeniusSq X + frobeniusSq Y := by
  simp [frobeniusSq, Fintype.sum_prod_type, Fintype.sum_sum_type,
    scalarBlockDirectSum, Finset.sum_add_distrib]

theorem fourthMoment_scalarBlockDirectSum (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    fourthMoment (scalarBlockDirectSum X Y) = fourthMoment X + fourthMoment Y := by
  rw [fourthMoment_eq_frobeniusSq, rowGram_scalarBlockDirectSum,
    frobeniusSq_scalarBlockDirectSum]
  rfl

theorem schattenFour_scalarBlockDirectSum_pow_four (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFour (scalarBlockDirectSum X Y) ^ 4 = schattenFour X ^ 4 + schattenFour Y ^ 4 := by
  simp only [schattenFour_pow_four, fourthMoment_scalarBlockDirectSum]

theorem schattenEight_scalarBlockDirectSum_pow_eight (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenEight (scalarBlockDirectSum X Y) ^ 8 = schattenEight X ^ 8 + schattenEight Y ^ 8 := by
  simp only [schattenEight_pow_eight, rowGram_scalarBlockDirectSum, fourthMoment_scalarBlockDirectSum]

theorem schattenFourSandwichNorm_directSum_left_le (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm X ≤ schattenFourSandwichNorm (scalarBlockDirectSum X Y) := by
  simpa only [Matrix.submatrix, Function.Embedding.inl, scalarBlockDirectSum] using
    schattenFourSandwichNorm_submatrix_le (Function.Embedding.inl : ι ↪ ι ⊕ κ)
      (scalarBlockDirectSum X Y)

theorem schattenFourSandwichNorm_directSum_right_le (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm Y ≤ schattenFourSandwichNorm (scalarBlockDirectSum X Y) := by
  simpa only [Matrix.submatrix, Function.Embedding.inr, scalarBlockDirectSum] using
    schattenFourSandwichNorm_submatrix_le (Function.Embedding.inr : κ ↪ ι ⊕ κ)
      (scalarBlockDirectSum X Y)

theorem max_schattenFourSandwichNorm_le_directSum (X : Matrix (A × ι) (A × ι) ℂ)
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) ≤
      schattenFourSandwichNorm (scalarBlockDirectSum X Y) :=
  max_le (schattenFourSandwichNorm_directSum_left_le X Y)
    (schattenFourSandwichNorm_directSum_right_le X Y)

omit [Fintype A] [Fintype κ] in
theorem scalarBlockSandwich_inl_extension [DecidableEq ι] [DecidableEq κ]
    (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich
        (scalarCoordinateMatrix (Function.Embedding.inl : ι ↪ ι ⊕ κ)).conjTranspose
        (scalarCoordinateMatrix (Function.Embedding.inl : ι ↪ ι ⊕ κ)) X =
      scalarBlockDirectSum X (0 : Matrix (A × κ) (A × κ) ℂ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases i <;> cases j <;>
    simp [scalarBlockSandwich, scalarCoordinateMatrix, Matrix.conjTranspose_apply,
      scalarBlockDirectSum, Function.Embedding.inl]

omit [Fintype A] [Fintype ι] in
theorem scalarBlockSandwich_inr_extension [DecidableEq ι] [DecidableEq κ]
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    scalarBlockSandwich
        (scalarCoordinateMatrix (Function.Embedding.inr : κ ↪ ι ⊕ κ)).conjTranspose
        (scalarCoordinateMatrix (Function.Embedding.inr : κ ↪ ι ⊕ κ)) Y =
      scalarBlockDirectSum (0 : Matrix (A × ι) (A × ι) ℂ) Y := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases i <;> cases j <;>
    simp [scalarBlockSandwich, scalarCoordinateMatrix, Matrix.conjTranspose_apply,
      scalarBlockDirectSum, Function.Embedding.inr]

private theorem sandwich_coordinate_extension_bound [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm
      (scalarBlockSandwich (scalarCoordinateMatrix e).conjTranspose (scalarCoordinateMatrix e) X) ≤
        schattenFourSandwichNorm X := by
  have he := scalarCoordinateMatrix_opNorm_le e
  calc
    schattenFourSandwichNorm
        (scalarBlockSandwich (scalarCoordinateMatrix e).conjTranspose (scalarCoordinateMatrix e) X) ≤
        ‖(scalarCoordinateMatrix e).conjTranspose‖ * schattenFourSandwichNorm X *
          ‖scalarCoordinateMatrix e‖ :=
      schattenFourSandwichNorm_scalarBlockSandwich_le _ _ _
    _ ≤ 1 * schattenFourSandwichNorm X * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right he (schattenFourSandwichNorm_nonneg X)) he
        (norm_nonneg _) (mul_nonneg zero_le_one (schattenFourSandwichNorm_nonneg X))
    _ = schattenFourSandwichNorm X := by ring

@[simp] theorem schattenFourSandwichNorm_directSum_zero_right
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm (scalarBlockDirectSum X (0 : Matrix (A × κ) (A × κ) ℂ)) =
      schattenFourSandwichNorm X := by
  classical
  apply le_antisymm
  · rw [← scalarBlockSandwich_inl_extension]
    exact sandwich_coordinate_extension_bound _ X
  · exact schattenFourSandwichNorm_directSum_left_le X 0

@[simp] theorem schattenFourSandwichNorm_directSum_zero_left
    (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm (scalarBlockDirectSum (0 : Matrix (A × ι) (A × ι) ℂ) Y) =
      schattenFourSandwichNorm Y := by
  classical
  apply le_antisymm
  · rw [← scalarBlockSandwich_inr_extension]
    exact sandwich_coordinate_extension_bound _ Y
  · exact schattenFourSandwichNorm_directSum_right_le 0 Y

theorem schattenFourSandwichNorm_directSum_le_add
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm (scalarBlockDirectSum X Y) ≤
      schattenFourSandwichNorm X + schattenFourSandwichNorm Y := by
  have hsum : scalarBlockDirectSum X Y = scalarBlockDirectSum X 0 + scalarBlockDirectSum 0 Y := by
    ext ⟨a, i⟩ ⟨b, j⟩
    cases i <;> cases j <;> simp [scalarBlockDirectSum]
  rw [hsum]
  simpa only [schattenFourSandwichNorm_directSum_zero_right,
    schattenFourSandwichNorm_directSum_zero_left] using
    schattenFourSandwichNorm_add_le (scalarBlockDirectSum X (0 : Matrix (A × κ) (A × κ) ℂ))
      (scalarBlockDirectSum (0 : Matrix (A × ι) (A × ι) ℂ) Y)

end Parcet.Recovery
