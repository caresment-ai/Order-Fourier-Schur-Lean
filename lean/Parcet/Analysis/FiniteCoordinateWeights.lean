import Parcet.Analysis.MatrixHilbertSchmidtNormalization

/-! # Finite scalar coordinate weights with an exact left inverse -/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def finiteCoordinateWeight (e : ι ↪ κ) : Matrix κ ι ℂ :=
  fun r i => if r = e i then 1 else 0

omit [Fintype ι] in
theorem finiteCoordinateWeight_transpose_mul (e : ι ↪ κ) :
    (finiteCoordinateWeight e).transpose * finiteCoordinateWeight e = 1 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, finiteCoordinateWeight]
  simp [ite_mul, mul_ite, Matrix.one_apply, e.injective.eq_iff, eq_comm]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem finiteCoordinateWeight_conjTranspose (e : ι ↪ κ) :
    (finiteCoordinateWeight e).conjTranspose = (finiteCoordinateWeight e).transpose := by
  apply Matrix.ext
  intro i r
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, finiteCoordinateWeight]

omit [Fintype ι] [Fintype κ] in
theorem finiteCoordinateWeight_symm (e : ι ≃ κ) :
    finiteCoordinateWeight e.symm.toEmbedding = (finiteCoordinateWeight e.toEmbedding).transpose := by
  apply Matrix.ext
  intro i r
  simp [finiteCoordinateWeight, Matrix.transpose_apply, e.eq_symm_apply, eq_comm]

omit [Fintype κ] in
theorem finiteCoordinateWeight_mul_transpose (e : ι ≃ κ) :
    finiteCoordinateWeight e.toEmbedding * (finiteCoordinateWeight e.toEmbedding).transpose = 1 := by
  have h := finiteCoordinateWeight_transpose_mul e.symm.toEmbedding
  rw [finiteCoordinateWeight_symm e, Matrix.transpose_transpose] at h
  exact h

omit [DecidableEq ι] in
theorem finiteCoordinateWeight_frobeniusSq (e : ι ↪ κ) :
    frobeniusSq (finiteCoordinateWeight e) = Fintype.card ι := by
  unfold frobeniusSq
  rw [Finset.sum_comm]
  simp [finiteCoordinateWeight]

omit [DecidableEq ι] in
theorem finiteCoordinateWeight_hilbertSchmidt_product (e : ι ↪ κ) :
    Real.sqrt (frobeniusSq (finiteCoordinateWeight e)) *
      Real.sqrt (frobeniusSq (finiteCoordinateWeight e).transpose) = Fintype.card ι := by
  rw [frobeniusSq_transpose, finiteCoordinateWeight_frobeniusSq,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

section Rectangular

variable {μ : Type*} [Fintype μ]

omit [Fintype κ] [Fintype μ] in
theorem finiteCoordinateWeight_equiv_mul (e : ι ≃ κ) (X : Matrix ι μ ℂ) :
    finiteCoordinateWeight e.toEmbedding * X = X.submatrix e.symm id := by
  apply Matrix.ext
  intro r i
  have he (x : ι) : (r = e x) ↔ (x = e.symm r) := by
    constructor
    · intro h
      simpa using congrArg e.symm h.symm
    · intro h
      simp [h]
  simp [Matrix.mul_apply, finiteCoordinateWeight, Matrix.submatrix_apply, he, ite_mul]

theorem finiteCoordinateWeight_mul_frobeniusSq (e : ι ≃ κ) (X : Matrix ι μ ℂ) :
    frobeniusSq (finiteCoordinateWeight e.toEmbedding * X) = frobeniusSq X := by
  rw [finiteCoordinateWeight_equiv_mul e X]
  unfold frobeniusSq
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem finiteCoordinateWeight_right_mul_frobeniusSq (e : ι ≃ κ) (X : Matrix μ ι ℂ) :
    frobeniusSq (X * (finiteCoordinateWeight e.toEmbedding).transpose) = frobeniusSq X := by
  have h : (finiteCoordinateWeight e.toEmbedding * X.transpose).transpose =
      X * (finiteCoordinateWeight e.toEmbedding).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← h, frobeniusSq_transpose, finiteCoordinateWeight_mul_frobeniusSq e X.transpose,
    frobeniusSq_transpose]

end Rectangular

end Parcet.Analysis
