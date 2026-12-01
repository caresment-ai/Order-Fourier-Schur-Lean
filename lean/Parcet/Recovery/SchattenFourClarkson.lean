import Parcet.Recovery.SchattenFour

/-!
# A dimension-free Clarkson inequality for finite Schatten-four matrices

The proof uses the parallelogram identity for the entrywise squared norm
of the two Gram matrices. No infinite-dimensional ideal identification is
used here.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frobeniusSq_parallelogram (X Y : Matrix ι κ ℂ) :
    frobeniusSq (X + Y) + frobeniusSq (X - Y) =
      2 * (frobeniusSq X + frobeniusSq Y) := by
  simp only [frobeniusSq, Matrix.add_apply, Matrix.sub_apply]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem frobeniusSq_add_le_two (X Y : Matrix ι κ ℂ) :
    frobeniusSq (X + Y) ≤ 2 * (frobeniusSq X + frobeniusSq Y) := by
  have h := frobeniusSq_parallelogram X Y
  have hnonneg := frobeniusSq_nonneg (X - Y)
  linarith

theorem fourthMoment_clarkson (X Y : Matrix ι κ ℂ) :
    fourthMoment (X + Y) + fourthMoment (X - Y) ≤
      8 * (fourthMoment X + fourthMoment Y) := by
  have hadd : rowGram (X + Y) = (rowGram X + rowGram Y) +
      (X * Y.conjTranspose + Y * X.conjTranspose) := by
    simp only [rowGram, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hsub : rowGram (X - Y) = (rowGram X + rowGram Y) -
      (X * Y.conjTranspose + Y * X.conjTranspose) := by
    simp only [rowGram, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hid : fourthMoment (X + Y) + fourthMoment (X - Y) =
      2 * (frobeniusSq (rowGram X + rowGram Y) +
        frobeniusSq (X * Y.conjTranspose + Y * X.conjTranspose)) := by
    rw [fourthMoment_eq_frobeniusSq, fourthMoment_eq_frobeniusSq,
      hadd, hsub, frobeniusSq_parallelogram]
  have h1 := frobeniusSq_add_le_two (rowGram X) (rowGram Y)
  have h2 := frobeniusSq_add_le_two (X * Y.conjTranspose) (Y * X.conjTranspose)
  have h3 := frobeniusSq_mul_conjTranspose_le_fourthMoment X Y
  have h4 := frobeniusSq_mul_conjTranspose_le_fourthMoment Y X
  have hx := Real.sq_sqrt (fourthMoment_nonneg X)
  have hy := Real.sq_sqrt (fourthMoment_nonneg Y)
  have hxy := sq_nonneg (Real.sqrt (fourthMoment X) - Real.sqrt (fourthMoment Y))
  change frobeniusSq (rowGram X + rowGram Y) ≤
    2 * (fourthMoment X + fourthMoment Y) at h1
  nlinarith

/-- Clarkson's p=4 inequality, with constants independent of the index types. -/
theorem schattenFour_clarkson (X Y : Matrix ι κ ℂ) :
    schattenFour (X + Y) ^ 4 + schattenFour (X - Y) ^ 4 ≤
      8 * (schattenFour X ^ 4 + schattenFour Y ^ 4) := by
  simpa only [schattenFour_pow_four] using fourthMoment_clarkson X Y

end Parcet.Recovery
