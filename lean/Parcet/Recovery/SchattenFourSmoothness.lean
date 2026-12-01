import Parcet.Recovery.SchattenFourClarkson
import Parcet.Recovery.SchattenFourSpace

/-! # Dimension-free quadratic smoothness of finite Schatten four -/

noncomputable section

namespace Parcet.Recovery

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem smoothness_sqrt_frobeniusSq (X : Matrix ι κ ℂ) :
    Real.sqrt (frobeniusSq X) = ‖X‖ := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Complex.sq_norm]
  exact Real.sqrt_eq_rpow _

theorem frobeniusSq_add_le_sqrt (X Y : Matrix ι κ ℂ) :
    frobeniusSq (X + Y) ≤
      (Real.sqrt (frobeniusSq X) + Real.sqrt (frobeniusSq Y)) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (X + Y)) (norm_add_le X Y) 2
  simpa only [← smoothness_sqrt_frobeniusSq,
    Real.sq_sqrt (frobeniusSq_nonneg (X + Y))] using h

end Frobenius

theorem schattenFour_smoothness_pow_four (X Y : Matrix ι κ ℂ) :
    schattenFour (X + Y) ^ 4 + schattenFour (X - Y) ^ 4 ≤
      2 * schattenFour X ^ 4 + 12 * schattenFour X ^ 2 * schattenFour Y ^ 2 +
        2 * schattenFour Y ^ 4 := by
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
  have h1 := frobeniusSq_add_le_sqrt (rowGram X) (rowGram Y)
  have h2 := frobeniusSq_add_le_two (X * Y.conjTranspose) (Y * X.conjTranspose)
  have h3 := frobeniusSq_mul_conjTranspose_le_fourthMoment X Y
  have h4 := frobeniusSq_mul_conjTranspose_le_fourthMoment Y X
  rw [schattenFour_pow_four, schattenFour_pow_four, schattenFour_pow_four,
    schattenFour_pow_four, schattenFour_sq, schattenFour_sq]
  change frobeniusSq (rowGram X + rowGram Y) ≤
    (Real.sqrt (fourthMoment X) + Real.sqrt (fourthMoment Y)) ^ 2 at h1
  have hx := Real.sq_sqrt (fourthMoment_nonneg X)
  have hy := Real.sq_sqrt (fourthMoment_nonneg Y)
  nlinarith

private theorem real_add_pow_four_le (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (a + b)) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

theorem schattenFour_quadratic_smoothness (X Y : Matrix ι κ ℂ)
    (hX : schattenFour X ≤ 1) (hY : schattenFour Y ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    schattenFour (X + (t : ℂ) • Y) + schattenFour (X - (t : ℂ) • Y) ≤
      2 + 4 * t ^ 2 := by
  have hty : schattenFour ((t : ℂ) • Y) ≤ t := by
    rw [schattenFour_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hY ht
  have hp := schattenFour_smoothness_pow_four X ((t : ℂ) • Y)
  have hbound : schattenFour (X + (t : ℂ) • Y) ^ 4 +
      schattenFour (X - (t : ℂ) • Y) ^ 4 ≤ 2 + 12 * t ^ 2 + 2 * t ^ 4 := by
    calc
      _ ≤ 2 * schattenFour X ^ 4 +
          12 * schattenFour X ^ 2 * schattenFour ((t : ℂ) • Y) ^ 2 +
          2 * schattenFour ((t : ℂ) • Y) ^ 4 := hp
      _ ≤ 2 * (1 : ℝ) ^ 4 + 12 * 1 ^ 2 * t ^ 2 + 2 * t ^ 4 := by
        gcongr <;> exact schattenFour_nonneg _
      _ = _ := by ring
  have hsum := real_add_pow_four_le
    (schattenFour (X + (t : ℂ) • Y)) (schattenFour (X - (t : ℂ) • Y))
  apply (pow_le_pow_iff_left₀ (add_nonneg (schattenFour_nonneg _)
    (schattenFour_nonneg _)) (by positivity : 0 ≤ 2 + 4 * t ^ 2)
      (by norm_num : 4 ≠ 0)).mp
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg (t ^ 4)]

theorem schattenFourSpace_quadratic_smoothness (X Y : SchattenFourSpace ι κ)
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖X + (t : ℂ) • Y‖ + ‖X - (t : ℂ) • Y‖ ≤ 2 + 4 * t ^ 2 :=
  schattenFour_quadratic_smoothness (schattenFourSpaceLinearEquiv X)
    (schattenFourSpaceLinearEquiv Y) hX hY t ht

end Parcet.Recovery
