import Parcet.Recovery.GeneratorMoments

/-!
# Finite Schatten-four geometry

The fourth root of the previously defined matrix fourth moment is a genuine
norm on rectangular complex matrices.  The proofs below use the real trace
formula, entrywise Cauchy--Schwarz and the existing Frobenius norm.  No norm
axiom or operator interpolation statement is assumed.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- The finite Schatten-four norm, defined by two real square roots. -/
def schattenFour (X : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (Real.sqrt (fourthMoment X))

theorem schattenFour_nonneg (X : Matrix ι κ ℂ) : 0 ≤ schattenFour X :=
  Real.sqrt_nonneg _

theorem schattenFour_sq (X : Matrix ι κ ℂ) :
    schattenFour X ^ 2 = Real.sqrt (fourthMoment X) := by
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

theorem schattenFour_pow_four (X : Matrix ι κ ℂ) :
    schattenFour X ^ 4 = fourthMoment X := by
  calc
    schattenFour X ^ 4 = (schattenFour X ^ 2) ^ 2 := by ring
    _ = fourthMoment X := by
      rw [schattenFour_sq, Real.sq_sqrt (fourthMoment_nonneg X)]

theorem fourthMoment_eq_zero_iff (X : Matrix ι κ ℂ) :
    fourthMoment X = 0 ↔ X = 0 := by
  rw [fourthMoment_eq_frobeniusSq, frobeniusSq_eq_zero_iff]
  constructor
  · intro h
    apply (frobeniusSq_eq_zero_iff X).1
    rw [frobeniusSq_eq_trace, ← rowGram, h]
    simp
  · intro h
    simp [h, rowGram]

@[simp] theorem schattenFour_eq_zero_iff (X : Matrix ι κ ℂ) :
    schattenFour X = 0 ↔ X = 0 := by
  rw [schattenFour, Real.sqrt_eq_zero (Real.sqrt_nonneg _),
    Real.sqrt_eq_zero (fourthMoment_nonneg X), fourthMoment_eq_zero_iff]

@[simp] theorem schattenFour_zero : schattenFour (0 : Matrix ι κ ℂ) = 0 :=
  (schattenFour_eq_zero_iff _).2 rfl

@[simp] theorem schattenFour_conjTranspose (X : Matrix ι κ ℂ) :
    schattenFour X.conjTranspose = schattenFour X := by
  simp only [schattenFour, fourthMoment_conjTranspose]

theorem frobeniusSq_smul (c : ℂ) (X : Matrix ι κ ℂ) :
    frobeniusSq (c • X) = Complex.normSq c * frobeniusSq X := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Finset.mul_sum]

omit [Fintype ι] in
theorem rowGram_smul (c : ℂ) (X : Matrix ι κ ℂ) :
    rowGram (c • X) = (c * star c) • rowGram X := by
  simp only [rowGram, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm c (star c)]

theorem fourthMoment_smul (c : ℂ) (X : Matrix ι κ ℂ) :
    fourthMoment (c • X) = ‖c‖ ^ 4 * fourthMoment X := by
  rw [fourthMoment_eq_frobeniusSq, rowGram_smul, frobeniusSq_smul]
  rw [Complex.normSq_mul]
  simp only [← Complex.sq_norm, norm_star, ← fourthMoment_eq_frobeniusSq]
  ring

@[simp] theorem schattenFour_smul (c : ℂ) (X : Matrix ι κ ℂ) :
    schattenFour (c • X) = ‖c‖ * schattenFour X := by
  rw [schattenFour, fourthMoment_smul,
    Real.sqrt_mul (pow_nonneg (norm_nonneg c) 4)]
  have hfour : Real.sqrt (‖c‖ ^ 4) = ‖c‖ ^ 2 := by
    rw [show ‖c‖ ^ 4 = (‖c‖ ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg ‖c‖)
  rw [hfour, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
  rfl

/-- Entrywise Hilbert--Schmidt Cauchy--Schwarz, with real trace. -/
theorem trace_mul_conjTranspose_re_le (X Y : Matrix ι κ ℂ) :
    (Matrix.trace (X * Y.conjTranspose)).re ≤
      Real.sqrt (frobeniusSq X) * Real.sqrt (frobeniusSq Y) := by
  classical
  calc
    (Matrix.trace (X * Y.conjTranspose)).re =
        ∑ p : ι × κ, (X p.1 p.2 * star (Y p.1 p.2)).re := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    _ ≤ ∑ p : ι × κ, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [norm_mul, norm_star] using
        Complex.re_le_norm (X p.1 p.2 * star (Y p.1 p.2))
    _ ≤ Real.sqrt (frobeniusSq X) * Real.sqrt (frobeniusSq Y) := by
      simpa only [Complex.sq_norm, Fintype.sum_prod_type, frobeniusSq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun p : ι × κ => ‖X p.1 p.2‖) (fun p : ι × κ => ‖Y p.1 p.2‖)

/-- The mixed row energy is controlled by the two fourth moments. -/
theorem frobeniusSq_mul_conjTranspose_le_fourthMoment
    (X : Matrix ι κ ℂ) (Y : Matrix μ κ ℂ) :
    frobeniusSq (X * Y.conjTranspose) ≤
      Real.sqrt (fourthMoment X) * Real.sqrt (fourthMoment Y) := by
  rw [frobeniusSq_mul_conjTranspose]
  have h := trace_mul_conjTranspose_re_le
    (X.conjTranspose * X) (Y.conjTranspose * Y)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    frobeniusSq_conjTranspose_mul] using h

section Triangle

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem sqrt_frobeniusSq_eq_norm (X : Matrix ι κ ℂ) :
    Real.sqrt (frobeniusSq X) = ‖X‖ := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Complex.sq_norm]
  exact Real.sqrt_eq_rpow _

private theorem schattenFour_sq_eq_rowGram_norm (X : Matrix ι κ ℂ) :
    schattenFour X ^ 2 = ‖rowGram X‖ := by
  rw [schattenFour_sq, fourthMoment_eq_frobeniusSq, sqrt_frobeniusSq_eq_norm]

private theorem mixed_frobenius_norm_le (X : Matrix ι κ ℂ) (Y : Matrix μ κ ℂ) :
    ‖X * Y.conjTranspose‖ ≤ schattenFour X * schattenFour Y := by
  rw [← sqrt_frobeniusSq_eq_norm]
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (schattenFour_nonneg X) (schattenFour_nonneg Y)
  · rw [mul_pow, schattenFour_sq, schattenFour_sq]
    exact frobeniusSq_mul_conjTranspose_le_fourthMoment X Y

/-- The triangle inequality follows from the Frobenius norm of the expanded Gram. -/
theorem schattenFour_add_le (X Y : Matrix ι κ ℂ) :
    schattenFour (X + Y) ≤ schattenFour X + schattenFour Y := by
  have hexpand : rowGram (X + Y) =
      ((rowGram X + X * Y.conjTranspose) + Y * X.conjTranspose) + rowGram Y := by
    simp only [rowGram, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hsq : schattenFour (X + Y) ^ 2 ≤
      (schattenFour X + schattenFour Y) ^ 2 := by
    rw [schattenFour_sq_eq_rowGram_norm, hexpand]
    calc
      ‖((rowGram X + X * Y.conjTranspose) + Y * X.conjTranspose) + rowGram Y‖ ≤
          (‖rowGram X‖ + ‖X * Y.conjTranspose‖ + ‖Y * X.conjTranspose‖) +
            ‖rowGram Y‖ := by
        exact (norm_add_le _ _).trans (add_le_add_right
          ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
      _ ≤ (schattenFour X ^ 2 + schattenFour X * schattenFour Y +
          schattenFour Y * schattenFour X) + schattenFour Y ^ 2 := by
        rw [← schattenFour_sq_eq_rowGram_norm, ← schattenFour_sq_eq_rowGram_norm]
        gcongr
        · exact mixed_frobenius_norm_le X Y
        · exact mixed_frobenius_norm_le Y X
      _ = (schattenFour X + schattenFour Y) ^ 2 := by ring
  exact (sq_le_sq₀ (schattenFour_nonneg (X + Y))
    (add_nonneg (schattenFour_nonneg X) (schattenFour_nonneg Y))).1 hsq

end Triangle

end Parcet.Recovery
