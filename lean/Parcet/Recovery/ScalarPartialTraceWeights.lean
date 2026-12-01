import Parcet.Recovery.ScalarPartialTrace

/-!
# Eighth-root partial-trace weights of regularized Gram squares

The two weights are defined from concrete positive finite matrices for
every real regularization parameter. Their eighth powers and Schatten
eight moments are exact. Strict positivity requires a positive
regularization and a nonempty base, while the moment identities also
hold for empty indices.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix ComplexOrder

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι]

theorem regularizedRowGram_isHermitian
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    (X * X.conjTranspose + (δ : ℂ) • 1).IsHermitian := by
  change (X * X.conjTranspose + (δ : ℂ) • 1).conjTranspose = _
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

theorem regularizedRowGram_sq_posSemidef
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (X * X.conjTranspose + (δ : ℂ) • 1)
  simpa only [(regularizedRowGram_isHermitian X δ).eq, pow_two] using h

theorem regularizedColGram_sq_posSemidef
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    regularizedRowGram_sq_posSemidef X.conjTranspose δ

/-- The positive eighth root of the left fourth-moment marginal. -/
def partialTraceLeftEighthWeight (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    Matrix ι ι ℂ :=
  matrixPositiveEighthRoot (scalarPartialTrace_posSemidef
    (regularizedRowGram_sq_posSemidef X δ))

/-- The positive eighth root of the right fourth-moment marginal. -/
def partialTraceRightEighthWeight (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    Matrix ι ι ℂ :=
  matrixPositiveEighthRoot (scalarPartialTrace_posSemidef
    (regularizedColGram_sq_posSemidef X δ))

theorem partialTraceLeftEighthWeight_posSemidef
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    (partialTraceLeftEighthWeight X δ).PosSemidef :=
  matrixPositiveEighthRoot_posSemidef _

theorem partialTraceRightEighthWeight_posSemidef
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    (partialTraceRightEighthWeight X δ).PosSemidef :=
  matrixPositiveEighthRoot_posSemidef _

theorem partialTraceLeftEighthWeight_posDef [Nonempty A]
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (partialTraceLeftEighthWeight X δ).PosDef :=
  matrixPositiveEighthRoot_posDef (scalarPartialTrace_regularizedRowGram_sq_posDef X δ hδ)

theorem partialTraceRightEighthWeight_posDef [Nonempty A]
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (partialTraceRightEighthWeight X δ).PosDef :=
  matrixPositiveEighthRoot_posDef (scalarPartialTrace_regularizedColGram_sq_posDef X δ hδ)

theorem partialTraceLeftEighthWeight_pow_eight
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    partialTraceLeftEighthWeight X δ ^ 8 =
      scalarPartialTrace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2) :=
  matrixPositiveEighthRoot_pow_eight _

theorem partialTraceRightEighthWeight_pow_eight
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    partialTraceRightEighthWeight X δ ^ 8 =
      scalarPartialTrace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2) :=
  matrixPositiveEighthRoot_pow_eight _

theorem partialTraceLeftEighthWeight_schattenEight_pow_eight
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    schattenEight (partialTraceLeftEighthWeight X δ) ^ 8 =
      (Matrix.trace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2)).re := by
  rw [schattenEight_pow_eight_of_isHermitian _
    (partialTraceLeftEighthWeight_posSemidef X δ).isHermitian,
    partialTraceLeftEighthWeight_pow_eight, scalarPartialTrace_trace]

theorem partialTraceRightEighthWeight_schattenEight_pow_eight
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    schattenEight (partialTraceRightEighthWeight X δ) ^ 8 =
      (Matrix.trace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2)).re := by
  rw [schattenEight_pow_eight_of_isHermitian _
    (partialTraceRightEighthWeight_posSemidef X δ).isHermitian,
    partialTraceRightEighthWeight_pow_eight, scalarPartialTrace_trace]

theorem matrix_trace_add_real_smul_one_sq {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (δ : ℝ) :
    Matrix.trace ((H + (δ : ℂ) • 1) ^ 2) =
      Matrix.trace (H ^ 2) + 2 * (δ : ℂ) * Matrix.trace H +
        (δ : ℂ) ^ 2 * (Fintype.card n : ℂ) := by
  simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

theorem matrix_trace_regularizedRowGram_sq_eq_col
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    Matrix.trace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2) =
      Matrix.trace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2) := by
  rw [matrix_trace_add_real_smul_one_sq, matrix_trace_add_real_smul_one_sq]
  have h₂ : Matrix.trace ((X * X.conjTranspose) ^ 2) =
      Matrix.trace ((X.conjTranspose * X) ^ 2) := by
    simp only [pow_two, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  rw [h₂, Matrix.trace_mul_comm X X.conjTranspose]

theorem partialTraceEighthWeight_schattenEight_eq
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    schattenEight (partialTraceLeftEighthWeight X δ) =
      schattenEight (partialTraceRightEighthWeight X δ) := by
  apply (pow_left_inj₀ (schattenEight_nonneg _) (schattenEight_nonneg _)
    (by decide : (8 : ℕ) ≠ 0)).mp
  rw [partialTraceLeftEighthWeight_schattenEight_pow_eight,
    partialTraceRightEighthWeight_schattenEight_pow_eight,
    matrix_trace_regularizedRowGram_sq_eq_col]

theorem partialTraceEighthWeight_normProduct_pow_four
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    (schattenEight (partialTraceLeftEighthWeight X δ) *
        schattenEight (partialTraceRightEighthWeight X δ)) ^ 4 =
      (Matrix.trace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2)).re := by
  rw [← partialTraceEighthWeight_schattenEight_eq X δ, ← pow_two, ← pow_mul]
  exact partialTraceLeftEighthWeight_schattenEight_pow_eight X δ

/-- The product of both scalar weight norms is a scalar fourth root of
the full regularized fourth moment. No continuity of matrix roots is
used in this identity. -/
theorem partialTraceEighthWeight_normProduct
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    schattenEight (partialTraceLeftEighthWeight X δ) *
        schattenEight (partialTraceRightEighthWeight X δ) =
      Real.sqrt (Real.sqrt
        (Matrix.trace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2)).re) := by
  rw [← partialTraceEighthWeight_normProduct_pow_four X δ]
  have hp := mul_nonneg (schattenEight_nonneg (partialTraceLeftEighthWeight X δ))
    (schattenEight_nonneg (partialTraceRightEighthWeight X δ))
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hp]

theorem partialTraceEighthWeight_normProduct_zero
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenEight (partialTraceLeftEighthWeight X 0) *
        schattenEight (partialTraceRightEighthWeight X 0) = schattenFour X := by
  rw [partialTraceEighthWeight_normProduct, schattenFour, fourthMoment_eq_trace]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, pow_two, rowGram]

theorem partialTraceEighthWeight_normProduct_continuous
    (X : Matrix (A × ι) (A × ι) ℂ) :
    Continuous (fun δ : ℝ => schattenEight (partialTraceLeftEighthWeight X δ) *
      schattenEight (partialTraceRightEighthWeight X δ)) := by
  simp_rw [partialTraceEighthWeight_normProduct, matrix_trace_add_real_smul_one_sq]
  fun_prop

theorem partialTraceEighthWeight_normProduct_tendsto
    (X : Matrix (A × ι) (A × ι) ℂ) :
    Filter.Tendsto (fun δ : ℝ => schattenEight (partialTraceLeftEighthWeight X δ) *
        schattenEight (partialTraceRightEighthWeight X δ))
      (nhds 0) (nhds (schattenFour X)) := by
  simpa only [partialTraceEighthWeight_normProduct_zero] using
    (partialTraceEighthWeight_normProduct_continuous X).continuousAt.tendsto (x := 0)

end Parcet.Recovery
