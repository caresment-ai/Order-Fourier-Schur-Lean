import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exact finite fourth moments under unilateral localization

The fourth moment is the sum of squared absolute values of the row Gram
matrix. This is an explicit finite-matrix quantity, independent of any
choice among Mathlib's matrix norm instances. Row localization satisfies
an exact weighted identity. The links with Schatten norms and tracial L⁴
are developed in the modules that use these identities.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The row Gram matrix of a rectangular complex matrix. -/
def rowGram (X : Matrix ι κ ℂ) : Matrix ι ι ℂ := X * X.conjTranspose

/-- The finite fourth moment, expressed without an ambient matrix norm instance. -/
def fourthMoment (X : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (rowGram X i j)

/-- Multiply row `i` by the real factor `d i`. -/
def rowScale (d : ι → ℝ) (X : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j => (d i : ℂ) * X i j

theorem fourthMoment_nonneg (X : Matrix ι κ ℂ) : 0 ≤ fourthMoment X := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (rowGram X i j)

omit [Fintype ι] in
theorem rowGram_conjTranspose (X : Matrix ι κ ℂ) :
    (rowGram X).conjTranspose = rowGram X := by
  simp only [rowGram, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The entry formula is exactly the real trace of `(X X*)²`. -/
theorem fourthMoment_eq_trace (X : Matrix ι κ ℂ) :
    fourthMoment X = (Matrix.trace (rowGram X * rowGram X)).re := by
  calc
    fourthMoment X =
        (Matrix.trace (rowGram X * (rowGram X).conjTranspose)).re := by
      simp [fourthMoment, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
    _ = (Matrix.trace (rowGram X * rowGram X)).re := by
      rw [rowGram_conjTranspose]

omit [Fintype ι] in
/-- Real row scaling acts on both sides of the Gram matrix. -/
theorem rowGram_rowScale (d : ι → ℝ) (X : Matrix ι κ ℂ) (i j : ι) :
    rowGram (rowScale d X) i j =
      (d i : ℂ) * (d j : ℂ) * rowGram X i j := by
  classical
  simp only [rowGram, rowScale, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype ι] in
/-- Squared Gram entries acquire exactly the two squared row weights. -/
theorem normSq_rowGram_rowScale (d : ι → ℝ) (X : Matrix ι κ ℂ) (i j : ι) :
    Complex.normSq (rowGram (rowScale d X) i j) =
      d i ^ 2 * d j ^ 2 * Complex.normSq (rowGram X i j) := by
  rw [rowGram_rowScale]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- Exact fourth-moment identity; no intermediate Hölder estimate is used. -/
theorem fourthMoment_rowScale (d : ι → ℝ) (X : Matrix ι κ ℂ) :
    fourthMoment (rowScale d X) =
      ∑ i, ∑ j, d i ^ 2 * d j ^ 2 * Complex.normSq (rowGram X i j) := by
  unfold fourthMoment
  simp only [normSq_rowGram_rowScale]

/-- Nonnegative scalar weights define the localized energy of the Gram matrix. -/
def weightedGramEnergy (φ : ι → ℝ) (X : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, φ i * φ j * Complex.normSq (rowGram X i j)

theorem weightedGramEnergy_nonneg (φ : ι → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    (X : Matrix ι κ ℂ) : 0 ≤ weightedGramEnergy φ X := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hφ i) (hφ j)) (Complex.normSq_nonneg _)

/-- Localization by square roots of the weights has exactly the weighted energy. -/
theorem fourthMoment_sqrt_rowScale (φ : ι → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    (X : Matrix ι κ ℂ) :
    fourthMoment (rowScale (fun i => Real.sqrt (φ i)) X) =
      weightedGramEnergy φ X := by
  rw [fourthMoment_rowScale]
  simp only [Real.sq_sqrt (hφ _), weightedGramEnergy]

/-- The elementary upper bound on the weights yields the corresponding moment bound. -/
theorem weightedGramEnergy_le (φ : ι → ℝ) (X : Matrix ι κ ℂ) {C : ℝ}
    (hC : ∀ i j, φ i * φ j ≤ C) :
    weightedGramEnergy φ X ≤ C * fourthMoment X := by
  classical
  unfold weightedGramEnergy fourthMoment
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hC i j) (Complex.normSq_nonneg _)

/-- Likewise, a lower bound on the pair weights gives a lower fourth-moment bound. -/
theorem weightedGramEnergy_ge (φ : ι → ℝ) (X : Matrix ι κ ℂ) {c : ℝ}
    (hc : ∀ i j, c ≤ φ i * φ j) :
    c * fourthMoment X ≤ weightedGramEnergy φ X := by
  classical
  unfold weightedGramEnergy fourthMoment
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hc i j) (Complex.normSq_nonneg _)

end Parcet.Recovery
