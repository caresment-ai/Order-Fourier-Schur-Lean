import Parcet.Analysis.RegularizedGramScalar

/-! # Polynomial forms of the regularized inverse-family moments -/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

theorem regularized_source_row_moment_expand (U : A) (δ : ℝ) :
    U * regularizedGram U δ * star U =
      (U * star U) ^ 2 + (δ : ℂ) • (U * star U) := by
  rw [regularizedGram_eq_complex_smul]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, pow_two, mul_assoc]

theorem regularized_source_col_moment_expand (U : A) (δ : ℝ) :
    (regularizedGram U δ) ^ 2 =
      ((star U * U) ^ 2 + (δ : ℂ) • (star U * U)) +
        (δ : ℂ) • (star U * U) + ((δ : ℂ) * (δ : ℂ)) • (1 : A) := by
  rw [regularizedGram_eq_complex_smul]
  simp only [pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_smul]
  abel

end Parcet.Analysis
