import Parcet.Analysis.QuarterSourceFactorization

/-! # The regularized Gram with complex scalar notation -/

noncomputable section

namespace Parcet.Analysis

theorem regularizedGram_eq_complex_smul {A : Type*} [CStarAlgebra A] (X : A) (δ : ℝ) :
    regularizedGram X δ = star X * X + (δ : ℂ) • 1 := by
  rw [regularizedGram, Algebra.algebraMap_eq_smul_one,
    ← IsScalarTower.algebraMap_smul ℂ δ (1 : A)]
  exact add_comm _ _

end Parcet.Analysis
