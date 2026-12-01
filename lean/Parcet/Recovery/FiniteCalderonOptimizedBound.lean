import Parcet.Recovery.FiniteCalderonInverseBound
import Parcet.Recovery.FiniteFourthOptimizedWeights
import Parcet.Analysis.FourthRegularizationLimit

/-!
# Removing the optimization error in the inverse interpolation inequality

The positive weights and both scalar marginals come from the proved
finite-dimensional optimization. Their fixed trace error tends to zero.
The only remaining endpoint interface is the explicit uniform bound
criterion for the actual L1 inclusion, instantiated separately.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] finiteCalderonInverseOrder finiteCalderonInverseStarOrder

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- The true optimized weights give the independent quotient bound with
an explicit error, fixed at the given matrix level. -/
theorem finite_calderonCoreNorm_regularized_bound [Nonempty ι]
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (hendpoint : ∀ (F : Matrix (A × ι) (A × ι) ℂ) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : Matrix (A × Fin k) (A × Fin k) ℂ,
        ‖finiteL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (X : Matrix (A × ι) (A × ι) ℂ) (ε : ℝ) (hε : 0 < ε) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤
      (schattenFourSandwichNorm X ^ 4 +
          (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2) ^ (1 / 4 : ℝ) := by
  obtain ⟨a, b, lam, ha, hb, _, _, hlam, hrow, hcol, hcost⟩ :=
    exists_finiteFourth_optimized_weights (A := A) (ι := ι) X ε hε
  have hrow' : scalarPartialTrace (A := A)
      ((scalarBlockSandwich (A := A) a b X *
        star (scalarBlockSandwich (A := A) a b X)) ^ 2) ≤ (lam : ℂ) • a ^ 8 := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using hrow
  have hcol' : scalarPartialTrace (A := A)
      ((star (scalarBlockSandwich (A := A) a b X) *
        scalarBlockSandwich (A := A) a b X) ^ 2) ≤ (lam : ℂ) • b ^ 8 := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using hcol
  have h := finite_calderonCoreNorm_le_of_marginals j hendpoint ha hb X
    (scalarBlockSandwich (A := A) a b X)
    (scalarBlockSandwich_eq_lift_mul (A := A) a b X) hlam.le hrow' hcol'
  exact h.trans (Real.rpow_le_rpow hlam.le hcost (by norm_num))

/-- The independent Calderón core norm is at most the actual completed
sandwich norm, under the genuine L1 amplification norm criterion. Empty
matrix levels are included. -/
theorem finite_calderonCoreNorm_le_sandwich_of_amplifications
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (hendpoint : ∀ (F : Matrix (A × ι) (A × ι) ℂ) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : Matrix (A × Fin k) (A × Fin k) ℂ,
        ‖finiteL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤
      schattenFourSandwichNorm X := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have hx : X = 0 := Subsingleton.elim _ _
    rw [hx, calderonCoreNorm_zero]
    exact schattenFourSandwichNorm_nonneg _
  | inr hι =>
    apply le_of_regularized_fourth_root_bound
      (K := ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 / 2)
      (schattenFourSandwichNorm_nonneg _)
    intro ε hε
    have h := finite_calderonCoreNorm_regularized_bound j hendpoint X ε hε
    have he : (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 =
        ε * (‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 / 2) := by ring
    exact h.trans_eq (congrArg (fun t : ℝ =>
      (schattenFourSandwichNorm X ^ 4 + t) ^ (1 / 4 : ℝ)) he)

attribute [local instance] finiteCalderonInverseFamilyGroup
  finiteCalderonInverseFamilySeminormed finiteCalderonInverseFamilyNorm

/-- The same inverse estimate displayed as the literal independently
constructed quotient norm. -/
theorem finite_calderonCore_le_sandwich_of_amplifications
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (hendpoint : ∀ (F : Matrix (A × ι) (A × ι) ℂ) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : Matrix (A × Fin k) (A × Fin k) ℂ,
        ‖finiteL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    ‖calderonCore j ((1 / 4 : ℝ) : ℂ) X‖ ≤
      schattenFourSandwichNorm X := by
  change calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤ _
  exact finite_calderonCoreNorm_le_sandwich_of_amplifications j hendpoint X

end Parcet.Recovery
