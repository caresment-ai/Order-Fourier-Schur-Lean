import Parcet.GroupTrace.TracialCalderonInverseBound
import Parcet.GroupTrace.TracialFourthOptimizedWeights
import Parcet.Analysis.FourthRegularizationLimit

/-!
# Removing the optimization error in the inverse interpolation inequality

The positive weights and both scalar marginals come from the proved
finite-dimensional optimization. Their fixed trace error tends to zero.
The only remaining endpoint interface is the explicit uniform bound
criterion for the actual L1 inclusion, instantiated separately.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] rectangularTraceFactorRangeCStar rectangularTraceFactorRangeSemigroup
  rectangularTraceFactorRangeStarMul rectangularTraceFactorOrder rectangularTraceFactorStarOrder
  rectangularTraceFactorScalarOrder rectangularTraceFactorScalarStarOrder
  rectangularTraceFactorOperatorRealSMul
attribute [local instance] tracialCalderonInverseRangeRing tracialCalderonInverseRangeGroup
  tracialCalderonInverseRangeSeminormed tracialCalderonInverseRangeNorm
  tracialCalderonInverseRangeAlgebra tracialCalderonInverseRangeModule tracialCalderonInverseRangeSpace

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

local instance tracialCalderonOptimizedGroupDecidable : DecidableEq G := Classical.decEq G
local instance tracialCalderonOptimizedCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule

/-- The true optimized weights give the independent quotient bound with
an explicit error, fixed at the given matrix level. -/
theorem represented_calderonCoreNorm_regularized_bound [Nonempty ι]
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (hendpoint : ∀ (F : matrixActionRange (G := G) (ι := ι)) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
        ‖representedL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (X : matrixActionRange (G := G) (ι := ι)) (ε : ℝ) (hε : 0 < ε) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤
      (representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) ^ 4 +
          (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2) ^ (1 / 4 : ℝ) := by
  obtain ⟨a, b, lam, ha, hb, _, _, hlam, hrow, hcol, hcost⟩ :=
    exists_representedFourth_optimized_weights (G := G) (ι := ι) X ε hε
  have hrow' : representedScalarPartialTrace (G := G) (ι := ι)
      ((representedScalarSandwich (G := G) a b X *
        star (representedScalarSandwich (G := G) a b X)) ^ 2) ≤ (lam : ℂ) • a ^ 8 := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using hrow
  have hcol' : representedScalarPartialTrace (G := G) (ι := ι)
      ((star (representedScalarSandwich (G := G) a b X) *
        representedScalarSandwich (G := G) a b X) ^ 2) ≤ (lam : ℂ) • b ^ 8 := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using hcol
  have h := represented_calderonCoreNorm_le_of_marginals j hendpoint ha hb X
    (representedScalarSandwich (G := G) a b X)
    (representedScalarSandwich_eq_mul (G := G) a b X) hlam.le hrow' hcol'
  exact h.trans (Real.rpow_le_rpow hlam.le hcost (by norm_num))

/-- The independent Calderón core norm is at most the actual completed
sandwich norm, under the genuine L1 amplification norm criterion. Empty
matrix levels are included. -/
theorem represented_calderonCoreNorm_le_sandwich_of_amplifications
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (hendpoint : ∀ (F : matrixActionRange (G := G) (ι := ι)) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
        ‖representedL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (X : matrixActionRange (G := G) (ι := ι)) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤
      representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have hx : X = 0 := Subsingleton.elim _ _
    rw [hx, calderonCoreNorm_zero]
    exact representedTracialL4SandwichNorm_nonneg _
  | inr hι =>
    apply le_of_regularized_fourth_root_bound
      (K := ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 / 2)
      (representedTracialL4SandwichNorm_nonneg _)
    intro ε hε
    have h := represented_calderonCoreNorm_regularized_bound j hendpoint X ε hε
    have he : (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 =
        ε * (‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 / 2) := by ring
    exact h.trans_eq (congrArg (fun t : ℝ =>
      (representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) ^ 4 + t) ^ (1 / 4 : ℝ)) he)

attribute [local instance] tracialCalderonInverseFamilyGroup
  tracialCalderonInverseFamilySeminormed tracialCalderonInverseFamilyNorm

/-- The same inverse estimate displayed as the literal independently
constructed quotient norm. -/
theorem represented_calderonCore_le_sandwich_of_amplifications
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (hendpoint : ∀ (F : matrixActionRange (G := G) (ι := ι)) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
        ‖representedL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (X : matrixActionRange (G := G) (ι := ι)) :
    ‖calderonCore j ((1 / 4 : ℝ) : ℂ) X‖ ≤
      representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) := by
  change calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤ _
  exact represented_calderonCoreNorm_le_sandwich_of_amplifications j hendpoint X

end Parcet.GroupTrace
