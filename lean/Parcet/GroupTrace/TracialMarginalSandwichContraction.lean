import Parcet.GroupTrace.TracialMarginalFactorizationBoundary
import Parcet.GroupTrace.TracialSandwichPositiveTests
import Parcet.GroupTrace.TracialSandwichMatrixAction
import Parcet.Analysis.FixedSourceRelativeFourthBound

/-!
# Tracial marginal normalization in the completed sandwich unit ball

The concrete trace endpoint and independently regularized interpolation
give the uniform bound for every positive scalar test. The established
positive-test reduction then places the inclusion of the normalized
bounded operator in the actual completed sandwich unit ball.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance tracialMarginalSandwichContractionOperatorRealSMul : SMul ℝ (MatrixOperator G ι) :=
  ContinuousLinearMap.instSMul
local instance tracialMarginalSandwichContractionRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance tracialMarginalSandwichContractionRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _
local instance tracialMarginalSandwichContractionRangeOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) := StarOrderedRing.toIsOrderedAddMonoid

theorem represented_fixedSourceRelativeFourthBound
    (La LA LB Lb X : matrixActionRange (G := G) (ι := ι))
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ z : ℂ, z.re = 1 → ∀ Y : matrixActionRange (G := G) (ι := ι),
      ‖representedTrace (relativeWeightFamily La LA LB Lb z
        (quarterSourceFamily X (CFC.log (regularizedGram X δ)) z) * Y)‖ ≤ ‖Y‖ * C) :
    representedTracialFourthRoot (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) X) ≤
      C ^ (1 / 4 : ℝ) := by
  have h := fixedSourceRelativeFourthBound (representedTraceCLM (G := G) (ι := ι))
    (representedTraceCLM_positive (G := G) (ι := ι))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι))
    La LA LB Lb X ha hA hB hb δ hδ C hC htrace
  simpa only [representedTracialFourthRoot, representedTracialFourthPower, pow_two,
    representedTraceCLM_apply] using h

omit [DecidableEq G] in
theorem represented_relativeWeight_scalar_quarter
    (X : matrixActionRange (G := G) (ι := ι)) {a M N b : Matrix ι ι ℂ}
    (ha : a.PosDef) (hM : M.PosDef) (hN : N.PosDef) (hb : b.PosDef) :
    relativeWeightFamily (A := matrixActionRange (G := G) (ι := ι))
      (representedScalarMatrix (CFC.log a)) (representedScalarMatrix (CFC.log M))
      (representedScalarMatrix (CFC.log N)) (representedScalarMatrix (CFC.log b)) (1 / 4 : ℂ) X =
        representedScalarSandwich a b (representedScalarSandwich M⁻¹ N⁻¹ X) := by
  have hpos {S : Matrix ι ι ℂ} (hS : S.PosDef) :
      scaledExpFamily (CFC.log S) 4 (1 / 4 : ℂ) = S := by
    norm_num [scaledExpFamily, positiveMatrix_exp_log hS]
  have hneg {S : Matrix ι ι ℂ} (hS : S.PosDef) :
      scaledExpFamily (CFC.log S) (-4) (1 / 4 : ℂ) = S⁻¹ := by
    norm_num [scaledExpFamily, positiveMatrix_exp_neg_log hS]
  rw [represented_relativeWeightFamily_eq_scalarSandwich,
    hpos ha, hneg hM, hneg hN, hpos hb, representedScalarSandwich_comp]

theorem represented_partialTrace_normalized_fourthRoot_bound
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    {M N : Matrix ι ι ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (hMl : M ^ 8 = representedScalarPartialTrace ((X * star X + (δ : ℂ) • 1) ^ 2))
    (hNr : N ^ 8 = representedScalarPartialTrace ((star X * X + (δ : ℂ) • 1) ^ 2))
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef) :
    representedTracialFourthRoot (representedScalarSandwich a b (representedScalarSandwich M⁻¹ N⁻¹ X)) ≤
      schattenEight a * schattenEight b := by
  have hC : 0 ≤ schattenEight a ^ 4 * schattenEight b ^ 4 :=
    mul_nonneg (pow_nonneg (schattenEight_nonneg a) 4) (pow_nonneg (schattenEight_nonneg b) 4)
  have hout := represented_fixedSourceRelativeFourthBound (G := G) (ι := ι)
    (representedScalarMatrix (CFC.log a)) (representedScalarMatrix (CFC.log M))
    (representedScalarMatrix (CFC.log N)) (representedScalarMatrix (CFC.log b)) X
    (representedScalarMatrix_selfAdjoint (G := G) _ (finiteMatrixLog_selfAdjoint a))
    (representedScalarMatrix_selfAdjoint (G := G) _ (finiteMatrixLog_selfAdjoint M))
    (representedScalarMatrix_selfAdjoint (G := G) _ (finiteMatrixLog_selfAdjoint N))
    (representedScalarMatrix_selfAdjoint (G := G) _ (finiteMatrixLog_selfAdjoint b))
    δ hδ (schattenEight a ^ 4 * schattenEight b ^ 4) hC
    (fun z hz Y => represented_relativeWeight_partialTrace_endpoint (G := G) (ι := ι)
      X hδ ha hM hN hb hMl hNr z hz Y)
  have hroot : (schattenEight a ^ 4 * schattenEight b ^ 4) ^ (1 / 4 : ℝ) =
      schattenEight a * schattenEight b := by
    rw [quarter_rpow_eq_fourth_root _ hC, ← mul_pow,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (schattenEight_nonneg a) (schattenEight_nonneg b))]
  rwa [represented_relativeWeight_scalar_quarter X ha hM hN hb, hroot] at hout

theorem representedTracialL4SandwichNorm_normalized_marginals_le
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ)
    {M N : Matrix ι ι ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (hMl : M ^ 8 = representedScalarPartialTrace ((X * star X + (δ : ℂ) • 1) ^ 2))
    (hNr : N ^ 8 = representedScalarPartialTrace ((star X * X + (δ : ℂ) • 1) ^ 2)) :
    representedTracialL4SandwichNorm
      (representedTracialL4Inclusion (representedScalarSandwich M⁻¹ N⁻¹ X)) ≤ 1 := by
  apply representedTracialL4SandwichNorm_le_of_posDef _ 1 zero_le_one
  intro a b ha hb
  rw [representedTracialL4ScalarSandwich_inclusion, representedTracialL4Inclusion_norm, one_mul]
  exact represented_partialTrace_normalized_fourthRoot_bound X hδ hM hN hMl hNr a b ha hb

end Parcet.GroupTrace
