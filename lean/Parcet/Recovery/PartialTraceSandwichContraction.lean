import Parcet.Recovery.PartialTraceFactorizationBoundary
import Parcet.Analysis.FixedSourceRelativeFourthBound

/-!
# Normalization by fourth-moment marginals contracts every scalar test

The fixed-source interpolation theorem is applied to the concrete trace
endpoint. Positive definite tests determine the full finite sandwich
norm, so the normalized input belongs to its unit ball.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

local instance partialTraceSandwichContractionSpectralOrder
    {n : Type*} [Fintype n] [DecidableEq n] : PartialOrder (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrder _

local instance partialTraceSandwichContractionStarOrderedRing
    {n : Type*} [Fintype n] [DecidableEq n] : StarOrderedRing (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrderedRing _

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι]

theorem matrix_relativeWeight_scalar_quarter
    (X : Matrix (A × ι) (A × ι) ℂ) {a M N b : Matrix ι ι ℂ}
    (ha : a.PosDef) (hM : M.PosDef) (hN : N.PosDef) (hb : b.PosDef) :
    relativeWeightFamily (scalarBlockLift (CFC.log a)) (scalarBlockLift (CFC.log M))
      (scalarBlockLift (CFC.log N)) (scalarBlockLift (CFC.log b)) (1 / 4 : ℂ) X =
        scalarBlockSandwich a b (scalarBlockSandwich M⁻¹ N⁻¹ X) := by
  have hpos {S : Matrix ι ι ℂ} (hS : S.PosDef) :
      scaledExpFamily (CFC.log S) 4 (1 / 4 : ℂ) = S := by
    norm_num [scaledExpFamily, positiveMatrix_exp_log hS]
  have hneg {S : Matrix ι ι ℂ} (hS : S.PosDef) :
      scaledExpFamily (CFC.log S) (-4) (1 / 4 : ℂ) = S⁻¹ := by
    norm_num [scaledExpFamily, positiveMatrix_exp_neg_log hS]
  simp only [relativeWeightFamily, scaledExpFamily_scalarBlockLift,
    hpos ha, hneg hM, hneg hN, hpos hb, scalarBlockSandwich_eq_lift_mul, Matrix.mul_assoc]

theorem matrix_partialTrace_normalized_schatten_bound
    (X : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ)
    {M N : Matrix ι ι ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (hMl : M ^ 8 = scalarPartialTrace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2))
    (hNr : N ^ 8 = scalarPartialTrace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2))
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef) :
    schattenFour (scalarBlockSandwich a b (scalarBlockSandwich M⁻¹ N⁻¹ X)) ≤
      schattenEight a * schattenEight b := by
  have hC : 0 ≤ schattenEight a ^ 4 * schattenEight b ^ 4 :=
    mul_nonneg (pow_nonneg (schattenEight_nonneg a) 4) (pow_nonneg (schattenEight_nonneg b) 4)
  have h := fixedSourceRelativeFourthBound (finiteMatrixTraceCLM (σ := A × ι))
    finiteMatrixTraceCLM_positive finiteMatrixTraceCLM_cauchy_schwarz
    (scalarBlockLift (CFC.log a)) (scalarBlockLift (CFC.log M))
    (scalarBlockLift (CFC.log N)) (scalarBlockLift (CFC.log b)) X
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint a))
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint M))
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint N))
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint b))
    δ hδ (schattenEight a ^ 4 * schattenEight b ^ 4) hC
    (fun z hz Y => matrix_relativeWeight_partialTrace_endpoint X hδ ha hM hN hb hMl hNr z hz Y)
  have hout : schattenFour
      (relativeWeightFamily (scalarBlockLift (CFC.log a)) (scalarBlockLift (CFC.log M))
        (scalarBlockLift (CFC.log N)) (scalarBlockLift (CFC.log b)) (1 / 4 : ℂ) X) ≤
      (schattenEight a ^ 4 * schattenEight b ^ 4) ^ (1 / 4 : ℝ) := by
    simpa only [pow_two, finiteMatrixTraceCLM_fourth_root] using h
  have hroot : (schattenEight a ^ 4 * schattenEight b ^ 4) ^ (1 / 4 : ℝ) =
      schattenEight a * schattenEight b := by
    rw [quarter_rpow_eq_fourth_root _ hC, ← mul_pow,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (schattenEight_nonneg a) (schattenEight_nonneg b))]
  rwa [matrix_relativeWeight_scalar_quarter X ha hM hN hb, hroot] at hout

theorem schattenFourSandwichNorm_normalized_marginals_le
    (X : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ)
    {M N : Matrix ι ι ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (hMl : M ^ 8 = scalarPartialTrace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2))
    (hNr : N ^ 8 = scalarPartialTrace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2)) :
    schattenFourSandwichNorm (scalarBlockSandwich M⁻¹ N⁻¹ X) ≤ 1 := by
  apply schattenFourSandwichNorm_le_of_posDef _ 1 zero_le_one
  intro a b ha hb
  simpa only [one_mul] using matrix_partialTrace_normalized_schatten_bound X hδ hM hN hMl hNr a b ha hb

end Parcet.Recovery
