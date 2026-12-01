import Parcet.Recovery.BlockRelativeInterpolation
import Parcet.Recovery.PinchedSchattenWeights
import Parcet.Analysis.PositiveMatrixLogPowers

/-!
# Relative S4 contraction for actual positive matrix weights

The logarithmic interpolation theorem is specialized to positive definite
matrices. All four boundary exponentials become literal fourth powers or
their inverses, and the value at one quarter becomes the relative
sandwich by the original weights. Only algebraic column and row Gram
identities remain as hypotheses of the general weighted statement.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Parcet.Analysis
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

local instance positiveBlockRelativeSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance positiveBlockRelativeStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

theorem positiveBlock_log_diagonal {A₁ : Matrix i i ℂ} {A₂ : Matrix j j ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) :
    CFC.log (Matrix.fromBlocks A₁ 0 0 A₂) =
      Matrix.fromBlocks (CFC.log A₁) 0 0 (CFC.log A₂) :=
  matrix_cfcLog_fromBlocks_diagonal A₁ A₂
    (positiveMatrix_selfAdjoint hA₁) (positiveMatrix_selfAdjoint hA₂)
    (positiveMatrix_real_spectrum_pos hA₁) (positiveMatrix_real_spectrum_pos hA₂)

theorem relativeLeftBoundaryWeight_log_eq
    {a A : Matrix (i ⊕ j) (i ⊕ j) ℂ} (ha : a.PosDef) (hA : A.PosDef) :
    relativeLeftBoundaryWeight (CFC.log a) (CFC.log A) = a ^ 4 * (A ^ 4)⁻¹ := by
  simp only [relativeLeftBoundaryWeight, scaledExpFamily, Complex.ofReal_ofNat,
    Complex.ofReal_neg, mul_one]
  rw [positiveMatrix_exp_four_log ha, positiveMatrix_exp_neg_four_log hA]

theorem relativeRightBoundaryWeight_log_eq
    {B b : Matrix (i ⊕ j) (i ⊕ j) ℂ} (hB : B.PosDef) (hb : b.PosDef) :
    relativeRightBoundaryWeight (CFC.log B) (CFC.log b) = (B ^ 4)⁻¹ * b ^ 4 := by
  simp only [relativeRightBoundaryWeight, scaledExpFamily, Complex.ofReal_ofNat,
    Complex.ofReal_neg, mul_one]
  rw [positiveMatrix_exp_neg_four_log hB, positiveMatrix_exp_four_log hb]

theorem relativeWeightFamily_log_quarter {n : Type*} [Fintype n] [DecidableEq n]
    {a A B b : Matrix n n ℂ}
    (ha : a.PosDef) (hA : A.PosDef) (hB : B.PosDef) (hb : b.PosDef)
    (F : Matrix n n ℂ) :
    relativeWeightFamily (CFC.log a) (CFC.log A) (CFC.log B) (CFC.log b)
        (1 / 4 : ℂ) F = a * A⁻¹ * F * B⁻¹ * b := by
  rw [relativeWeightFamily_quarter, positiveMatrix_exp_log ha,
    positiveMatrix_exp_neg_log hA, positiveMatrix_exp_neg_log hB,
    positiveMatrix_exp_log hb]

/-- A concrete relative sandwich contracts S4 on block diagonals whenever
its fourth-power boundary has normalized block columns and rows. -/
theorem positiveBlock_relative_schattenFour_le
    {a b : Matrix (i ⊕ j) (i ⊕ j) ℂ}
    {A₁ B₁ : Matrix i i ℂ} {A₂ B₂ : Matrix j j ℂ}
    (ha : a.PosDef) (hb : b.PosDef)
    (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef) (hA₂ : A₂.PosDef) (hB₂ : B₂.PosDef)
    (hV₁ : (a ^ 4 * (Matrix.fromBlocks A₁ 0 0 A₂ ^ 4)⁻¹).toCols₁.conjTranspose *
      (a ^ 4 * (Matrix.fromBlocks A₁ 0 0 A₂ ^ 4)⁻¹).toCols₁ = 1)
    (hW₁ : ((Matrix.fromBlocks B₁ 0 0 B₂ ^ 4)⁻¹ * b ^ 4).toRows₁ *
      ((Matrix.fromBlocks B₁ 0 0 B₂ ^ 4)⁻¹ * b ^ 4).toRows₁.conjTranspose = 1)
    (hV₂ : (a ^ 4 * (Matrix.fromBlocks A₁ 0 0 A₂ ^ 4)⁻¹).toCols₂.conjTranspose *
      (a ^ 4 * (Matrix.fromBlocks A₁ 0 0 A₂ ^ 4)⁻¹).toCols₂ = 1)
    (hW₂ : ((Matrix.fromBlocks B₁ 0 0 B₂ ^ 4)⁻¹ * b ^ 4).toRows₂ *
      ((Matrix.fromBlocks B₁ 0 0 B₂ ^ 4)⁻¹ * b ^ 4).toRows₂.conjTranspose = 1)
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ) :
    schattenFour (a * (Matrix.fromBlocks A₁ 0 0 A₂)⁻¹ * Matrix.fromBlocks F₁ 0 0 F₂ *
        (Matrix.fromBlocks B₁ 0 0 B₂)⁻¹ * b) ≤
      schattenFour (Matrix.fromBlocks F₁ 0 0 F₂) := by
  have hA := matrix_posDef_fromBlocks_zero hA₁ hA₂
  have hB := matrix_posDef_fromBlocks_zero hB₁ hB₂
  have hLA := positiveBlock_log_diagonal hA₁ hA₂
  have hLB := positiveBlock_log_diagonal hB₁ hB₂
  have hV : relativeLeftBoundaryWeight (CFC.log a)
      (Matrix.fromBlocks (CFC.log A₁) 0 0 (CFC.log A₂)) =
        a ^ 4 * (Matrix.fromBlocks A₁ 0 0 A₂ ^ 4)⁻¹ := by
    rw [← hLA, relativeLeftBoundaryWeight_log_eq ha hA]
  have hW : relativeRightBoundaryWeight
      (Matrix.fromBlocks (CFC.log B₁) 0 0 (CFC.log B₂)) (CFC.log b) =
        (Matrix.fromBlocks B₁ 0 0 B₂ ^ 4)⁻¹ * b ^ 4 := by
    rw [← hLB, relativeRightBoundaryWeight_log_eq hB hb]
  have h := matrix_relativeWeight_blockDiagonal_schattenFour_le
    (CFC.log a) (CFC.log b) (CFC.log A₁) (CFC.log B₁) (CFC.log A₂) (CFC.log B₂)
    (finiteMatrixLog_selfAdjoint a) (finiteMatrixLog_selfAdjoint b)
    (finiteMatrixLog_selfAdjoint A₁) (finiteMatrixLog_selfAdjoint B₁)
    (finiteMatrixLog_selfAdjoint A₂) (finiteMatrixLog_selfAdjoint B₂)
    (by simpa only [hV] using hV₁) (by simpa only [hW] using hW₁)
    (by simpa only [hV] using hV₂) (by simpa only [hW] using hW₂) F₁ F₂
  rw [← hLA, ← hLB, relativeWeightFamily_log_quarter ha hA hB hb] at h
  exact h

end Parcet.Recovery
