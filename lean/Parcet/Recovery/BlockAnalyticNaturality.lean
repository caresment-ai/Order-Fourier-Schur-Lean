import Parcet.Recovery.AbsoluteTraceUnitary
import Parcet.Analysis.QuarterInterpolationFamilies
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi

/-!
# Analytic functional calculus on a two-block matrix diagonal

The literal block diagonal is a continuous unital star algebra map from
the product of the two matrix algebras. Its functional calculus and
exponential preserve the two blocks. In particular, the actual
regularized quarter-source family of a block diagonal remains block
diagonal, including empty blocks and singular source matrices.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Parcet.Analysis
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance blockAnalyticSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance blockAnalyticStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

/-- The literal two-block diagonal as a unital complex star algebra map. -/
def matrixBlockDiagonalStarAlgHom :
    (Matrix i i ℂ × Matrix j j ℂ) →⋆ₐ[ℂ] Matrix (i ⊕ j) (i ⊕ j) ℂ where
  toFun XY := Matrix.fromBlocks XY.1 0 0 XY.2
  map_one' := Matrix.fromBlocks_one
  map_mul' X Y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  map_zero' := Matrix.fromBlocks_zero
  map_add' X Y := by
    simpa only [add_zero] using
      (Matrix.fromBlocks_add X.1 0 0 X.2 Y.1 0 0 Y.2).symm
  commutes' c := by
    change Matrix.fromBlocks (algebraMap ℂ (Matrix i i ℂ) c) 0 0
      (algebraMap ℂ (Matrix j j ℂ) c) = _
    simp only [Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, smul_zero]
  map_star' X := by
    simp only [Prod.fst_star, Prod.snd_star, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

@[simp] theorem matrixBlockDiagonalStarAlgHom_apply
    (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    matrixBlockDiagonalStarAlgHom (X, Y) = Matrix.fromBlocks X 0 0 Y := rfl

theorem matrixBlockDiagonalStarAlgHom_continuous :
    Continuous (matrixBlockDiagonalStarAlgHom (i := i) (j := j)) :=
  (LinearMap.toContinuousLinearMap
    matrixBlockDiagonalStarAlgHom.toAlgHom.toLinearMap).continuous

omit [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j] in
theorem matrix_fromBlocks_diagonal_selfAdjoint
    (X : Matrix i i ℂ) (Y : Matrix j j ℂ)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (Matrix.fromBlocks X 0 0 Y) := by
  change (Matrix.fromBlocks X 0 0 Y).conjTranspose = _
  simpa only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
    using congrArg₂ (fun X Y => Matrix.fromBlocks X 0 0 Y) hX.star_eq hY.star_eq

/-- CFC naturality for a block diagonal, with its exact spectral continuity condition. -/
theorem matrix_cfc_fromBlocks_diagonal (f : ℝ → ℝ)
    (X : Matrix i i ℂ) (Y : Matrix j j ℂ)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hf : ContinuousOn f (spectrum ℝ X ∪ spectrum ℝ Y)) :
    cfc f (Matrix.fromBlocks X 0 0 Y) =
      Matrix.fromBlocks (cfc f X) 0 0 (cfc f Y) := by
  have hXY : IsSelfAdjoint (X, Y) := by
    change (star X, star Y) = (X, Y)
    rw [hX.star_eq, hY.star_eq]
  have hmap := matrixBlockDiagonalStarAlgHom.map_cfc f (X, Y)
    (by simpa only [Prod.spectrum_eq] using hf)
    matrixBlockDiagonalStarAlgHom_continuous hXY
    (matrix_fromBlocks_diagonal_selfAdjoint X Y hX hY)
  rw [cfc_map_prod (S := ℂ) f X Y hf hXY hX hY] at hmap
  exact hmap.symm

/-- Positive real spectra give the actual CFC logarithm block by block. -/
theorem matrix_cfcLog_fromBlocks_diagonal
    (X : Matrix i i ℂ) (Y : Matrix j j ℂ)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXs : ∀ x ∈ spectrum ℝ X, 0 < x)
    (hYs : ∀ y ∈ spectrum ℝ Y, 0 < y) :
    CFC.log (Matrix.fromBlocks X 0 0 Y) =
      Matrix.fromBlocks (CFC.log X) 0 0 (CFC.log Y) := by
  apply matrix_cfc_fromBlocks_diagonal Real.log X Y hX hY
  intro x hx
  apply (Real.continuousAt_log ?_).continuousWithinAt
  rcases hx with hx | hx
  · exact ne_of_gt (hXs x hx)
  · exact ne_of_gt (hYs x hx)

/-- Exponentiation preserves a block diagonal with arbitrary complex entries. -/
theorem matrix_exp_fromBlocks_diagonal (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    NormedSpace.exp ℂ (Matrix.fromBlocks X 0 0 Y) =
      Matrix.fromBlocks (NormedSpace.exp ℂ X) 0 0 (NormedSpace.exp ℂ Y) := by
  have h := (NormedSpace.map_exp ℂ matrixBlockDiagonalStarAlgHom
    matrixBlockDiagonalStarAlgHom_continuous (X, Y)).symm
  change NormedSpace.exp ℂ (Matrix.fromBlocks X 0 0 Y) =
    Matrix.fromBlocks (NormedSpace.exp ℂ (X, Y)).1 0 0
      (NormedSpace.exp ℂ (X, Y)).2 at h
  simpa only [Prod.fst_exp, Prod.snd_exp] using h

theorem matrix_sourceFamily_fromBlocks_diagonal
    (F₁ L₁ : Matrix i i ℂ) (F₂ L₂ : Matrix j j ℂ) (z : ℂ) :
    sourceFamily (Matrix.fromBlocks F₁ 0 0 F₂) (Matrix.fromBlocks L₁ 0 0 L₂) z =
      Matrix.fromBlocks (sourceFamily F₁ L₁ z) 0 0 (sourceFamily F₂ L₂ z) := by
  unfold sourceFamily
  rw [Matrix.fromBlocks_smul]
  simp only [smul_zero, matrix_exp_fromBlocks_diagonal, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem matrix_quarterSourceFamily_fromBlocks_diagonal
    (F₁ L₁ : Matrix i i ℂ) (F₂ L₂ : Matrix j j ℂ) (z : ℂ) :
    quarterSourceFamily (Matrix.fromBlocks F₁ 0 0 F₂)
        (Matrix.fromBlocks L₁ 0 0 L₂) z =
      Matrix.fromBlocks (quarterSourceFamily F₁ L₁ z) 0 0
        (quarterSourceFamily F₂ L₂ z) :=
  matrix_sourceFamily_fromBlocks_diagonal F₁ L₁ F₂ L₂ (2 * z)

theorem matrix_regularizedGram_fromBlocks_diagonal
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ) (ε : ℝ) :
    regularizedGram (Matrix.fromBlocks F₁ 0 0 F₂) ε =
      Matrix.fromBlocks (regularizedGram F₁ ε) 0 0 (regularizedGram F₂ ε) := by
  unfold regularizedGram
  simp only [Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul, smul_zero, Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_add]

/-- Positivity of the regularized spectrum does not require a nonempty matrix level. -/
theorem matrix_regularizedGram_spectrum_pos {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) (hx : x ∈ spectrum ℝ (regularizedGram F ε)) : 0 < x := by
  have hx' : (x - ε) + ε ∈ spectrum ℝ (algebraMap ℝ (Matrix n n ℂ) ε + star F * F) := by
    simpa only [sub_add_cancel] using hx
  have hy : x - ε ∈ spectrum ℝ (star F * F) := spectrum.add_mem_add_iff.mp hx'
  have hnonneg : 0 ≤ x - ε := spectrum_nonneg_of_nonneg (star_mul_self_nonneg F) hy
  linarith

/-- The actual regularized logarithm of a block source preserves its blocks. -/
theorem matrix_regularizedGram_log_fromBlocks_diagonal
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ) {ε : ℝ} (hε : 0 < ε) :
    CFC.log (regularizedGram (Matrix.fromBlocks F₁ 0 0 F₂) ε) =
      Matrix.fromBlocks (CFC.log (regularizedGram F₁ ε)) 0 0
        (CFC.log (regularizedGram F₂ ε)) := by
  rw [matrix_regularizedGram_fromBlocks_diagonal]
  exact matrix_cfcLog_fromBlocks_diagonal _ _
    (regularizedGram_selfAdjoint F₁ ε) (regularizedGram_selfAdjoint F₂ ε)
    (matrix_regularizedGram_spectrum_pos F₁ hε)
    (matrix_regularizedGram_spectrum_pos F₂ hε)

/-- The genuine regularized interpolation source is block diagonal for every parameter. -/
theorem matrix_regularizedQuarterSource_fromBlocks_diagonal
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    quarterSourceFamily (Matrix.fromBlocks F₁ 0 0 F₂)
        (CFC.log (regularizedGram (Matrix.fromBlocks F₁ 0 0 F₂) ε)) z =
      Matrix.fromBlocks
        (quarterSourceFamily F₁ (CFC.log (regularizedGram F₁ ε)) z) 0 0
        (quarterSourceFamily F₂ (CFC.log (regularizedGram F₂ ε)) z) := by
  rw [matrix_regularizedGram_log_fromBlocks_diagonal F₁ F₂ hε,
    matrix_quarterSourceFamily_fromBlocks_diagonal]

end Parcet.Recovery
