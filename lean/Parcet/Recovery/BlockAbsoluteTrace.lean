import Parcet.Recovery.BlockIsometryTraceEndpoint
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Absolute traces and the trace endpoint for a genuine block diagonal

The CFC square root respects a two-block diagonal. Consequently the
absolute trace is exactly additive on such a diagonal. Together with
the actual column/row isometry hypotheses, this yields the trace-pairing
endpoint with the absolute trace of the original block matrix itself.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance blockAbsoluteTraceSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance blockAbsoluteTraceStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

/-- A diagonal assembled from positive matrices is positive in the spectral order. -/
theorem matrix_fromBlocks_diagonal_nonneg (X : Matrix i i ℂ) (Y : Matrix j j ℂ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ Matrix.fromBlocks X 0 0 Y := by
  let H := Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y)
  have hx : (CFC.sqrt X).conjTranspose = CFC.sqrt X :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := X))).star_eq
  have hy : (CFC.sqrt Y).conjTranspose = CFC.sqrt Y :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := Y))).star_eq
  have heq : star H * H = Matrix.fromBlocks X 0 0 Y := by
    change (Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y)).conjTranspose *
      Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y) = _
    rw [Matrix.fromBlocks_conjTranspose, hx, hy]
    simp only [Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self X hX, CFC.sqrt_mul_sqrt_self Y hY]
  rw [← heq]
  exact star_mul_self_nonneg H

/-- The actual positive CFC square root of a positive block diagonal. -/
theorem matrix_cfcSqrt_fromBlocks_diagonal (X : Matrix i i ℂ) (Y : Matrix j j ℂ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    CFC.sqrt (Matrix.fromBlocks X 0 0 Y) =
      Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y) := by
  apply CFC.sqrt_unique
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, CFC.sqrt_mul_sqrt_self X hX, CFC.sqrt_mul_sqrt_self Y hY]
  · exact matrix_fromBlocks_diagonal_nonneg _ _ CFC.sqrt_nonneg CFC.sqrt_nonneg

omit [DecidableEq i] [DecidableEq j] in
theorem matrix_trace_fromBlocks_diagonal (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    Matrix.trace (Matrix.fromBlocks X 0 0 Y) = Matrix.trace X + Matrix.trace Y := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- Exact additivity of the genuine trace of the absolute value on a block diagonal. -/
theorem finiteMatrixAbsoluteTrace_fromBlocks (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    finiteMatrixAbsoluteTrace (Matrix.fromBlocks X 0 0 Y) =
      finiteMatrixAbsoluteTrace X + finiteMatrixAbsoluteTrace Y := by
  unfold finiteMatrixAbsoluteTrace
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [matrix_cfcSqrt_fromBlocks_diagonal (X.conjTranspose * X) (Y.conjTranspose * Y)
      (star_mul_self_nonneg X) (star_mul_self_nonneg Y),
    matrix_trace_fromBlocks_diagonal, Complex.add_re]

section Endpoint

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq i] [DecidableEq j] [Fintype n] [DecidableEq n] in
/-- The literal two-block sandwich is the sum of its column/row sandwiches. -/
theorem matrix_sandwich_fromBlocks_diagonal
    (V : Matrix n (i ⊕ j) ℂ) (W : Matrix (i ⊕ j) n ℂ)
    (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    V * Matrix.fromBlocks X 0 0 Y * W =
      V.toCols₁ * X * W.toRows₁ + V.toCols₂ * Y * W.toRows₂ := by
  calc
    _ = Matrix.fromCols V.toCols₁ V.toCols₂ * Matrix.fromBlocks X 0 0 Y *
        Matrix.fromRows W.toRows₁ W.toRows₂ := by
      rw [Matrix.fromCols_toCols, Matrix.fromRows_toRows]
    _ = _ := by
      rw [Matrix.fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.fromCols_mul_fromRows]

/-- The exact trace-pairing endpoint for normalized columns and rows of two blocks. -/
theorem matrix_trace_blockDiagonal_sandwich_bound
    (V : Matrix n (i ⊕ j) ℂ) (W : Matrix (i ⊕ j) n ℂ)
    (hV₁ : V.toCols₁.conjTranspose * V.toCols₁ = 1)
    (hW₁ : W.toRows₁ * W.toRows₁.conjTranspose = 1)
    (hV₂ : V.toCols₂.conjTranspose * V.toCols₂ = 1)
    (hW₂ : W.toRows₂ * W.toRows₂.conjTranspose = 1)
    (C : Matrix n n ℂ) (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    ‖Matrix.trace (C * (V * Matrix.fromBlocks X 0 0 Y * W))‖ ≤
      ‖C‖ * finiteMatrixAbsoluteTrace (Matrix.fromBlocks X 0 0 Y) := by
  rw [matrix_sandwich_fromBlocks_diagonal, finiteMatrixAbsoluteTrace_fromBlocks]
  exact matrix_trace_two_isometry_blocks_bound V.toCols₁ W.toRows₁
    V.toCols₂ W.toRows₂ hV₁ hW₁ hV₂ hW₂ C X Y

theorem matrix_trace_blockDiagonal_sandwich_unit_bound
    (V : Matrix n (i ⊕ j) ℂ) (W : Matrix (i ⊕ j) n ℂ)
    (hV₁ : V.toCols₁.conjTranspose * V.toCols₁ = 1)
    (hW₁ : W.toRows₁ * W.toRows₁.conjTranspose = 1)
    (hV₂ : V.toCols₂.conjTranspose * V.toCols₂ = 1)
    (hW₂ : W.toRows₂ * W.toRows₂.conjTranspose = 1)
    (C : Matrix n n ℂ) (hC : ‖C‖ ≤ 1) (X : Matrix i i ℂ) (Y : Matrix j j ℂ) :
    ‖Matrix.trace (C * (V * Matrix.fromBlocks X 0 0 Y * W))‖ ≤
      finiteMatrixAbsoluteTrace (Matrix.fromBlocks X 0 0 Y) := by
  apply (matrix_trace_blockDiagonal_sandwich_bound V W hV₁ hW₁ hV₂ hW₂ C X Y).trans
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hC
      (finiteMatrixAbsoluteTrace_nonneg (Matrix.fromBlocks X 0 0 Y)))

end Endpoint

end Parcet.Recovery
