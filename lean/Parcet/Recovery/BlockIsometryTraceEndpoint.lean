import Parcet.GroupTrace.RepresentedCutMap

/-!
# Trace-pairing endpoints for column isometries and row coisometries

The endpoint is expressed using the actual trace of the CFC absolute
value. It does not assume a trace-class norm or a polar decomposition.
The matrices in each block are arbitrary; the only normalization
hypotheses concern the rectangular left and right weights.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Parcet.Analysis
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance blockTraceEndpointSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance blockTraceEndpointStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

/-- The genuine unnormalized trace of the matrix absolute value. -/
def finiteMatrixAbsoluteTrace {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (CFC.sqrt (Z.conjTranspose * Z))).re

theorem finiteMatrixAbsoluteTrace_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) : 0 ≤ finiteMatrixAbsoluteTrace Z :=
  absolute_trace_nonneg (finiteMatrixTraceCLM (σ := n)).toLinearMap
    finiteMatrixTraceCLM_positive Z

theorem finiteMatrixAbsoluteTrace_pairing {n : Type*} [Fintype n] [DecidableEq n]
    (Y Z : Matrix n n ℂ) :
    ‖Matrix.trace (Y * Z)‖ ≤ ‖Y‖ * finiteMatrixAbsoluteTrace Z :=
  finiteMatrixTraceCLM_absolute_pairing Y Z

/-- The identity has operator norm at most one even at the empty matrix level. -/
theorem blockTraceEndpoint_matrix_one_norm_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
    rw [h, norm_zero]
    exact zero_le_one
  · exact (norm_one : ‖(1 : Matrix n n ℂ)‖ = 1).le

/-- An actual rectangular column isometry is a contraction. -/
theorem matrix_opNorm_le_one_of_column_isometry
    {n i : Type*} [Fintype n] [Fintype i] [DecidableEq n] [DecidableEq i]
    (V : Matrix n i ℂ) (hV : V.conjTranspose * V = 1) : ‖V‖ ≤ 1 := by
  have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hV]
    exact blockTraceEndpoint_matrix_one_norm_le
  have hnonneg := norm_nonneg V
  nlinarith

/-- An actual rectangular row coisometry is a contraction. -/
theorem matrix_opNorm_le_one_of_row_coisometry
    {n i : Type*} [Fintype n] [Fintype i] [DecidableEq n] [DecidableEq i]
    (W : Matrix i n ℂ) (hW : W * W.conjTranspose = 1) : ‖W‖ ≤ 1 := by
  have h := matrix_opNorm_le_one_of_column_isometry W.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hW)
  simpa only [Matrix.l2_opNorm_conjTranspose] using h

/-- Compression between these normalized rectangular weights is contractive. -/
theorem matrix_isometry_coisometry_pairing_weight_norm
    {n i : Type*} [Fintype n] [Fintype i] [DecidableEq n] [DecidableEq i]
    (V : Matrix n i ℂ) (W : Matrix i n ℂ)
    (hV : V.conjTranspose * V = 1) (hW : W * W.conjTranspose = 1)
    (Y : Matrix n n ℂ) : ‖W * Y * V‖ ≤ ‖Y‖ := by
  have hv := matrix_opNorm_le_one_of_column_isometry V hV
  have hw := matrix_opNorm_le_one_of_row_coisometry W hW
  calc
    ‖W * Y * V‖ ≤ ‖W * Y‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖ * ‖Y‖) * ‖V‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg V)
    _ ≤ (1 * ‖Y‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg Y)) hv
        (norm_nonneg V) (mul_nonneg zero_le_one (norm_nonneg Y))
    _ = ‖Y‖ := by ring

/-- A genuine trace endpoint for a single arbitrary rectangular block. -/
theorem matrix_trace_isometry_sandwich_bound
    {n i : Type*} [Fintype n] [Fintype i] [DecidableEq n] [DecidableEq i]
    (V : Matrix n i ℂ) (W : Matrix i n ℂ)
    (hV : V.conjTranspose * V = 1) (hW : W * W.conjTranspose = 1)
    (Y : Matrix n n ℂ) (Z : Matrix i i ℂ) :
    ‖Matrix.trace (Y * (V * Z * W))‖ ≤ ‖Y‖ * finiteMatrixAbsoluteTrace Z := by
  have htrace : Matrix.trace (Y * (V * Z * W)) = Matrix.trace ((W * Y * V) * Z) := by
    calc
      _ = Matrix.trace ((Y * V * Z) * W) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (W * (Y * V * Z)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]
  exact (finiteMatrixAbsoluteTrace_pairing (W * Y * V) Z).trans
    (mul_le_mul_of_nonneg_right
      (matrix_isometry_coisometry_pairing_weight_norm V W hV hW Y)
      (finiteMatrixAbsoluteTrace_nonneg Z))

/-- The trace endpoint for two blocks, with their actual absolute traces. -/
theorem matrix_trace_two_isometry_blocks_bound
    {n i j : Type*} [Fintype n] [Fintype i] [Fintype j]
    [DecidableEq n] [DecidableEq i] [DecidableEq j]
    (V₁ : Matrix n i ℂ) (W₁ : Matrix i n ℂ)
    (V₂ : Matrix n j ℂ) (W₂ : Matrix j n ℂ)
    (hV₁ : V₁.conjTranspose * V₁ = 1) (hW₁ : W₁ * W₁.conjTranspose = 1)
    (hV₂ : V₂.conjTranspose * V₂ = 1) (hW₂ : W₂ * W₂.conjTranspose = 1)
    (Y : Matrix n n ℂ) (Z₁ : Matrix i i ℂ) (Z₂ : Matrix j j ℂ) :
    ‖Matrix.trace (Y * (V₁ * Z₁ * W₁ + V₂ * Z₂ * W₂))‖ ≤
      ‖Y‖ * (finiteMatrixAbsoluteTrace Z₁ + finiteMatrixAbsoluteTrace Z₂) := by
  rw [Matrix.mul_add, Matrix.trace_add]
  calc
    _ ≤ ‖Matrix.trace (Y * (V₁ * Z₁ * W₁))‖ +
        ‖Matrix.trace (Y * (V₂ * Z₂ * W₂))‖ := norm_add_le _ _
    _ ≤ ‖Y‖ * finiteMatrixAbsoluteTrace Z₁ + ‖Y‖ * finiteMatrixAbsoluteTrace Z₂ :=
      add_le_add (matrix_trace_isometry_sandwich_bound V₁ W₁ hV₁ hW₁ Y Z₁)
        (matrix_trace_isometry_sandwich_bound V₂ W₂ hV₂ hW₂ Y Z₂)
    _ = _ := by ring

end Parcet.Recovery
