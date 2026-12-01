import Parcet.Recovery.BlockAnalyticNaturality
import Parcet.Analysis.RelativeWeightFamily

/-!
# The right trace boundary for relative weights on a block diagonal

The real boundary weights are required to have identity diagonal Gram
blocks. The imaginary factors are actual unitaries, and the middle
ones preserve the blocks. This proves the right trace endpoint for
every block source, and hence for the genuine regularized source
used in the quarter-parameter interpolation theorem.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Parcet.Analysis
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance blockRelativeTraceSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance blockRelativeTraceStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

theorem matrix_scaledExpFamily_fromBlocks_diagonal
    (L₁ : Matrix i i ℂ) (L₂ : Matrix j j ℂ) (c : ℝ) (z : ℂ) :
    scaledExpFamily (Matrix.fromBlocks L₁ 0 0 L₂) c z =
      Matrix.fromBlocks (scaledExpFamily L₁ c z) 0 0 (scaledExpFamily L₂ c z) := by
  unfold scaledExpFamily
  rw [Matrix.fromBlocks_smul]
  simp only [smul_zero, matrix_exp_fromBlocks_diagonal]

/-- The real-one left weight of the relative exponential family. -/
def relativeLeftBoundaryWeight (La LA : Matrix (i ⊕ j) (i ⊕ j) ℂ) :
    Matrix (i ⊕ j) (i ⊕ j) ℂ :=
  scaledExpFamily La 4 1 * scaledExpFamily LA (-4) 1

/-- The real-one right weight of the relative exponential family. -/
def relativeRightBoundaryWeight (LB Lb : Matrix (i ⊕ j) (i ⊕ j) ℂ) :
    Matrix (i ⊕ j) (i ⊕ j) ℂ :=
  scaledExpFamily LB (-4) 1 * scaledExpFamily Lb 4 1

theorem relativeWeightFamily_one_eq_boundary_sandwich
    (La LA LB Lb X : Matrix (i ⊕ j) (i ⊕ j) ℂ) :
    relativeWeightFamily La LA LB Lb 1 X =
      relativeLeftBoundaryWeight La LA * X * relativeRightBoundaryWeight LB Lb := by
  simp only [relativeWeightFamily, relativeLeftBoundaryWeight,
    relativeRightBoundaryWeight, Matrix.mul_assoc]

/-- The exact right trace endpoint, including the noncommuting imaginary phases. -/
theorem matrix_relativeWeight_blockDiagonal_trace_bound
    (La Lb : Matrix (i ⊕ j) (i ⊕ j) ℂ)
    (LA₁ LB₁ : Matrix i i ℂ) (LA₂ LB₂ : Matrix j j ℂ)
    (hLa : IsSelfAdjoint La) (hLb : IsSelfAdjoint Lb)
    (hLA₁ : IsSelfAdjoint LA₁) (hLB₁ : IsSelfAdjoint LB₁)
    (hLA₂ : IsSelfAdjoint LA₂) (hLB₂ : IsSelfAdjoint LB₂)
    (hV₁ : (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₁.conjTranspose *
      (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₁ = 1)
    (hW₁ : (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₁ *
      (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₁.conjTranspose = 1)
    (hV₂ : (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₂.conjTranspose *
      (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₂ = 1)
    (hW₂ : (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₂ *
      (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₂.conjTranspose = 1)
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ)
    (z : ℂ) (hz : z.re = 1) (Y : Matrix (i ⊕ j) (i ⊕ j) ℂ) :
    ‖Matrix.trace (relativeWeightFamily La (Matrix.fromBlocks LA₁ 0 0 LA₂)
        (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb z (Matrix.fromBlocks F₁ 0 0 F₂) * Y)‖ ≤
      ‖Y‖ * finiteMatrixAbsoluteTrace (Matrix.fromBlocks F₁ 0 0 F₂) := by
  let t : ℂ := (z.im : ℂ) * Complex.I
  have ht : t.re = 0 := by simp [t]
  let Ua := scaledExpFamily La 4 t
  let Ub := scaledExpFamily Lb 4 t
  let UA := scaledExpFamily (Matrix.fromBlocks LA₁ 0 0 LA₂) (-4) t
  let UB := scaledExpFamily (Matrix.fromBlocks LB₁ 0 0 LB₂) (-4) t
  let V := relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)
  let W := relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb
  let F := Matrix.fromBlocks F₁ 0 0 F₂
  let F'₁ := scaledExpFamily LA₁ (-4) t * F₁ * scaledExpFamily LB₁ (-4) t
  let F'₂ := scaledExpFamily LA₂ (-4) t * F₂ * scaledExpFamily LB₂ (-4) t
  have hua : Ua ∈ unitary (Matrix (i ⊕ j) (i ⊕ j) ℂ) :=
    scaledExpFamily_left_unitary La hLa 4 t ht
  have hub : Ub ∈ unitary (Matrix (i ⊕ j) (i ⊕ j) ℂ) :=
    scaledExpFamily_left_unitary Lb hLb 4 t ht
  have huA : UA ∈ unitary (Matrix (i ⊕ j) (i ⊕ j) ℂ) :=
    scaledExpFamily_left_unitary _
      (matrix_fromBlocks_diagonal_selfAdjoint _ _ hLA₁ hLA₂) (-4) t ht
  have huB : UB ∈ unitary (Matrix (i ⊕ j) (i ⊕ j) ℂ) :=
    scaledExpFamily_left_unitary _
      (matrix_fromBlocks_diagonal_selfAdjoint _ _ hLB₁ hLB₂) (-4) t ht
  have hblocks : UA * F * UB = Matrix.fromBlocks F'₁ 0 0 F'₂ := by
    dsimp only [UA, UB, F, F'₁, F'₂]
    rw [matrix_scaledExpFamily_fromBlocks_diagonal,
      matrix_scaledExpFamily_fromBlocks_diagonal]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
  have habs : finiteMatrixAbsoluteTrace (Matrix.fromBlocks F'₁ 0 0 F'₂) =
      finiteMatrixAbsoluteTrace F := by
    rw [← hblocks]
    exact finiteMatrixAbsoluteTrace_isometry_sandwich UA F UB
      (unitary.star_mul_self_of_mem huA) (unitary.mul_star_self_of_mem huB)
  have hnorm : ‖Ub * Y * Ua‖ = ‖Y‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hua,
      CStarRing.norm_mem_unitary_mul _ hub]
  have htrace : Matrix.trace
      (relativeWeightFamily La (Matrix.fromBlocks LA₁ 0 0 LA₂)
        (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb z F * Y) =
      Matrix.trace ((Ub * Y * Ua) * (V * Matrix.fromBlocks F'₁ 0 0 F'₂ * W)) := by
    rw [relativeWeightFamily_real_imag, hz, Complex.ofReal_one,
      relativeWeightFamily_one_eq_boundary_sandwich]
    change Matrix.trace ((Ua * (V * (UA * F * UB) * W) * Ub) * Y) = _
    rw [hblocks]
    calc
      _ = Matrix.trace (Ua * (V * Matrix.fromBlocks F'₁ 0 0 F'₂ * W) * (Ub * Y)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.trace_mul_cycle]
  rw [htrace]
  have h := matrix_trace_blockDiagonal_sandwich_bound V W hV₁ hW₁ hV₂ hW₂
    (Ub * Y * Ua) F'₁ F'₂
  rw [hnorm, habs] at h
  exact h

/-- The supplied source in the fourth-root interpolation theorem satisfies its
right trace condition from the concrete normalized boundary weights alone. -/
theorem matrix_relativeWeight_regularizedQuarter_trace_bound
    (La Lb : Matrix (i ⊕ j) (i ⊕ j) ℂ)
    (LA₁ LB₁ : Matrix i i ℂ) (LA₂ LB₂ : Matrix j j ℂ)
    (hLa : IsSelfAdjoint La) (hLb : IsSelfAdjoint Lb)
    (hLA₁ : IsSelfAdjoint LA₁) (hLB₁ : IsSelfAdjoint LB₁)
    (hLA₂ : IsSelfAdjoint LA₂) (hLB₂ : IsSelfAdjoint LB₂)
    (hV₁ : (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₁.conjTranspose *
      (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₁ = 1)
    (hW₁ : (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₁ *
      (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₁.conjTranspose = 1)
    (hV₂ : (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₂.conjTranspose *
      (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂)).toCols₂ = 1)
    (hW₂ : (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₂ *
      (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb).toRows₂.conjTranspose = 1)
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ)
    (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 1)
    (Y : Matrix (i ⊕ j) (i ⊕ j) ℂ) :
    ‖Matrix.trace (relativeWeightFamily La (Matrix.fromBlocks LA₁ 0 0 LA₂)
        (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb z
        (quarterSourceFamily (Matrix.fromBlocks F₁ 0 0 F₂)
          (CFC.log (regularizedGram (Matrix.fromBlocks F₁ 0 0 F₂) ε)) z) * Y)‖ ≤
      ‖Y‖ * finiteMatrixAbsoluteTrace
        (quarterSourceFamily (Matrix.fromBlocks F₁ 0 0 F₂)
          (CFC.log (regularizedGram (Matrix.fromBlocks F₁ 0 0 F₂) ε)) z) := by
  rw [matrix_regularizedQuarterSource_fromBlocks_diagonal F₁ F₂ hε z]
  exact matrix_relativeWeight_blockDiagonal_trace_bound La Lb LA₁ LB₁ LA₂ LB₂
    hLa hLb hLA₁ hLB₁ hLA₂ hLB₂ hV₁ hW₁ hV₂ hW₂ _ _ z hz Y

end Parcet.Recovery
