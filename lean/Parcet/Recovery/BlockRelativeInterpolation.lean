import Parcet.Recovery.BlockRelativeTraceEndpoint
import Parcet.Recovery.MatrixRelativeInterpolation

/-!
# A proved S4 contraction for relative weights on two matrix blocks

The concrete normalized column/row Gram identities discharge the trace
boundary of the actual quarter interpolation theorem. Thus the stated
relative exponential map contracts the genuine finite Schatten-four
norm on every block diagonal. There is no assumed norm estimate or
interpolation inequality in the hypotheses.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Parcet.Analysis
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

/-- Actual S4 contraction from the algebraic boundary normalizations. -/
theorem matrix_relativeWeight_blockDiagonal_schattenFour_le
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
    (F₁ : Matrix i i ℂ) (F₂ : Matrix j j ℂ) :
    schattenFour (relativeWeightFamily La (Matrix.fromBlocks LA₁ 0 0 LA₂)
        (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb (1 / 4 : ℂ) (Matrix.fromBlocks F₁ 0 0 F₂)) ≤
      schattenFour (Matrix.fromBlocks F₁ 0 0 F₂) := by
  apply matrix_relativeWeight_schattenFour_le _ _ _ _ _ hLa
    (matrix_fromBlocks_diagonal_selfAdjoint _ _ hLA₁ hLA₂)
    (matrix_fromBlocks_diagonal_selfAdjoint _ _ hLB₁ hLB₂) hLb
  exact matrix_relativeWeight_regularizedQuarter_trace_bound La Lb LA₁ LB₁ LA₂ LB₂
    hLa hLb hLA₁ hLB₁ hLA₂ hLB₂ hV₁ hW₁ hV₂ hW₂ F₁ F₂

end Parcet.Recovery
