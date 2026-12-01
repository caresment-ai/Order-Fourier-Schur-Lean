import Parcet.GroupTrace.RepresentedScalarCompression
import Parcet.GroupTrace.RepresentedBlockAnalytic
import Parcet.Recovery.BlockRelativeTraceEndpoint
import Parcet.Analysis.RelativeTracePhase

/-!
# Relative scalar weights on actual represented block operators

The logarithms of the weights remain finite scalar matrices, embedded
by the actual unital star homomorphism. The inputs are arbitrary bounded
group operators. The normalized finite column/row identities give the
right trace endpoint after the imaginary phases are removed inside the
represented C-star algebra.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

variable {G : Type*} [Group G] [DecidableEq G]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local instance representedRelativeTraceOperatorRealSMul {n : Type*} [Fintype n] :
    SMul ℝ (MatrixOperator G n) := ContinuousLinearMap.instSMul
local instance representedRelativeTraceOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (matrixActionRange (G := G) (ι := n)) := CStarAlgebra.spectralOrder _
local instance representedRelativeTraceStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (matrixActionRange (G := G) (ι := n)) := CStarAlgebra.spectralOrderedRing _

omit [DecidableEq G] [Fintype κ] [DecidableEq κ] in
theorem representedScalarMatrix_scaledExpFamily (L : Matrix ι ι ℂ) (c : ℝ) (z : ℂ) :
    scaledExpFamily (representedScalarMatrix (G := G) L) c z =
      representedScalarMatrix (scaledExpFamily L c z) := by
  unfold scaledExpFamily
  rw [← representedScalarMatrix_smul, ← representedScalarMatrix_exp]

omit [DecidableEq G] [Fintype κ] [DecidableEq κ] in
/-- Every point of the abstract relative family is the actual scalar sandwich. -/
theorem represented_relativeWeightFamily_eq_scalarSandwich
    (La LA LB Lb : Matrix ι ι ℂ) (z : ℂ)
    (X : matrixActionRange (G := G) (ι := ι)) :
    relativeWeightFamily (representedScalarMatrix La) (representedScalarMatrix LA)
        (representedScalarMatrix LB) (representedScalarMatrix Lb) z X =
      representedScalarSandwich
        (scaledExpFamily La 4 z * scaledExpFamily LA (-4) z)
        (scaledExpFamily LB (-4) z * scaledExpFamily Lb 4 z) X := by
  simp only [relativeWeightFamily, representedScalarMatrix_scaledExpFamily,
    representedScalarSandwich_eq_mul, representedScalarMatrix_mul, mul_assoc]

omit [DecidableEq G] in
theorem representedScalarMatrix_scaledExp_blockDiagonal
    (L₁ : Matrix ι ι ℂ) (L₂ : Matrix κ κ ℂ) (c : ℝ) (z : ℂ) :
    scaledExpFamily (representedScalarMatrix (G := G) (Matrix.fromBlocks L₁ 0 0 L₂)) c z =
      representedBlockDiagonal (representedScalarMatrix (scaledExpFamily L₁ c z))
        (representedScalarMatrix (scaledExpFamily L₂ c z)) := by
  rw [representedScalarMatrix_scaledExpFamily, matrix_scaledExpFamily_fromBlocks_diagonal,
    representedScalarMatrix_fromBlocks_diagonal]

omit [DecidableEq G] in
theorem representedBlockDiagonal_scalar_exp_sandwich
    (LA₁ LB₁ : Matrix ι ι ℂ) (LA₂ LB₂ : Matrix κ κ ℂ)
    (F₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ : matrixActionRange (G := G) (ι := κ)) (c d : ℝ) (z : ℂ) :
    scaledExpFamily (representedScalarMatrix (Matrix.fromBlocks LA₁ 0 0 LA₂)) c z *
        representedBlockDiagonal F₁ F₂ *
        scaledExpFamily (representedScalarMatrix (Matrix.fromBlocks LB₁ 0 0 LB₂)) d z =
      representedBlockDiagonal
        (representedScalarMatrix (scaledExpFamily LA₁ c z) * F₁ *
          representedScalarMatrix (scaledExpFamily LB₁ d z))
        (representedScalarMatrix (scaledExpFamily LA₂ c z) * F₂ *
          representedScalarMatrix (scaledExpFamily LB₂ d z)) := by
  rw [representedScalarMatrix_scaledExp_blockDiagonal,
    representedScalarMatrix_scaledExp_blockDiagonal,
    representedBlockDiagonal_mul, representedBlockDiagonal_mul]

/-- The exact trace endpoint for scalar relative weights and arbitrary represented blocks. -/
theorem represented_relativeWeight_blockDiagonal_trace_bound
    (La Lb : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (LA₁ LB₁ : Matrix ι ι ℂ) (LA₂ LB₂ : Matrix κ κ ℂ)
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
    (F₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ : matrixActionRange (G := G) (ι := κ))
    (z : ℂ) (hz : z.re = 1) (Y : matrixActionRange (G := G) (ι := ι ⊕ κ)) :
    ‖representedTrace (relativeWeightFamily (representedScalarMatrix La)
        (representedScalarMatrix (Matrix.fromBlocks LA₁ 0 0 LA₂))
        (representedScalarMatrix (Matrix.fromBlocks LB₁ 0 0 LB₂))
        (representedScalarMatrix Lb) z (representedBlockDiagonal F₁ F₂) * Y)‖ ≤
      ‖Y‖ * representedAbsoluteTrace (representedBlockDiagonal F₁ F₂) := by
  apply relativeWeight_trace_bound_of_real_bound
    (representedTraceLinear (G := G) (ι := ι ⊕ κ)) representedTrace_mul
    representedAbsoluteTrace representedAbsoluteTrace_isometry_sandwich
    (representedScalarMatrix La) (representedScalarMatrix (Matrix.fromBlocks LA₁ 0 0 LA₂))
    (representedScalarMatrix (Matrix.fromBlocks LB₁ 0 0 LB₂)) (representedScalarMatrix Lb)
    (representedScalarMatrix_selfAdjoint La hLa)
    (representedScalarMatrix_selfAdjoint _ (matrix_fromBlocks_diagonal_selfAdjoint _ _ hLA₁ hLA₂))
    (representedScalarMatrix_selfAdjoint _ (matrix_fromBlocks_diagonal_selfAdjoint _ _ hLB₁ hLB₂))
    (representedScalarMatrix_selfAdjoint Lb hLb) (representedBlockDiagonal F₁ F₂) z hz
    ?_ Y
  intro C
  rw [represented_relativeWeightFamily_eq_scalarSandwich]
  rw [representedBlockDiagonal_scalar_exp_sandwich]
  exact representedScalarSandwich_blockDiagonal_trace_bound
    (relativeLeftBoundaryWeight La (Matrix.fromBlocks LA₁ 0 0 LA₂))
    (relativeRightBoundaryWeight (Matrix.fromBlocks LB₁ 0 0 LB₂) Lb)
    hV₁ hW₁ hV₂ hW₂ C _ _

/-- The actual regularized source supplies the right trace condition for interpolation. -/
theorem represented_relativeWeight_regularizedQuarter_trace_bound
    (La Lb : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (LA₁ LB₁ : Matrix ι ι ℂ) (LA₂ LB₂ : Matrix κ κ ℂ)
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
    (F₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ : matrixActionRange (G := G) (ι := κ)) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 1) (Y : matrixActionRange (G := G) (ι := ι ⊕ κ)) :
    ‖representedTrace (relativeWeightFamily (representedScalarMatrix La)
        (representedScalarMatrix (Matrix.fromBlocks LA₁ 0 0 LA₂))
        (representedScalarMatrix (Matrix.fromBlocks LB₁ 0 0 LB₂)) (representedScalarMatrix Lb) z
        (quarterSourceFamily (representedBlockDiagonal F₁ F₂)
          (CFC.log (regularizedGram (representedBlockDiagonal F₁ F₂) ε)) z) * Y)‖ ≤
      ‖Y‖ * representedAbsoluteTrace
        (quarterSourceFamily (representedBlockDiagonal F₁ F₂)
          (CFC.log (regularizedGram (representedBlockDiagonal F₁ F₂) ε)) z) := by
  rw [representedBlockDiagonal_regularizedQuarterSource F₁ F₂ hε z]
  exact represented_relativeWeight_blockDiagonal_trace_bound La Lb LA₁ LB₁ LA₂ LB₂
    hLa hLb hLA₁ hLB₁ hLA₂ hLB₂ hV₁ hW₁ hV₂ hW₂ _ _ z hz Y

end Parcet.GroupTrace
