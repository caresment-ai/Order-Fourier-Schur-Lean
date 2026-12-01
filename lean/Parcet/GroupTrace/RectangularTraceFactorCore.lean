import Parcet.GroupTrace.RepresentedScalarCompression
import Parcet.GroupTrace.TracialScalarPartialTrace
import Parcet.Analysis.TwoFactorTraceEndpoint

/-!
# Rectangular trace-density bounds from actual quadratic marginals

The two rectangular factors are opposite corners of one represented
C-star algebra. Their row and column traces are literal scalar
congruences of the partial traces. This proves the S2 endpoint tests
without any matrix-norm identification assumption.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

private theorem rectangularFactors_regroup {D : Type*} [Semigroup D] (a b c d : D) :
    (a * b) * (c * d) = a * (b * c) * d := by simp only [mul_assoc]

private theorem rectangularFactors_rowGram {D : Type*} [Semigroup D] [StarMul D] (a b : D) :
    (a * b) * star (a * b) = a * (b * star b) * star a := by
  simp only [star_mul, mul_assoc]

private theorem rectangularFactors_colGram {D : Type*} [Semigroup D] [StarMul D] (a b : D) :
    star (a * b) * (a * b) = star b * (star a * a) * b := by
  simp only [star_mul, mul_assoc]

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance rectangularTraceFactorDecidable : DecidableEq G := Classical.decEq G
local instance rectangularTraceFactorOperatorRealSMul {n : Type*} [Fintype n] :
    SMul ℝ (MatrixOperator G n) := ContinuousLinearMap.instSMul
local instance rectangularTraceFactorRangeCStar {n : Type*} [Fintype n] [DecidableEq n] :
    CStarAlgebra (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorRangeSemigroup {n : Type*} [Fintype n] [DecidableEq n] :
    Semigroup (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorRangeStarMul {n : Type*} [Fintype n] [DecidableEq n] :
    StarMul (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorRangeModule {n : Type*} [Fintype n] [DecidableEq n] :
    Module ℂ (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorRangeGroup {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorRangeSeminormed {n : Type*} [Fintype n] [DecidableEq n] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorRangeSpace {n : Type*} [Fintype n] [DecidableEq n] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := n)) := inferInstance
local instance rectangularTraceFactorOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (matrixActionRange (G := G) (ι := n)) := CStarAlgebra.spectralOrder _
local instance rectangularTraceFactorStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (matrixActionRange (G := G) (ι := n)) := CStarAlgebra.spectralOrderedRing _
local instance rectangularTraceFactorScalarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance rectangularTraceFactorScalarStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

/-- The rectangular first factor as a lower corner. -/
def representedRectangularLeftFactor (A : Matrix κ ι ℂ)
    (P : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := ι ⊕ κ) :=
  representedScalarLowerCorner (G := G) A *
    representedBlockDiagonal (G := G) P (0 : matrixActionRange (G := G) (ι := κ))

/-- The rectangular second factor as an upper corner. -/
def representedRectangularRightFactor (B : Matrix ι κ ℂ)
    (Q : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := ι ⊕ κ) :=
  representedBlockDiagonal (G := G) Q (0 : matrixActionRange (G := G) (ι := κ)) *
    representedScalarUpperCorner (G := G) B

theorem representedRectangularFactors_mul (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (P Q : matrixActionRange (G := G) (ι := ι)) :
    representedRectangularLeftFactor A P * representedRectangularRightFactor B Q =
      representedBlockDiagonal (G := G) (0 : matrixActionRange (G := G) (ι := ι))
        (representedScalarSandwich (G := G) A B (P * Q)) := by
  unfold representedRectangularLeftFactor representedRectangularRightFactor
  rw [rectangularFactors_regroup (D := matrixActionRange (G := G) (ι := ι ⊕ κ)), representedBlockDiagonal_mul, zero_mul,
    representedScalarSandwich_corner_identity]

theorem representedRectangularLeftFactor_rowGram (A : Matrix κ ι ℂ)
    (P : matrixActionRange (G := G) (ι := ι)) :
    representedRectangularLeftFactor A P * star (representedRectangularLeftFactor A P) =
      representedBlockDiagonal (G := G) (0 : matrixActionRange (G := G) (ι := ι))
        (representedScalarSandwich (G := G) A A.conjTranspose (P * star P)) := by
  have hs : star (representedScalarLowerCorner (G := G) A) =
      representedScalarUpperCorner (G := G) A.conjTranspose := by
    rw [representedScalarLowerCorner, star_star]
  unfold representedRectangularLeftFactor
  rw [rectangularFactors_rowGram (D := matrixActionRange (G := G) (ι := ι ⊕ κ)), representedBlockDiagonal_star, star_zero, hs,
    representedBlockDiagonal_mul, zero_mul, representedScalarSandwich_corner_identity]

theorem representedRectangularRightFactor_colGram (B : Matrix ι κ ℂ)
    (Q : matrixActionRange (G := G) (ι := ι)) :
    star (representedRectangularRightFactor B Q) * representedRectangularRightFactor B Q =
      representedBlockDiagonal (G := G) (0 : matrixActionRange (G := G) (ι := ι))
        (representedScalarSandwich (G := G) B.conjTranspose B (star Q * Q)) := by
  have hs : star (representedScalarUpperCorner (G := G) B) =
      representedScalarLowerCorner (G := G) B.conjTranspose := by
    rw [representedScalarLowerCorner, Matrix.conjTranspose_conjTranspose]
  unfold representedRectangularRightFactor
  rw [rectangularFactors_colGram (D := matrixActionRange (G := G) (ι := ι ⊕ κ)), representedBlockDiagonal_star, star_zero, hs,
    representedBlockDiagonal_mul, zero_mul, representedScalarSandwich_corner_identity]

theorem representedScalarSandwich_two_factor_trace_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (P Q : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    ‖representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) A B (P * Q) * Y)‖ ≤
      ‖Y‖ * Real.sqrt (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) A A.conjTranspose (P * star P))).re *
        Real.sqrt (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) B.conjTranspose B (star Q * Q))).re := by
  have h := trace_two_factor_op_bound
    (representedTraceCLM (G := G) (ι := ι ⊕ κ)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι ⊕ κ))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι ⊕ κ))
    (representedTrace_mul (G := G) (ι := ι ⊕ κ))
    (representedRectangularLeftFactor A P) (representedRectangularRightFactor B Q)
    (representedBlockDiagonal (G := G) (0 : matrixActionRange (G := G) (ι := ι)) Y)
  change ‖representedTrace _‖ ≤ ‖representedBlockDiagonal (G := G) (0 : matrixActionRange (G := G) (ι := ι)) Y‖ *
    Real.sqrt (representedTrace _).re * Real.sqrt (representedTrace _).re at h
  simpa only [representedRectangularFactors_mul, representedRectangularLeftFactor_rowGram,
    representedRectangularRightFactor_colGram, representedBlockDiagonal_mul, zero_mul,
    representedBlockDiagonal_trace, representedTrace_zero, zero_add,
    representedBlockDiagonal_norm, norm_zero, max_eq_right (norm_nonneg Y)] using h

end Parcet.GroupTrace
