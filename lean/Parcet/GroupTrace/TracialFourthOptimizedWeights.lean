import Parcet.GroupTrace.TracialFourthOptimizationBound
import Parcet.Analysis.PositiveSquareRoot

/-!
# Positive optimized weights with both actual fourth margins

The regularized scalar maximum produces strictly positive eighth-unit
weights, a positive common margin constant, and its concrete error bound.
All witnesses come from the proved compact scalar optimization.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance optimizedWeightsRangeCStar :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeNormed :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeSeminormed :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeSpace :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeMonoid :
    Monoid (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsRangeStarMul :
    StarMul (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance optimizedWeightsCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule
local instance optimizedWeightsScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance optimizedWeightsScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- Positive eighth-unit weights simultaneously control the literal row and column
fourth margins, with an error tending to zero in the scalar regularization. -/
theorem exists_representedFourth_optimized_weights [Nonempty ι]
    (Y : matrixActionRange (G := G) (ι := ι)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : Matrix ι ι ℂ, ∃ lam : ℝ,
      a.PosDef ∧ b.PosDef ∧ schattenEight a = 1 ∧ schattenEight b = 1 ∧
      0 < lam ∧
      (representedScalarPartialTrace (G := G) (ι := ι)
        ((representedScalarSandwich (G := G) a b Y *
          star (representedScalarSandwich (G := G) a b Y)) ^ 2) ≤ lam • a ^ 8) ∧
      (representedScalarPartialTrace (G := G) (ι := ι)
        ((star (representedScalarSandwich (G := G) a b Y) *
          representedScalarSandwich (G := G) a b Y) ^ 2) ≤ lam • b ^ 8) ∧
      lam ≤ representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) Y) ^ 4 +
          (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 := by
  obtain ⟨C, hC, D, hD, hCpd, hDpd, hmax⟩ :=
    exists_representedFourth_regularized_max (G := G) (ι := ι) Y ε hε
  obtain ⟨heqL, heqR⟩ := representedFourth_regularized_stationary_matrices
    (G := G) (ι := ι) Y C D ε hC hD hCpd hDpd hmax
  obtain ⟨hL, hR⟩ := representedFourth_regularized_gradient_le
    (G := G) (ι := ι) Y C D ε hC hD hε.le heqL heqR
  obtain ⟨hmL, hmR⟩ := representedFourthSandwich_margins_le
    (G := G) (ι := ι) Y C D hC.1.sqrt hD.1.sqrt
    (representedFourthRegularizedLambda (G := G) (ι := ι) Y C D ε)
    hC.1.posSemidef_sqrt.isHermitian hD.1.posSemidef_sqrt.isHermitian
    hC.1.sqrt_mul_self hD.1.sqrt_mul_self hL hR
  exact ⟨hC.1.sqrt, hD.1.sqrt, representedFourthRegularizedLambda Y C D ε,
    posSemidef_sqrt_posDef hC.1 hCpd, posSemidef_sqrt_posDef hD.1 hDpd,
    positiveFourthSphere_schattenEight_sqrt hC, positiveFourthSphere_schattenEight_sqrt hD,
    representedFourthRegularizedLambda_pos Y C D ε hC hD hε, hmL, hmR,
    representedFourthRegularizedLambda_le_sandwich Y hC hD ε hε.le⟩

end Parcet.GroupTrace
