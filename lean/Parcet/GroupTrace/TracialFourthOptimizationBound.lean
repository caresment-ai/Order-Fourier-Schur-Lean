import Parcet.GroupTrace.TracialFourthGradientMargins
import Parcet.GroupTrace.TracialL4SandwichTopology

/-!
# Exact sandwich control of the scalar optimization value

The proved row-margin identity and Euler trace identity identify the
objective with the actual fourth sandwich moment. Positive fourth-unit
weights have eighth-unit square roots, hence the stationary value is
bounded by the genuine sandwich fourth power plus an explicit error.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance fourthOptimizationBoundCStar :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundNormed :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundSeminormed :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundSpace :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule

local instance fourthOptimizationBoundMonoid :
    Monoid (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationBoundStarMul :
    StarMul (matrixActionRange (G := G) (ι := ι)) := inferInstance

omit [DecidableEq G] in
private theorem representedFourthPower_trace_square
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthPower T = (representedTrace ((T * star T) ^ 2)).re := by
  rw [representedTracialFourthPower, pow_two]

/-- The objective is exactly the actual completed sandwich fourth power. -/
theorem representedFourthOptimizationObjective_eq_sandwich_norm_pow_four
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    representedFourthOptimizationObjective Y C D =
      ‖representedTracialL4ScalarSandwich (G := G) hC.sqrt hD.sqrt
        (representedTracialL4Inclusion Y)‖ ^ 4 := by
  rw [representedTracialL4ScalarSandwich_inclusion (G := G) hC.sqrt hD.sqrt Y,
    representedTracialL4Inclusion_norm (G := G) (ι := ι)
      (representedScalarSandwich (G := G) hC.sqrt hD.sqrt Y),
    representedTracialFourthRoot_pow_four (G := G) (ι := ι)
      (representedScalarSandwich (G := G) hC.sqrt hD.sqrt Y),
    representedFourthPower_trace_square (G := G) (ι := ι)]
  let U := representedScalarSandwich (G := G) hC.sqrt hD.sqrt Y
  rw [← representedScalarPartialTrace_trace (G := G) (ι := ι) ((U * star U) ^ 2)]
  have hm := representedFourthSandwich_row_margin_eq (G := G) (ι := ι) Y C D
    hC.sqrt hD.sqrt hC.posSemidef_sqrt.isHermitian hD.posSemidef_sqrt.isHermitian
    hC.sqrt_mul_self hD.sqrt_mul_self
  rw [hm]
  have ht : Matrix.trace (hC.sqrt * representedFourthLeftGradient Y C D * hC.sqrt) =
      Matrix.trace (C * representedFourthLeftGradient Y C D) := by
    calc
      _ = Matrix.trace (hC.sqrt * (hC.sqrt * representedFourthLeftGradient Y C D)) :=
        Matrix.trace_mul_comm (hC.sqrt * representedFourthLeftGradient Y C D) hC.sqrt
      _ = Matrix.trace ((hC.sqrt * hC.sqrt) * representedFourthLeftGradient Y C D) := by
        rw [Matrix.mul_assoc]
      _ = _ := by rw [hC.sqrt_mul_self]
  rw [ht]
  exact (representedFourthLeftGradient_euler (G := G) (ι := ι) Y C D).symm

omit [Group G] [DecidableEq G] in
/-- Scalar square roots of positive fourth-unit weights have actual eighth norm one. -/
theorem positiveFourthSphere_schattenEight_sqrt {C : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) : schattenEight hC.1.sqrt = 1 := by
  rw [schattenEight, rowGram, hC.1.posSemidef_sqrt.isHermitian.eq,
    hC.1.sqrt_mul_self, hC.2, Real.sqrt_one]

/-- The unregularized maximum is at most the fourth power of the actual sandwich norm. -/
theorem representedFourthOptimizationObjective_le_sandwich_pow_four
    (Y : matrixActionRange (G := G) (ι := ι)) {C D : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι) :
    representedFourthOptimizationObjective Y C D ≤
      representedTracialL4SandwichNorm (representedTracialL4Inclusion Y) ^ 4 := by
  rw [representedFourthOptimizationObjective_eq_sandwich_norm_pow_four Y C D hC.1 hD.1]
  have h := representedTracialL4SandwichNorm_bound (G := G) (ι := ι)
    (representedTracialL4Inclusion Y) hC.1.sqrt hD.1.sqrt
  rw [positiveFourthSphere_schattenEight_sqrt hC,
    positiveFourthSphere_schattenEight_sqrt hD, mul_one, mul_one] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 4

/-- The stationary value has an explicit error tending to zero with the regularization. -/
theorem representedFourthOptimizationObjective_regularized_bound
    (Y : matrixActionRange (G := G) (ι := ι)) {C D : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι)
    (ε : ℝ) (hε : 0 ≤ ε) :
    representedFourthOptimizationObjective Y C D +
        (ε / 2) * (Matrix.trace C).re * (Matrix.trace D).re ≤
      representedTracialL4SandwichNorm (representedTracialL4Inclusion Y) ^ 4 +
        (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 := by
  have ht : (Matrix.trace C).re * (Matrix.trace D).re ≤ ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 := by
    simpa only [pow_two] using mul_le_mul
      (positiveFourthSphere_trace_le hC) (positiveFourthSphere_trace_le hD)
      (positiveFourthSphere_trace_pos hD).le (norm_nonneg (finiteMatrixTraceCLM (σ := ι)))
  have he := mul_le_mul_of_nonneg_left ht (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc] at he
  exact add_le_add (representedFourthOptimizationObjective_le_sandwich_pow_four Y hC hD) he

/-- The named stationary value obeys the same concrete vanishing-error bound. -/
theorem representedFourthRegularizedLambda_le_sandwich
    (Y : matrixActionRange (G := G) (ι := ι)) {C D : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι)
    (ε : ℝ) (hε : 0 ≤ ε) :
    representedFourthRegularizedLambda Y C D ε ≤
      representedTracialL4SandwichNorm (representedTracialL4Inclusion Y) ^ 4 +
        (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 :=
  representedFourthOptimizationObjective_regularized_bound Y hC hD ε hε

end Parcet.GroupTrace
