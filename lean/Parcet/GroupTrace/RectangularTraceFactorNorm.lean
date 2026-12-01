import Parcet.GroupTrace.RectangularTraceFactorCore
import Parcet.GroupTrace.RepresentedTraceDensity
import Parcet.Analysis.MatrixTraceCongruence

/-! # Genuine operator-dual S2 tests from rectangular quadratic factors -/

noncomputable section
namespace Parcet.GroupTrace
open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] rectangularTraceFactorRangeCStar rectangularTraceFactorRangeSemigroup
  rectangularTraceFactorRangeStarMul rectangularTraceFactorRangeModule
  rectangularTraceFactorRangeGroup rectangularTraceFactorRangeSeminormed
  rectangularTraceFactorRangeSpace rectangularTraceFactorOrder rectangularTraceFactorStarOrder
  rectangularTraceFactorScalarOrder rectangularTraceFactorScalarStarOrder
  rectangularTraceFactorOperatorRealSMul

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance rectangularTraceNormDualGroup :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) := inferInstance
local instance rectangularTraceNormDualSeminormed :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) :=
  rectangularTraceNormDualGroup.toSeminormedAddCommGroup
local instance rectangularTraceNormDualNorm :
    Norm (matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) :=
  rectangularTraceNormDualGroup.toNorm

theorem representedTraceFunctional_rectangular_two_factor_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (P Q : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceDensityFunctional (G := G) (ι := κ) (representedScalarSandwich (G := G) A B (P * Q))‖ ≤
      Real.sqrt (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) A A.conjTranspose (P * star P))).re *
        Real.sqrt (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) B.conjTranspose B (star Q * Q))).re := by
  refine ContinuousLinearMap.opNorm_le_bound
    (representedTraceDensityFunctional (G := G) (ι := κ)
      (representedScalarSandwich (G := G) A B (P * Q)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  intro Y
  rw [representedTraceDensityFunctional_apply]
  have h := representedScalarSandwich_two_factor_trace_bound A B P Q Y
  exact h.trans_eq (by ring)

/-- Genuine rectangular S2 tests from scalar row and column marginal bounds. -/
theorem representedTraceFunctional_rectangular_bound_of_marginals
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (P Q : matrixActionRange (G := G) (ι := ι)) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : representedScalarPartialTrace (G := G) (ι := ι) (P * star P) ≤ (p : ℂ) • 1)
    (hQ : representedScalarPartialTrace (G := G) (ι := ι) (star Q * Q) ≤ (q : ℂ) • 1) :
    ‖representedTraceDensityFunctional (G := G) (ι := κ) (representedScalarSandwich (G := G) A B (P * Q))‖ ≤
      (Real.sqrt p * Real.sqrt q) * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  have hPt := matrix_trace_congruence_le_scalar (representedScalarPartialTrace (G := G) (ι := ι) (P * star P)) A p hP
  have hQt := matrix_trace_congruence_le_scalar (representedScalarPartialTrace (G := G) (ι := ι) (star Q * Q))
    B.conjTranspose q hQ
  rw [frobeniusSq_conjTranspose] at hQt
  have hP' : (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) A A.conjTranspose (P * star P))).re ≤
      p * frobeniusSq A := by
    rw [← representedScalarPartialTrace_trace, representedScalarPartialTrace_representedScalarSandwich]
    exact hPt
  have hQ' : (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) B.conjTranspose B (star Q * Q))).re ≤
      q * frobeniusSq B := by
    rw [← representedScalarPartialTrace_trace, representedScalarPartialTrace_representedScalarSandwich]
    simpa only [Matrix.conjTranspose_conjTranspose] using hQt
  calc
    _ ≤ Real.sqrt (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) A A.conjTranspose (P * star P))).re *
        Real.sqrt (representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) B.conjTranspose B (star Q * Q))).re :=
      representedTraceFunctional_rectangular_two_factor_bound A B P Q
    _ ≤ Real.sqrt (p * frobeniusSq A) * Real.sqrt (q * frobeniusSq B) :=
      mul_le_mul (Real.sqrt_le_sqrt hP') (Real.sqrt_le_sqrt hQ')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hp, Real.sqrt_mul hq]; ring

end Parcet.GroupTrace
