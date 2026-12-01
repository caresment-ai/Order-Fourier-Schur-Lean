import Parcet.Analysis.OperatorFourthMoment
import Parcet.GroupTrace.RepresentedCutMap
import Parcet.GroupTrace.TracialFourthPower
import Parcet.Recovery.SchattenFour

/-!
# Fourth-moment extraction for the concrete free-group cut

The actual bounded cut has operator endpoint `2` and tracial Hilbert
endpoint `sqrt (N + 1)`. Interpolation and the cubic dual witness give
the extraction constant `sqrt 2 * (N + 1)^(1/4)`, with every endpoint
and pairing hypothesis discharged. No Fourier support condition or
nonempty matrix-index assumption is needed.

This is a theorem on the bounded represented algebra. It does not
construct the completed noncommutative L4 space or identify cb norms.
-/

noncomputable section
namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm
open Parcet.Recovery

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

section MomentIdentifications

variable {G : Type*} [Group G] [DecidableEq G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance cutInterpolationGroupSpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance cutInterpolationGroupStarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- Cyclicity identifies the column fourth moment used by interpolation
with the previously defined row fourth moment. -/
theorem representedTraceCLM_column_fourth_moment
    (T : matrixActionRange (G := G) (ι := ι)) :
    (representedTraceCLM (G := G) (ι := ι)
      ((star T * T) * (star T * T))).re = representedTracialFourthPower T := by
  rw [representedTraceCLM_apply]
  unfold representedTracialFourthPower
  congr 1
  calc
    representedTrace ((star T * T) * (star T * T)) =
        representedTrace (star T * (T * (star T * T))) := by
      simp only [mul_assoc]
    _ = representedTrace ((T * (star T * T)) * star T) := representedTrace_mul _ _
    _ = representedTrace ((T * star T) * (T * star T)) := by
      simp only [mul_assoc]

end MomentIdentifications

/-- The fourth root of the finite trace is exactly the established S4 size. -/
theorem finiteMatrixTraceCLM_fourth_root
    {σ : Type*} [Fintype σ] (Z : Matrix σ σ ℂ) :
    Real.sqrt (Real.sqrt (finiteMatrixTraceCLM ((Z * star Z) * (Z * star Z))).re) =
      schattenFour Z := by
  rw [finiteMatrixTraceCLM_apply, schattenFour, fourthMoment_eq_trace]
  rfl

/-- The concrete D025 extraction estimate, uniform over every finite matrix
amplification, for all bounded represented elements. All analytic endpoint
and trace-pairing hypotheses have been proved for this same map. -/
theorem represented_freeCut_schattenFour_bound
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (N : ℕ) (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    schattenFour (freeRegularCut N (representedMatrix T)) ≤
      Real.sqrt 2 * Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        representedTracialFourthRoot T := by
  letI : CStarAlgebra
      (Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ) :=
    finiteMatrixCStarAlgebra
  letI : PartialOrder (matrixActionRange (G := FreeGroup α) (ι := ι)) :=
    CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (matrixActionRange (G := FreeGroup α) (ι := ι)) :=
    CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder
      (Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ) :=
    CStarAlgebra.spectralOrder _
  letI : StarOrderedRing
      (Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ) :=
    CStarAlgebra.spectralOrderedRing _
  have h := Parcet.Analysis.operator_fourth_moment_bound
    (representedFreeCutMap (α := α) (ι := ι) N)
    (representedTraceCLM (G := FreeGroup α) (ι := ι)).toLinearMap
    (finiteMatrixTraceCLM (σ := FreeWordBall α N × ι))
    finiteMatrixTraceCLM_positive finiteMatrixTraceCLM_cauchy_schwarz
    2 (Real.sqrt ((N + 1 : ℕ) : ℝ)) (by norm_num) (Real.sqrt_nonneg _)
    (representedFreeCutMap_opNorm_bound N) (representedFreeCutMap_hilbert_bound N) T
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [finiteMatrixTraceCLM_fourth_root,
    representedTraceCLM_column_fourth_moment,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa only [representedFreeCutMap_apply, representedTracialFourthRoot] using h

end Parcet.GroupTrace
