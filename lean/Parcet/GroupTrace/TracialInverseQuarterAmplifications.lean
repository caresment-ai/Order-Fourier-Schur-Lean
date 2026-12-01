import Parcet.GroupTrace.RectangularTraceFactorNorm
import Parcet.GroupTrace.TracialInverseQuarterMoments
import Parcet.GroupTrace.TracialMatrixL1Endpoint

/-!
# Genuine amplified L1 bounds for the inverse quarter family

Every finite amplification is the actual entry functional on bounded
group matrices. Its norm bound is deduced from the rectangular S2
endpoint theorem and the proved quadratic marginal estimates.
-/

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

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem representedPartialTrace_rowGram_selfAdjoint
    (P : matrixActionRange (G := G) (ι := ι)) :
    IsSelfAdjoint (representedScalarPartialTrace (G := G) (ι := ι) (P * star P)) := by
  have h := representedScalarPartialTrace_star_mul_self_posSemidef (G := G) (ι := ι) (star P)
  simpa only [star_star] using h.isHermitian.eq

omit [Fintype κ] [DecidableEq κ] in
theorem representedPartialTrace_colGram_selfAdjoint
    (Q : matrixActionRange (G := G) (ι := ι)) :
    IsSelfAdjoint (representedScalarPartialTrace (G := G) (ι := ι) (star Q * Q)) :=
  (representedScalarPartialTrace_star_mul_self_posSemidef (G := G) (ι := ι) Q).isHermitian.eq

/-- The concrete two-factor cb bound, proved uniformly at every finite level. -/
theorem representedL1EntryAmplification_two_factor_bound
    (P Q : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    ‖representedL1EntryAmplification (P * Q) X‖ ≤
      (Real.sqrt ‖representedScalarPartialTrace (G := G) (ι := ι) (P * star P)‖ *
        Real.sqrt ‖representedScalarPartialTrace (G := G) (ι := ι) (star Q * Q)‖) * ‖X‖ := by
  apply (representedL1EntryAmplification_bound_iff_traceDensity_tests
    (G := G) (ι := ι) (κ := κ) (P * Q) _
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr ?_ X
  intro A B
  exact representedTraceFunctional_rectangular_bound_of_marginals A B P Q
    (norm_nonneg _) (norm_nonneg _)
    (selfAdjoint_le_complex_norm_smul_one (representedPartialTrace_rowGram_selfAdjoint P))
    (selfAdjoint_le_complex_norm_smul_one (representedPartialTrace_colGram_selfAdjoint Q))

/-- The regularized right endpoint is bounded in every genuine L1
amplification by the same scalar continuous cost. -/
theorem representedInverseQuarterFamily_amplification_bound
    (a b : Matrix ι ι ℂ) (U : matrixActionRange (G := G) (ι := ι))
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (hz : z.re = 1)
    (X : matrixActionRange (G := G) (ι := κ)) :
    ‖representedL1EntryAmplification
      (inverseQuarterFamily (representedScalarMatrix (G := G) (CFC.log a))
        (representedScalarMatrix (G := G) (CFC.log b)) U δ z) X‖ ≤
      representedInverseQuarterCost a b U δ * ‖X‖ := by
  rw [inverseQuarterFamily_factor _ _ U hδ]
  have h := representedL1EntryAmplification_two_factor_bound
    (inverseQuarterLeftFactor (representedScalarMatrix (G := G) (CFC.log a)) U δ z)
    (inverseQuarterRightFactor (representedScalarMatrix (G := G) (CFC.log b)) U δ z) X
  rw [representedInverseLeftFactor_marginal_norm a U hδ z hz,
    representedInverseRightFactor_marginal_norm b U δ z hz] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (norm_nonneg X))

end Parcet.GroupTrace
