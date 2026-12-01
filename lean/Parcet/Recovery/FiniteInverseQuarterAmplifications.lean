import Parcet.Recovery.FiniteRectangularTraceFactor
import Parcet.Recovery.FiniteInverseQuarterMoments

/-!
# Genuine amplified L1 bounds for the inverse quarter family

Every finite amplification is the actual entry functional on bounded
finite matrices. Its norm bound is deduced from the rectangular S2
endpoint theorem and the proved quadratic marginal estimates.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra
local instance finiteInverseAmpOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance finiteInverseAmpStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem finitePartialTrace_rowGram_selfAdjoint
    (P : Matrix (A × ι) (A × ι) ℂ) :
    IsSelfAdjoint (scalarPartialTrace (A := A) (P * star P)) := by
  apply IsSelfAdjoint.of_nonneg
  exact scalarPartialTrace_spectral_nonneg (mul_star_self_nonneg P)

omit [Fintype κ] [DecidableEq κ] in
theorem finitePartialTrace_colGram_selfAdjoint
    (Q : Matrix (A × ι) (A × ι) ℂ) :
    IsSelfAdjoint (scalarPartialTrace (A := A) (star Q * Q)) :=
  IsSelfAdjoint.of_nonneg (scalarPartialTrace_spectral_nonneg (star_mul_self_nonneg Q))

/-- The concrete two-factor cb bound, proved uniformly at every finite level. -/
theorem finiteL1EntryAmplification_two_factor_bound
    (P Q : Matrix (A × ι) (A × ι) ℂ)
    (X : Matrix (A × κ) (A × κ) ℂ) :
    ‖finiteL1EntryAmplification (P * Q) X‖ ≤
      (Real.sqrt ‖scalarPartialTrace (A := A) (P * star P)‖ *
        Real.sqrt ‖scalarPartialTrace (A := A) (star Q * Q)‖) * ‖X‖ := by
  apply (finiteL1EntryAmplification_bound_iff_traceDensity_tests
    (A := A) (ι := ι) (κ := κ) (P * Q) _
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr ?_ X
  intro A B
  exact finiteTraceFunctional_rectangular_bound_of_marginals A B P Q
    (norm_nonneg _) (norm_nonneg _)
    (selfAdjoint_le_complex_norm_smul_one (finitePartialTrace_rowGram_selfAdjoint P))
    (selfAdjoint_le_complex_norm_smul_one (finitePartialTrace_colGram_selfAdjoint Q))

/-- The regularized right endpoint is bounded in every genuine L1
amplification by the same scalar continuous cost. -/
theorem finiteInverseQuarterFamily_amplification_bound
    (a b : Matrix ι ι ℂ) (U : Matrix (A × ι) (A × ι) ℂ)
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (hz : z.re = 1)
    (X : Matrix (A × κ) (A × κ) ℂ) :
    ‖finiteL1EntryAmplification
      (inverseQuarterFamily (scalarBlockLift (A := A) (CFC.log a))
        (scalarBlockLift (A := A) (CFC.log b)) U δ z) X‖ ≤
      finiteInverseQuarterCost a b U δ * ‖X‖ := by
  rw [inverseQuarterFamily_factor _ _ U hδ]
  have h := finiteL1EntryAmplification_two_factor_bound
    (inverseQuarterLeftFactor (scalarBlockLift (A := A) (CFC.log a)) U δ z)
    (inverseQuarterRightFactor (scalarBlockLift (A := A) (CFC.log b)) U δ z) X
  rw [finiteInverseLeftFactor_marginal_norm a U hδ z hz,
    finiteInverseRightFactor_marginal_norm b U δ z hz] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (norm_nonneg X))

end Parcet.Recovery
