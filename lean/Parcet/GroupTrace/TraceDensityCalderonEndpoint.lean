import Parcet.GroupTrace.TraceDensityCbSpace
import Parcet.GroupTrace.TraceDensityArbitraryTests

/-!
# Concrete endpoint interfaces for the independent Calderón comparison

Both analytic directions use the same complete L1 matrix-functional space.
The inverse criterion is the defining supremum of actual amplifications;
the direct S2-weighted trace estimate follows from the proved rectangular
tests on completed densities. Neither interface assumes an L4 comparison.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- A uniform bound for the literal bounded-density amplifications controls
the norm of the independent endpoint inclusion. -/
theorem representedL1CbInclusion_bound_of_amplifications
    (F : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
      ‖representedL1EntryAmplification F X‖ ≤ K * ‖X‖) :
    ‖representedL1CbInclusion (G := G) (ι := ι) F‖ ≤ K := by
  apply (representedL1CbInclusion_norm (G := G) (ι := ι) F).trans_le
  apply (representedL1DensityCbNorm_le_iff (G := G) (ι := ι)
    (representedTraceDensityInclusion (G := G) (ι := ι) F) K).mpr
  intro k
  change ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := Fin k)
    (representedTraceDensityInclusion (G := G) (ι := ι) F)‖ ≤ K
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro X
  exact (congrArg norm (representedL1DensityAmplification_inclusion
    (G := G) (ι := ι) (κ := Fin k) F X)).trans_le (h k X)

/-- The direct S2 endpoint estimate holds for every completed density,
with the literal order R Q L required by the trace pairing. -/
theorem representedL1CbEvaluation_scalarSandwich_bound
    (y : representedL1CbSpace G ι) (L R : Matrix ι ι ℂ)
    (Q : matrixActionRange (G := G) (ι := ι)) :
    ‖representedL1CbEvaluation (G := G) (ι := ι) y
      (representedScalarSandwich (G := G) R L Q)‖ ≤
      ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖ := by
  let f := representedL1CbSpaceEquiv (G := G) (ι := ι) y
  have htest := representedL1DensityScalarSandwich_le_cbNorm (G := G) f L R
  calc
    _ = ‖(representedTraceDensityScalarSandwich (G := G) L R f :
        matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) Q‖ := rfl
    _ ≤ ‖representedTraceDensityScalarSandwich (G := G) L R f‖ * ‖Q‖ :=
      representedTraceDensitySpace_eval_bound (G := G) (ι := ι) _ Q
    _ ≤ (representedL1DensityCbNorm (G := G) (ι := ι) f *
        Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R)) * ‖Q‖ :=
      mul_le_mul_of_nonneg_right htest (norm_nonneg Q)
    _ = _ := congrArg
      (fun r : ℝ => r * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
      (representedL1CbSpace_norm (G := G) (ι := ι) y).symm

end Parcet.GroupTrace
