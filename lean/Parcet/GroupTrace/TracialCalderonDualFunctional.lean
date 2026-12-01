import Parcet.GroupTrace.TracialCalderonClosureIdentification
import Parcet.GroupTrace.TracialL4FullDual
import Parcet.Analysis.CalderonDualTraceBound

/-!
# Every actual Calderón value defines an Lq functional

The analytic dual tests apply to arbitrary admissible families. Their
four-thirds moment bound extends the endpoint evaluation to the concrete
completed Lq space. The proved reverse trace duality supplies an L4
representative, without a density premise for the Calderón quotient.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedGroup
  calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexModule calderonDirectRangeComplexNormedSpace
  calderonDirectRangeOrder calderonDirectRangeStarOrder calderonDirectRangeOrderedAdd
  calderonDirectDualNormedGroup calderonDirectDualSeminormedGroup
  calderonDirectDualComplexNormedSpace

attribute [local instance] calderonDirectRangeNormedRing calderonDirectRangeComplexNormedAlgebra
  calderonDirectL4NormedGroup calderonDirectL4SeminormedGroup calderonDirectL4Norm
  calderonDirectL4ComplexModule calderonDirectL4ComplexNormedSpace
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

attribute [local instance] representedTracialCalderonNormedGroup
  representedTracialCalderonSeminormedGroup representedTracialCalderonAddCommGroup
  representedTracialCalderonAddCommMonoid representedTracialCalderonNorm
  representedTracialCalderonNormedSpace representedTracialCalderonModule
  representedTracialCalderonComplete

attribute [local instance] sandwichRealizationCompletionModule

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- A finite Lq-continuity constant for evaluation of an arbitrary family. -/
theorem representedTracialCalderonFamily_pairing_bound
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι)))
    (Z : matrixActionRange (G := G) (ι := ι)) :
    ‖representedL1CbEvaluation (G := G) (ι := ι)
        (calderonEvaluation (representedL1CbInclusion (G := G) (ι := ι))
          (1 / 4 : ℂ) f) Z‖ ≤
      (‖representedL1CbEvaluation (G := G) (ι := ι)‖ ^ (1 / 4 : ℝ) * ‖f‖) *
        representedTracialFourThirdsRoot (G := G) (ι := ι) Z := by
  have h := calderonFamily_dualTraceMoment_bound
    (A := ↥(matrixActionRange (G := G) (ι := ι)))
    (E₁ := representedL1CbSpace G ι)
    (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι))
    (representedL1CbInclusion (G := G) (ι := ι))
    (representedL1CbEvaluation (G := G) (ι := ι))
    (representedL1CbEvaluation_inclusion (G := G) (ι := ι)) f Z
  have hroot : (dualTraceMoment
      (representedTraceCLM (G := G) (ι := ι)).toLinearMap Z 0) ^ (3 / 4 : ℝ) =
      representedTracialFourThirdsRoot (G := G) (ι := ι) Z :=
    (congrArg (fun W : matrixActionRange (G := G) (ι := ι) =>
      (dualTraceMoment (representedTraceCLM (G := G) (ι := ι)).toLinearMap W 0) ^
        (3 / 4 : ℝ)) (star_star Z)).symm.trans
      ((representedTracialFourThirdsRoot_rpow_moment (G := G) (ι := ι) (star Z)).symm.trans
        (representedTracialFourThirdsRoot_star (G := G) (ι := ι) Z))
  exact h.trans_eq ((congrArg (fun r : ℝ =>
    r * ‖representedL1CbEvaluation (G := G) (ι := ι)‖ ^ (1 / 4 : ℝ) * ‖f‖) hroot).trans
    (by ring))

/-- The actual endpoint functional, restricted to the copied Lq core. -/
noncomputable def representedTracialCalderonDualCoreLinear
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι))) :
    representedTracialFourThirdsCore G ι →ₗ[ℂ] ℂ :=
  (representedL1CbEvaluation (G := G) (ι := ι)
    (calderonEvaluation (representedL1CbInclusion (G := G) (ι := ι))
      (1 / 4 : ℂ) f)).toLinearMap.comp
        (WithLp.linearEquiv (4 / 3) ℂ
          (matrixActionRange (G := G) (ι := ι))).toLinearMap

/-- The dual test estimate supplies continuity in the genuine fractional trace norm. -/
noncomputable def representedTracialCalderonDualCore
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι))) :
    representedTracialFourThirdsCore G ι →L[ℂ] ℂ :=
  (representedTracialCalderonDualCoreLinear (G := G) (ι := ι) f).mkContinuous
    (‖representedL1CbEvaluation (G := G) (ι := ι)‖ ^ (1 / 4 : ℝ) * ‖f‖)
    (fun Z =>
      (representedTracialCalderonFamily_pairing_bound (G := G) (ι := ι) f
        ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Z)).trans_eq
        (congrArg (fun r : ℝ =>
          (‖representedL1CbEvaluation (G := G) (ι := ι)‖ ^ (1 / 4 : ℝ) * ‖f‖) * r)
          (representedTracialFourThirdsCore_norm_moment (G := G) (ι := ι) Z).symm))

/-- The continuous trace functional on the whole Lq completion. -/
noncomputable def representedTracialCalderonFamilyDualFunctional
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι))) :
    NormedSpace.Dual ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (representedTracialCalderonDualCore (G := G) (ι := ι) f).extend
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

/-- Extension retains evaluation against every bounded represented operator. -/
theorem representedTracialCalderonFamilyDualFunctional_inclusion
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι)))
    (Z : matrixActionRange (G := G) (ι := ι)) :
    representedTracialCalderonFamilyDualFunctional (G := G) (ι := ι) f
        (representedTracialFourThirdsInclusion (G := G) (ι := ι) Z) =
      representedL1CbEvaluation (G := G) (ι := ι)
        (calderonEvaluation (representedL1CbInclusion (G := G) (ι := ι))
          (1 / 4 : ℂ) f) Z :=
  ContinuousLinearMap.extend_eq (representedTracialCalderonDualCore (G := G) (ι := ι) f)
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))).symm Z)

/-- The concrete L4 representative supplied by proved reverse trace duality. -/
noncomputable def representedTracialCalderonFamilyL4Representative
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι))) :
    representedTracialL4Completion (G := G) (ι := ι) :=
  (representedTracialL4FullDualEquiv (G := G) (ι := ι)).symm
    (representedTracialCalderonFamilyDualFunctional (G := G) (ι := ι) f)

/-- The represented L4 element agrees with the arbitrary family on all bounded tests. -/
theorem representedTracialCalderonFamilyL4Representative_pairing
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι)))
    (Z : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion (G := G) (ι := ι) Z)
        (representedTracialCalderonFamilyL4Representative (G := G) (ι := ι) f) =
      representedL1CbEvaluation (G := G) (ι := ι)
        (calderonEvaluation (representedL1CbInclusion (G := G) (ι := ι))
          (1 / 4 : ℂ) f) Z :=
  (representedTracialL4FullDualEquiv_symm_pairing (G := G) (ι := ι)
    (representedTracialCalderonFamilyDualFunctional (G := G) (ι := ι) f)
    (representedTracialFourThirdsInclusion (G := G) (ι := ι) Z)).trans
    (representedTracialCalderonFamilyDualFunctional_inclusion (G := G) (ι := ι) f Z)

end Parcet.GroupTrace
