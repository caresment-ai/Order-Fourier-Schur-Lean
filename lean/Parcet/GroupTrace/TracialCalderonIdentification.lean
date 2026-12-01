import Parcet.GroupTrace.TracialCalderonDualFunctional
import Parcet.Analysis.CalderonQuotientMaps

/-!
# The entire independent Calderón quotient is the completed fourth matrix space

Every actual family value has an L4 representative by the proved reverse
trace duality. The continuous pairing formula and injectivity of Calderón
evaluation then identify that representative with its full quotient class.
Consequently the core is dense in the entire quotient and the isometric
realization is surjective; no core closure is substituted for that quotient.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedGroup
  calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexModule calderonDirectRangeComplexNormedSpace
  calderonDirectDualNormedGroup calderonDirectDualSeminormedGroup
  calderonDirectDualComplexNormedSpace

attribute [local instance] calderonDirectRangeNormedRing calderonDirectRangeComplexNormedAlgebra
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

attribute [local instance] representedTracialCalderonNormedGroup
  representedTracialCalderonSeminormedGroup representedTracialCalderonAddCommGroup
  representedTracialCalderonAddCommMonoid representedTracialCalderonNorm
  representedTracialCalderonNormedSpace representedTracialCalderonModule
  representedTracialCalderonComplete

attribute [local instance] sandwichRealizationCompletionModule

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- Evaluation of the literal quotient value against one bounded operator. -/
noncomputable def representedTracialCalderonBoundedTest
    (Q : matrixActionRange (G := G) (ι := ι)) :
    representedTracialCalderonSpace G ι →L[ℂ] ℂ :=
  calderonQuotientTest
    (E₀ := ↥(matrixActionRange (G := G) (ι := ι)))
    (E₁ := representedL1CbSpace G ι) (F := ℂ)
    (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)
    ((representedL1CbEvaluation (G := G) (ι := ι)).flip Q)

theorem representedTracialCalderonBoundedTest_core
    (Q X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialCalderonBoundedTest (G := G) (ι := ι) Q
        (representedTracialCalderonCoreLinear (G := G) (ι := ι) X) =
      representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion (G := G) (ι := ι) Q)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) :=
  (calderonQuotientTest_core
    (E₀ := ↥(matrixActionRange (G := G) (ι := ι)))
    (E₁ := representedL1CbSpace G ι) (F := ℂ)
    (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)
    ((representedL1CbEvaluation (G := G) (ι := ι)).flip Q) X).trans
    ((representedL1CbEvaluation_inclusion (G := G) (ι := ι) X Q).trans
      ((representedTrace_mul (G := G) (ι := ι) X Q).trans
        (representedTracialFourThirdsTraceMap_inclusion_apply
          (G := G) (ι := ι) Q X).symm))

/-- The continuous realization underlying the isometry. -/
noncomputable def representedTracialCalderonRealization :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialCalderonSpace G ι :=
  @representedSandwichRealization G ι (representedTracialCalderonSpace G ι)
    inferInstance inferInstance inferInstance inferInstance
    (representedTracialCalderonNormedGroup (G := G) (ι := ι))
    (representedTracialCalderonNormedSpace (G := G) (ι := ι))
    (representedTracialCalderonComplete (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear_norm (G := G) (ι := ι))

/-- The completed realization preserves all bounded trace tests. -/
theorem representedTracialCalderonRealization_pairing
    (x : representedTracialL4Completion (G := G) (ι := ι))
    (Q : matrixActionRange (G := G) (ι := ι)) :
    representedTracialCalderonBoundedTest (G := G) (ι := ι) Q
        (representedTracialCalderonRealization (G := G) (ι := ι) x) =
      representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion (G := G) (ι := ι) Q) x :=
  @representedSandwichRealization_commutes G ι (representedTracialCalderonSpace G ι) ℂ
    inferInstance inferInstance inferInstance inferInstance
    (representedTracialCalderonNormedGroup (G := G) (ι := ι))
    (representedTracialCalderonNormedSpace (G := G) (ι := ι))
    (representedTracialCalderonComplete (G := G) (ι := ι))
    inferInstance inferInstance
    (representedTracialCalderonCoreLinear (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear_norm (G := G) (ι := ι))
    (representedTracialCalderonBoundedTest (G := G) (ι := ι) Q)
    (representedTracialFourThirdsTraceMap (G := G) (ι := ι)
      (representedTracialFourThirdsInclusion (G := G) (ι := ι) Q))
    (representedTracialCalderonBoundedTest_core (G := G) (ι := ι) Q) x

/-- The L4 representative of any admissible family realizes its actual quotient class. -/
theorem representedTracialCalderonFamilyL4Representative_class
    (f : CalderonFamily (representedL1CbInclusion (G := G) (ι := ι))) :
    representedTracialCalderonRealization (G := G) (ι := ι)
        (representedTracialCalderonFamilyL4Representative (G := G) (ι := ι) f) =
      calderonClass (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ) f := by
  apply calderonQuotient_eq_of_tests
    (E₀ := ↥(matrixActionRange (G := G) (ι := ι)))
    (E₁ := representedL1CbSpace G ι)
    (A := ↥(matrixActionRange (G := G) (ι := ι)))
    (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)
    (representedL1CbEvaluation (G := G) (ι := ι))
    (representedL1CbEvaluation_injective (G := G) (ι := ι))
  intro Q
  exact (representedTracialCalderonRealization_pairing (G := G) (ι := ι)
    (representedTracialCalderonFamilyL4Representative (G := G) (ι := ι) f) Q).trans
    ((representedTracialCalderonFamilyL4Representative_pairing (G := G) (ι := ι) f Q).trans
      (calderonQuotientTest_class
        (E₀ := ↥(matrixActionRange (G := G) (ι := ι)))
        (E₁ := representedL1CbSpace G ι) (F := ℂ)
        (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)
        ((representedL1CbEvaluation (G := G) (ι := ι)).flip Q) f).symm)

/-- The isometric realization is onto the entire, independently constructed quotient. -/
theorem representedTracialCalderonEmbedding_surjective :
    Function.Surjective (representedTracialCalderonEmbedding (G := G) (ι := ι)) := by
  intro u
  obtain ⟨f, hf⟩ := Quotient.exists_rep u
  refine ⟨(representedTracialL4SandwichSpaceEquiv (G := G) (ι := ι)).symm
    (representedTracialCalderonFamilyL4Representative (G := G) (ι := ι) f), ?_⟩
  exact (representedTracialCalderonFamilyL4Representative_class (G := G) (ι := ι) f).trans hf

/-- Exact identification with the full Calderón space of the two actual endpoints. -/
noncomputable def representedTracialCalderonEquiv :
    representedTracialL4SandwichSpace G ι ≃ₗᵢ[ℂ] representedTracialCalderonSpace G ι :=
  LinearIsometryEquiv.ofSurjective
    (representedTracialCalderonEmbedding (G := G) (ι := ι))
    (representedTracialCalderonEmbedding_surjective (G := G) (ι := ι))

/-- The full equivalence preserves the original bounded operator at the interpolation point. -/
theorem representedTracialCalderonEquiv_inclusion
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialCalderonEquiv (G := G) (ι := ι)
      ((representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).symm
        (representedTracialL4Inclusion (G := G) (ι := ι) X)) =
      calderonCore (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ) X :=
  representedTracialCalderonEmbedding_inclusion (G := G) (ι := ι) X

/-- The completed matrix norm is exactly the independent Calderón quotient norm. -/
theorem representedTracialCalderonEquiv_norm
    (x : representedTracialL4SandwichSpace G ι) :
    ‖representedTracialCalderonEquiv (G := G) (ι := ι) x‖ =
      representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι) x) :=
  (representedTracialCalderonEquiv (G := G) (ι := ι)).norm_map x

end Parcet.GroupTrace
