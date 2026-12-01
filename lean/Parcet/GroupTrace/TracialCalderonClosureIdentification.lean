import Parcet.GroupTrace.TracialCalderonCoreMap
import Parcet.GroupTrace.TracialSandwichRealizationEquiv

/-! # Isometric realization in the full independent Calderón quotient -/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedRing
  calderonDirectRangeNormedGroup calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexNormedAlgebra calderonDirectRangeComplexModule
  calderonDirectRangeComplexNormedSpace calderonDirectDualNormedGroup
  calderonDirectDualSeminormedGroup calderonDirectDualComplexNormedSpace
  calderonDirectL4NormedGroup calderonDirectL4SeminormedGroup calderonDirectL4Norm
  calderonDirectL4ComplexModule calderonDirectL4ComplexNormedSpace
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] representedTracialCalderonNormedGroup
  representedTracialCalderonSeminormedGroup representedTracialCalderonAddCommGroup
  representedTracialCalderonAddCommMonoid representedTracialCalderonNorm
  representedTracialCalderonNormedSpace representedTracialCalderonModule
  representedTracialCalderonComplete

attribute [local instance] sandwichRealizationCompletionModule

/-- The isometric realization as an element of the full independent quotient. -/
noncomputable def representedTracialCalderonEmbedding :
    representedTracialL4SandwichSpace G ι →ₗᵢ[ℂ] representedTracialCalderonSpace G ι :=
  (@representedSandwichRealizationIsometry G ι (representedTracialCalderonSpace G ι)
    inferInstance inferInstance inferInstance inferInstance
    (representedTracialCalderonNormedGroup (G := G) (ι := ι))
    (representedTracialCalderonNormedSpace (G := G) (ι := ι))
    (representedTracialCalderonComplete (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear_norm (G := G) (ι := ι)))

/-- The completed realization agrees literally with the bounded-core inclusion. -/
theorem representedTracialCalderonEmbedding_inclusion
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialCalderonEmbedding (G := G) (ι := ι)
      ((representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).symm
        (representedTracialL4Inclusion (G := G) (ι := ι) X)) =
      calderonCore (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ) X :=
  @representedSandwichRealizationIsometry_inclusion G ι
    (representedTracialCalderonSpace G ι)
    inferInstance inferInstance inferInstance inferInstance
    (representedTracialCalderonNormedGroup (G := G) (ι := ι))
    (representedTracialCalderonNormedSpace (G := G) (ι := ι))
    (representedTracialCalderonComplete (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear (G := G) (ι := ι))
    (representedTracialCalderonCoreLinear_norm (G := G) (ι := ι)) X

end Parcet.GroupTrace
