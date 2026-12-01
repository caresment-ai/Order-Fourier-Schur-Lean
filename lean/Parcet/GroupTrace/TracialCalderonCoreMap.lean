import Parcet.GroupTrace.TracialCalderonCoreIdentification
import Parcet.Analysis.CalderonSpaceInstances

/-!
# The coherent quotient structures and its bounded-core linear map

Every structure is inherited from the literal Calderón quotient. The
bounded-core map has exactly the completed fourth matrix norm.
-/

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

noncomputable abbrev representedTracialCalderonNormedGroup :
    NormedAddCommGroup (representedTracialCalderonSpace G ι) :=
  calderonQuotientNormedGroup
    (E₀ := ↥(matrixActionRange (G := G) (ι := ι))) (E₁ := representedL1CbSpace G ι)
    (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)

attribute [local instance] representedTracialCalderonNormedGroup

noncomputable abbrev representedTracialCalderonSeminormedGroup :
    SeminormedAddCommGroup (representedTracialCalderonSpace G ι) :=
  (representedTracialCalderonNormedGroup (G := G) (ι := ι)).toSeminormedAddCommGroup

attribute [local instance] representedTracialCalderonSeminormedGroup

noncomputable abbrev representedTracialCalderonAddCommGroup :
    AddCommGroup (representedTracialCalderonSpace G ι) :=
  (representedTracialCalderonNormedGroup (G := G) (ι := ι)).toAddCommGroup

attribute [local instance] representedTracialCalderonAddCommGroup

noncomputable abbrev representedTracialCalderonAddCommMonoid :
    AddCommMonoid (representedTracialCalderonSpace G ι) :=
  (representedTracialCalderonNormedGroup (G := G) (ι := ι)).toAddCommMonoid

attribute [local instance] representedTracialCalderonAddCommMonoid

noncomputable abbrev representedTracialCalderonNorm :
    Norm (representedTracialCalderonSpace G ι) :=
  (representedTracialCalderonNormedGroup (G := G) (ι := ι)).toNorm

attribute [local instance] representedTracialCalderonNorm

noncomputable abbrev representedTracialCalderonNormedSpace :
    @NormedSpace ℂ (representedTracialCalderonSpace G ι) inferInstance
      (representedTracialCalderonNormedGroup (G := G) (ι := ι)).toSeminormedAddCommGroup :=
  calderonQuotientNormedSpace
    (E₀ := ↥(matrixActionRange (G := G) (ι := ι))) (E₁ := representedL1CbSpace G ι)
    (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)

attribute [local instance] representedTracialCalderonNormedSpace

noncomputable abbrev representedTracialCalderonModule :
    Module ℂ (representedTracialCalderonSpace G ι) :=
  (representedTracialCalderonNormedSpace (G := G) (ι := ι)).toModule

attribute [local instance] representedTracialCalderonModule

local instance representedTracialCalderonComplete :
    CompleteSpace (representedTracialCalderonSpace G ι) :=
  calderonQuotientComplete
    (E₀ := ↥(matrixActionRange (G := G) (ι := ι))) (E₁ := representedL1CbSpace G ι)
    (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)

/-- The independently defined bounded-core map into the full quotient. -/
noncomputable def representedTracialCalderonCoreLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] representedTracialCalderonSpace G ι :=
  calderonCoreLinear (representedL1CbInclusion (G := G) (ι := ι)) (1 / 4 : ℂ)

theorem representedTracialCalderonCoreLinear_norm
    (X : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialCalderonCoreLinear (G := G) (ι := ι) X‖ =
      representedTracialL4SandwichNorm (G := G) (ι := ι)
        (representedTracialL4Inclusion (G := G) (ι := ι) X) :=
  representedTracialCalderonCore_norm (G := G) (ι := ι) X


end Parcet.GroupTrace
