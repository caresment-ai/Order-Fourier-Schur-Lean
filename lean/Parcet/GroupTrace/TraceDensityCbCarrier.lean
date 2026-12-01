import Parcet.GroupTrace.TraceDensityCbNormData
import Mathlib.Algebra.Module.ULift

/-!
# A separate carrier for the actual matrix-functional cb norm

The existing `ULift` structure supplies a genuine constructor/projection
wrapper and its inherited vector operations. Its norm here is the proved
supremum of actual amplification norms, independently of interpolation.
-/

noncomputable section
namespace Parcet.GroupTrace
open Parcet.Analysis
universe uG uι
variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

abbrev representedL1CbDensityNormedGroup :
    NormedAddCommGroup ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  densityCbSpaceClosedNormed (G := G) (ι := ι)

abbrev representedL1CbDensitySeminormedGroup :
    SeminormedAddCommGroup ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  (representedL1CbDensityNormedGroup (G := G) (ι := ι)).toSeminormedAddCommGroup

abbrev representedL1CbDensityAddCommGroup :
    AddCommGroup ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  (representedL1CbDensityNormedGroup (G := G) (ι := ι)).toAddCommGroup

abbrev representedL1CbDensityAddCommMonoid :
    AddCommMonoid ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  (representedL1CbDensityNormedGroup (G := G) (ι := ι)).toAddCommMonoid

attribute [local instance] representedL1CbDensityNormedGroup representedL1CbDensitySeminormedGroup
  representedL1CbDensityAddCommGroup representedL1CbDensityAddCommMonoid

abbrev representedL1CbDensityNormedSpace :
    NormedSpace ℂ ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  densityCbSpaceClosedNormedSpace (G := G) (ι := ι)

abbrev representedL1CbDensityModule :
    Module ℂ ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  (representedL1CbDensityNormedSpace (G := G) (ι := ι)).toModule

attribute [local instance] representedL1CbDensityNormedSpace representedL1CbDensityModule

def representedL1CbSpace (G : Type uG) [Group G]
    (ι : Type uι) [Fintype ι] [DecidableEq ι] :=
  ULift.{0} ↥(representedTraceDensitySpace (G := G) (ι := ι))

local instance (priority := 2000) representedL1CbSpaceAddCommGroup :
    AddCommGroup (representedL1CbSpace G ι) :=
  @ULift.addCommGroup ↥(representedTraceDensitySpace (G := G) (ι := ι))
    (representedL1CbDensityAddCommGroup (G := G) (ι := ι))

local instance (priority := 2000) representedL1CbSpaceAddCommMonoid :
    AddCommMonoid (representedL1CbSpace G ι) :=
  @ULift.addCommMonoid ↥(representedTraceDensitySpace (G := G) (ι := ι))
    (representedL1CbDensityAddCommMonoid (G := G) (ι := ι))

local instance (priority := 2000) representedL1CbSpaceModule :
    Module ℂ (representedL1CbSpace G ι) :=
  @ULift.module' ℂ ↥(representedTraceDensitySpace (G := G) (ι := ι)) inferInstance
    (representedL1CbDensityAddCommMonoid (G := G) (ι := ι))
    (representedL1CbDensityModule (G := G) (ι := ι))

instance (priority := 2000) representedL1CbSpaceNorm : Norm (representedL1CbSpace G ι) where
  norm x := representedL1DensityCbNorm (G := G) (ι := ι) x.down

private def representedL1CbSpaceCore : NormedSpace.Core ℂ (representedL1CbSpace G ι) where
  norm_nonneg x := representedL1DensityCbNorm_nonneg (G := G) (ι := ι) x.down
  norm_triangle x y := representedL1DensityCbNorm_add_le (G := G) (ι := ι) x.down y.down
  norm_smul c x := representedL1DensityCbNorm_smul (G := G) (ι := ι) c x.down
  norm_eq_zero_iff x := by
    change representedL1DensityCbNorm (G := G) (ι := ι) x.down = 0 ↔ x = 0
    rw [representedL1DensityCbNorm_eq_zero_iff]
    constructor
    · intro h
      exact ULift.ext _ _ h
    · intro h
      exact congrArg ULift.down h

instance (priority := 2000) representedL1CbSpaceNormedAddCommGroup :
    NormedAddCommGroup (representedL1CbSpace G ι) :=
  NormedAddCommGroup.ofCore (representedL1CbSpaceCore (G := G) (ι := ι))

instance (priority := 2000) representedL1CbSpaceSeminormedAddCommGroup :
    SeminormedAddCommGroup (representedL1CbSpace G ι) :=
  (representedL1CbSpaceNormedAddCommGroup (G := G) (ι := ι)).toSeminormedAddCommGroup

instance (priority := 2000) representedL1CbSpaceNormedSpace :
    NormedSpace ℂ (representedL1CbSpace G ι) :=
  NormedSpace.ofCore (representedL1CbSpaceCore (G := G) (ι := ι))

end Parcet.GroupTrace
