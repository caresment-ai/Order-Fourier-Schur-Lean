import Parcet.GroupTrace.TraceDensityCbNormProperties
import Parcet.Analysis.EquivalentFunctionNorm

/-! # The complete-matrix-functional norm as a genuine normed carrier -/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

universe uG uι
variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance densityCbSpaceClosedNormed :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := ι)) := inferInstance
local instance densityCbSpaceClosedSeminormed :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := ι)) := inferInstance
local instance densityCbSpaceClosedAddGroup :
    AddCommGroup (representedTraceDensitySpace (G := G) (ι := ι)) := inferInstance
local instance densityCbSpaceClosedModule :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := ι)) := inferInstance
local instance densityCbSpaceClosedNormedSpace :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := ι)) := inferInstance

/-- All norm and comparison fields are proved from the actual amplification supremum. -/
def representedL1CbNormData :
    EquivalentFunctionNorm (representedTraceDensitySpace (G := G) (ι := ι)) where
  value := representedL1DensityCbNorm (G := G) (ι := ι)
  nonneg := representedL1DensityCbNorm_nonneg (G := G) (ι := ι)
  add_le := representedL1DensityCbNorm_add_le (G := G) (ι := ι)
  smul_eq := representedL1DensityCbNorm_smul (G := G) (ι := ι)
  eq_zero_iff := representedL1DensityCbNorm_eq_zero_iff (G := G) (ι := ι)
  bound_to := (Fintype.card ι : ℝ) ^ 2
  bound_from := 1
  norm_le := representedTraceDensity_norm_le_cbNorm (G := G) (ι := ι)
  le_norm f := (representedL1DensityCbNorm_le_density (G := G) (ι := ι) f).trans_eq
    (one_mul ‖f‖).symm


end Parcet.GroupTrace
