import Parcet.GroupTrace.TraceDensityCbSeparation

/-! # Norm axioms for the supremum of the actual amplifications -/

noncomputable section
namespace Parcet.GroupTrace

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

local instance densityPropertiesRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityPropertiesRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityPropertiesRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityPropertiesRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityPropertiesRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityPropertiesClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityPropertiesClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityPropertiesClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityPropertiesClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

theorem representedL1DensityCbNorm_add_le
    (f g : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityCbNorm (G := G) (ι := ι) (f + g) ≤
      representedL1DensityCbNorm (G := G) (ι := ι) f +
        representedL1DensityCbNorm (G := G) (ι := ι) g := by
  apply (representedL1DensityCbNorm_le_iff_normalized_tests (G := G) (ι := ι) (f + g) _
    (add_nonneg (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) f)
      (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) g))).mpr
  intro k A B hA hB
  have hf := (representedL1DensityCbNorm_le_iff_normalized_tests (G := G) (ι := ι) f _
    (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) f)).mp le_rfl k A B hA hB
  have hg := (representedL1DensityCbNorm_le_iff_normalized_tests (G := G) (ι := ι) g _
    (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) g)).mp le_rfl k A B hA hB
  have he := congrArg (fun z : representedTraceDensitySpace (G := G) (ι := Fin k) => ‖z‖)
    ((representedTraceDensityScalarSandwich (G := G) (ι := ι) (κ := Fin k) A B).map_add f g)
  exact he.le.trans ((norm_add_le _ _).trans (add_le_add hf hg))

theorem representedL1DensityCbNorm_smul_le
    (c : ℂ) (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityCbNorm (G := G) (ι := ι) (c • f) ≤
      ‖c‖ * representedL1DensityCbNorm (G := G) (ι := ι) f := by
  apply (representedL1DensityCbNorm_le_iff_normalized_tests (G := G) (ι := ι) (c • f) _
    (mul_nonneg (norm_nonneg c) (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) f))).mpr
  intro k A B hA hB
  have hf := (representedL1DensityCbNorm_le_iff_normalized_tests (G := G) (ι := ι) f _
    (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) f)).mp le_rfl k A B hA hB
  have he := congrArg (fun z : representedTraceDensitySpace (G := G) (ι := Fin k) => ‖z‖)
    ((representedTraceDensityScalarSandwich (G := G) (ι := ι) (κ := Fin k) A B).map_smul c f)
  exact (he.trans (norm_smul c _)).le.trans (mul_le_mul_of_nonneg_left hf (norm_nonneg c))

theorem representedL1DensityCbNorm_smul
    (c : ℂ) (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityCbNorm (G := G) (ι := ι) (c • f) =
      ‖c‖ * representedL1DensityCbNorm (G := G) (ι := ι) f := by
  apply le_antisymm (representedL1DensityCbNorm_smul_le (G := G) (ι := ι) c f)
  by_cases hc : c = 0
  · subst c
    exact (by simp only [norm_zero, zero_mul] :
      ‖(0 : ℂ)‖ * representedL1DensityCbNorm (G := G) (ι := ι) f = 0).le.trans
        (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) ((0 : ℂ) • f))
  · have hb₀ := representedL1DensityCbNorm_smul_le (G := G) (ι := ι) c⁻¹ (c • f)
    have he₀ := congrArg (representedL1DensityCbNorm (G := G) (ι := ι))
      (inv_smul_smul₀ hc f)
    have hb : representedL1DensityCbNorm (G := G) (ι := ι) f ≤
        ‖c‖⁻¹ * representedL1DensityCbNorm (G := G) (ι := ι) (c • f) :=
      (he₀.symm.le.trans hb₀).trans_eq
        (congrArg (fun r : ℝ => r * representedL1DensityCbNorm (G := G) (ι := ι) (c • f))
          (norm_inv c))
    calc
      ‖c‖ * representedL1DensityCbNorm (G := G) (ι := ι) f ≤
          ‖c‖ * (‖c‖⁻¹ * representedL1DensityCbNorm (G := G) (ι := ι) (c • f)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg c)
      _ = _ := (mul_assoc ‖c‖ ‖c‖⁻¹
        (representedL1DensityCbNorm (G := G) (ι := ι) (c • f))).symm.trans
          ((congrArg (fun r : ℝ => r * representedL1DensityCbNorm (G := G) (ι := ι) (c • f))
            (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc))).trans (one_mul _))

end Parcet.GroupTrace
