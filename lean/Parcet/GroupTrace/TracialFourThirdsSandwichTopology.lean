import Parcet.GroupTrace.TracialFourThirdsSandwichTests

/-!
# Norm axioms and continuity of the actual q sandwich supremum

The supremum is subadditive, homogeneous, definite, and Lipschitz for
the original completed q norm. Its continuity therefore permits dense
core identities to pass to all completed q elements.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance fourThirdSandwichTopologyCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore G ι)).toModule
local instance fourThirdSandwichTopologyCompletionMulAction :
    MulAction ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (fourThirdSandwichTopologyCompletionModule (G := G) (ι := ι)).toDistribMulAction.toMulAction

@[simp] theorem representedTracialFourThirdsSandwichNorm_zero :
    representedTracialFourThirdsSandwichNorm
      (0 : representedTracialFourThirdsCompletion (G := G) (ι := ι)) = 0 := by
  apply le_antisymm
  · simpa only [norm_zero] using representedTracialFourThirdsSandwichNorm_le_norm
      (0 : representedTracialFourThirdsCompletion (G := G) (ι := ι))
  · exact representedTracialFourThirdsSandwichNorm_nonneg _

theorem representedTracialFourThirds_norm_le_sandwichNorm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    ‖y‖ ≤ representedTracialFourThirdsSandwichNorm y *
      schattenEightThird (1 : Matrix ι ι ℂ) ^ 2 := by
  have h := representedTracialFourThirdsSandwichNorm_bound y (1 : Matrix ι ι ℂ) 1
  rw [representedTracialFourThirdsScalarSandwich_one, ContinuousLinearMap.id_apply] at h
  simpa only [pow_two, mul_assoc] using h

@[simp] theorem representedTracialFourThirdsSandwichNorm_eq_zero_iff
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hn := representedTracialFourThirds_norm_le_sandwichNorm y
    rw [h, zero_mul] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg y))
  · rintro rfl
    exact representedTracialFourThirdsSandwichNorm_zero

theorem representedTracialFourThirdsSandwichNorm_add_le
    (y z : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm (y + z) ≤
      representedTracialFourThirdsSandwichNorm y + representedTracialFourThirdsSandwichNorm z := by
  apply representedTracialFourThirdsSandwichNorm_le _ _
    (add_nonneg (representedTracialFourThirdsSandwichNorm_nonneg y)
      (representedTracialFourThirdsSandwichNorm_nonneg z))
  intro A B
  rw [map_add]
  calc
    _ ≤ ‖representedTracialFourThirdsScalarSandwich (G := G) A B y‖ +
        ‖representedTracialFourThirdsScalarSandwich (G := G) A B z‖ := norm_add_le _ _
    _ ≤ representedTracialFourThirdsSandwichNorm y * schattenEightThird A * schattenEightThird B +
        representedTracialFourThirdsSandwichNorm z * schattenEightThird A * schattenEightThird B :=
      add_le_add (representedTracialFourThirdsSandwichNorm_bound y A B)
        (representedTracialFourThirdsSandwichNorm_bound z A B)
    _ = _ := by ring

theorem representedTracialFourThirdsSandwichNorm_smul_le
    (c : ℂ) (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm (c • y) ≤
      ‖c‖ * representedTracialFourThirdsSandwichNorm y := by
  apply representedTracialFourThirdsSandwichNorm_le _ _
    (mul_nonneg (norm_nonneg c) (representedTracialFourThirdsSandwichNorm_nonneg y))
  intro A B
  rw [map_smul, norm_smul]
  calc
    _ ≤ ‖c‖ * (representedTracialFourThirdsSandwichNorm y *
        schattenEightThird A * schattenEightThird B) :=
      mul_le_mul_of_nonneg_left (representedTracialFourThirdsSandwichNorm_bound y A B) (norm_nonneg c)
    _ = _ := by ring

@[simp] theorem representedTracialFourThirdsSandwichNorm_smul
    (c : ℂ) (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm (c • y) =
      ‖c‖ * representedTracialFourThirdsSandwichNorm y := by
  apply le_antisymm (representedTracialFourThirdsSandwichNorm_smul_le c y)
  by_cases hc : c = 0
  · simp only [hc, norm_zero, zero_mul, zero_smul, representedTracialFourThirdsSandwichNorm_zero, le_refl]
  have h := representedTracialFourThirdsSandwichNorm_smul_le c⁻¹ (c • y)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  calc
    _ ≤ ‖c‖ * (‖c‖⁻¹ * representedTracialFourThirdsSandwichNorm (c • y)) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg c)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

theorem representedTracialFourThirdsSandwichNorm_le_add_norm_sub
    (y z : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm y ≤
      representedTracialFourThirdsSandwichNorm z + ‖y - z‖ := by
  have hy : y = z + (y - z) := by abel
  calc
    _ = representedTracialFourThirdsSandwichNorm (z + (y - z)) := by rw [← hy]
    _ ≤ representedTracialFourThirdsSandwichNorm z +
        representedTracialFourThirdsSandwichNorm (y - z) :=
      representedTracialFourThirdsSandwichNorm_add_le _ _
    _ ≤ _ := add_le_add_left (representedTracialFourThirdsSandwichNorm_le_norm _) _

theorem representedTracialFourThirdsSandwichNorm_abs_sub_le
    (y z : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    |representedTracialFourThirdsSandwichNorm y - representedTracialFourThirdsSandwichNorm z| ≤
      ‖y - z‖ := by
  rw [abs_le]
  constructor
  · have h := representedTracialFourThirdsSandwichNorm_le_add_norm_sub z y
    rw [norm_sub_rev] at h
    linarith
  · have h := representedTracialFourThirdsSandwichNorm_le_add_norm_sub y z
    linarith

/-- The concrete sandwich supremum is one-Lipschitz in the original completed q norm. -/
theorem representedTracialFourThirdsSandwichNorm_lipschitz :
    LipschitzWith 1 (representedTracialFourThirdsSandwichNorm (G := G) (ι := ι)) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] using
    representedTracialFourThirdsSandwichNorm_abs_sub_le y z

theorem representedTracialFourThirdsSandwichNorm_continuous :
    Continuous (representedTracialFourThirdsSandwichNorm (G := G) (ι := ι)) :=
  representedTracialFourThirdsSandwichNorm_lipschitz.continuous

end Parcet.GroupTrace
