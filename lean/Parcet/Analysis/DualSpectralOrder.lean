import Parcet.Analysis.CFCOrderBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The right scalar estimate lifts to the actual nonnegative Gram spectrum.
No operator comparison is assumed. -/
theorem dual_right_spectral_order (G : A) (ε : ℝ) (hε : 0 < ε) :
    cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ))) (star G * G) ≤
    cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) := by
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg hG
  have hroot : Continuous (fun x : ℝ => x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hshift : Continuous (fun x : ℝ => (x + ε) ^ (1 / 3 : ℝ)) :=
    hroot.comp (continuous_id.add continuous_const)
  have hden : ∀ x ∈ spectrum ℝ (star G * G),
      (x + ε) ^ (1 / 3 : ℝ) ≠ 0 := by
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg hG hx
    exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
  have hf : ContinuousOn (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ)))
      (spectrum ℝ (star G * G)) :=
    continuous_id.continuousOn.div hshift.continuousOn hden
  have hg : ContinuousOn (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (spectrum ℝ (star G * G)) := (hroot.pow 2).continuousOn
  rw [cfc_le_iff (ha := hsa) (hf := hf) (hg := hg)]
  intro x hx
  exact dual_right_real_power_bound x ε (spectrum_nonneg_of_nonneg hG hx) hε

/-- The left squared Gram estimate also lifts without an assumed operator inequality. -/
theorem dual_left_spectral_order (G : A) (ε : ℝ) (hε : 0 < ε) :
    cfc (fun x : ℝ => x * ((x + ε) ^ (1 / 3 : ℝ))) (star G * G) ≤
    cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (4 : ℕ)) (star G * G) := by
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg hG
  have hroot : Continuous (fun x : ℝ => x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hshift : Continuous (fun x : ℝ => (x + ε) ^ (1 / 3 : ℝ)) :=
    hroot.comp (continuous_id.add continuous_const)
  have hf : ContinuousOn (fun x : ℝ => x * ((x + ε) ^ (1 / 3 : ℝ)))
      (spectrum ℝ (star G * G)) :=
    (continuous_id.mul hshift).continuousOn
  have hg : ContinuousOn (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (4 : ℕ))
      (spectrum ℝ (star G * G)) := (hshift.pow 4).continuousOn
  rw [cfc_le_iff (ha := hsa) (hf := hf) (hg := hg)]
  intro x hx
  exact dual_left_real_power_bound x ε (spectrum_nonneg_of_nonneg hG hx) hε

end Parcet.Analysis
