import Parcet.Analysis.DualLeftGramOrder
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The scalar square-root estimate on the nonnegative Gram spectrum. -/
theorem dual_left_real_sqrt_bound (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε) :
    Real.sqrt (x * (x + ε) ^ (1 / 3 : ℝ)) ≤
      ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
  have hp : 0 < x + ε := by linarith
  have hn : 0 ≤ x * (x + ε) ^ (1 / 3 : ℝ) :=
    mul_nonneg hx (Real.rpow_nonneg hp.le _)
  apply dual_left_sqrt_bound
  rw [Real.sq_sqrt hn]
  exact dual_left_real_power_bound x ε hx hε

/-- Real continuous functional calculus identifies the square root of the
actual left Gram with a single scalar function of the original Gram. -/
theorem dual_actual_left_sqrt_spectral (G : A) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 0) :
    cfc Real.sqrt
      (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
        dualTestFamily G (CFC.log (regularizedGram G ε)) z) =
      cfc (fun x : ℝ => Real.sqrt (x * (x + ε) ^ (1 / 3 : ℝ))) (star G * G) := by
  rw [dualTestFamily_left_gram G _ z
    (regularizedGram_log_selfAdjoint G ε)
    (regularizedGram_log_commute G ε (regularizedGram_exp_log G hε)) hz]
  have ht : ((1 / 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by norm_num
  rw [← ht, dual_gram_mul_scaled_exp G ε (1 / 3) hε]
  have he : cfc (fun x : ℝ => x * (ε + x) ^ (1 / 3 : ℝ)) (star G * G) =
      cfc (fun x : ℝ => x * (x + ε) ^ (1 / 3 : ℝ)) (star G * G) := by
    apply cfc_congr
    intro x hx
    change x * (ε + x) ^ (1 / 3 : ℝ) = x * (x + ε) ^ (1 / 3 : ℝ)
    rw [add_comm ε x]
  rw [he]
  have hroot : Continuous (fun x : ℝ => x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hf : Continuous (fun x : ℝ => x * (x + ε) ^ (1 / 3 : ℝ)) :=
    continuous_id.mul (hroot.comp (continuous_id.add continuous_const))
  have hsa : IsSelfAdjoint (star G * G) :=
    IsSelfAdjoint.of_nonneg (star_mul_self_nonneg G)
  exact (cfc_comp' Real.sqrt (fun x : ℝ => x * (x + ε) ^ (1 / 3 : ℝ))
    (star G * G) Real.continuous_sqrt.continuousOn hf.continuousOn hsa).symm

/-- Actual left endpoint square-root order, without assuming operator
monotonicity of square root on arbitrary noncommuting elements. -/
theorem dual_actual_left_sqrt_order (G : A) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 0) :
    cfc Real.sqrt
      (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
        dualTestFamily G (CFC.log (regularizedGram G ε)) z) ≤
      cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) := by
  rw [dual_actual_left_sqrt_spectral G ε hε z hz]
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg hG
  have hroot : Continuous (fun x : ℝ => x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hshift : Continuous (fun x : ℝ => (x + ε) ^ (1 / 3 : ℝ)) :=
    hroot.comp (continuous_id.add continuous_const)
  have hf : ContinuousOn (fun x : ℝ => Real.sqrt (x * (x + ε) ^ (1 / 3 : ℝ)))
      (spectrum ℝ (star G * G)) :=
    (Real.continuous_sqrt.comp (continuous_id.mul hshift)).continuousOn
  have hg : ContinuousOn (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (spectrum ℝ (star G * G)) := (hshift.pow 2).continuousOn
  rw [cfc_le_iff (ha := hsa) (hf := hf) (hg := hg)]
  intro x hx
  exact dual_left_real_sqrt_bound x ε (spectrum_nonneg_of_nonneg hG hx) hε

/-- Positive functional estimate for the real CFC square root of the
actual left endpoint Gram. -/
theorem dual_actual_left_sqrt_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    (τ (cfc Real.sqrt
      (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
        dualTestFamily G (CFC.log (regularizedGram G ε)) z))).re ≤
      (τ (cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        (star G * G))).re :=
  trace_re_monotone_of_starOrder τ hpos (dual_actual_left_sqrt_order G ε hε z hz)

end Parcet.Analysis
