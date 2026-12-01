import Parcet.Analysis.GramSpectralTranslation

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The original Gram times the scaled logarithm exponential is a
single spectral function of the original Gram. -/
theorem dual_gram_mul_scaled_exp (G : A) (ε t : ℝ) (hε : 0 < ε) :
    (star G * G) * NormedSpace.exp ℂ ((t : ℂ) • CFC.log (regularizedGram G ε)) =
      cfc (fun x : ℝ => x * (ε + x) ^ t) (star G * G) := by
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg hG
  have hf : ContinuousOn (fun x : ℝ => (ε + x) ^ t)
      (spectrum ℝ (star G * G)) := by
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hG hx
    have hxpos : 0 < ε + x := by linarith
    exact ((Real.continuousAt_rpow_const (ε + x) t (Or.inl (ne_of_gt hxpos))).comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  rw [regularizedGram_scaled_exp_original G ε t hε]
  calc
    _ = cfc (id : ℝ → ℝ) (star G * G) *
        cfc (fun x : ℝ => (ε + x) ^ t) (star G * G) := by
          rw [cfc_id ℝ (star G * G) hsa]
    _ = _ := (cfc_mul (id : ℝ → ℝ) (fun x : ℝ => (ε + x) ^ t)
      (star G * G) continuous_id.continuousOn hf).symm

/-- Right boundary order comparison for the actual exponential family,
without assuming an operator inequality. -/
theorem dual_actual_right_gram_order (G : A) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 1) :
    star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
      dualTestFamily G (CFC.log (regularizedGram G ε)) z ≤
      cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) := by
  rw [dualTestFamily_right_gram G _ z
    (regularizedGram_log_selfAdjoint G ε)
    (regularizedGram_log_commute G ε (regularizedGram_exp_log G hε)) hz]
  have ht : ((-1 / 3 : ℝ) : ℂ) = (-1 / 3 : ℂ) := by norm_num
  rw [← ht, dual_gram_mul_scaled_exp G ε (-1 / 3) hε]
  have he : cfc (fun x : ℝ => x * (ε + x) ^ (-1 / 3 : ℝ)) (star G * G) =
      cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ))) (star G * G) := by
    apply cfc_congr
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg (star_mul_self_nonneg G) hx
    change x * (ε + x) ^ (-1 / 3 : ℝ) = x / ((x + ε) ^ (1 / 3 : ℝ))
    rw [add_comm ε x, show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring,
      Real.rpow_neg (by linarith : 0 ≤ x + ε)]
    exact (div_eq_mul_inv x ((x + ε) ^ (1 / 3 : ℝ))).symm
  rw [he]
  exact dual_right_spectral_order G ε hε

/-- The actual right boundary trace is bounded by the unregularized
two-thirds spectral moment, for any linear trace positive on squares. -/
theorem dual_actual_right_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    (τ (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
      dualTestFamily G (CFC.log (regularizedGram G ε)) z)).re ≤
      (τ (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G))).re :=
  trace_re_monotone_of_starOrder τ hpos (dual_actual_right_gram_order G ε hε z hz)

end Parcet.Analysis
