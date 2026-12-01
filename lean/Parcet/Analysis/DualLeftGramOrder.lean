import Parcet.Analysis.DualActualGramOrder

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Actual left boundary Gram comparison with the regularized fourth
power of the cube root, without an assumed operator inequality. -/
theorem dual_actual_left_gram_order (G : A) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 0) :
    star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
      dualTestFamily G (CFC.log (regularizedGram G ε)) z ≤
      cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (4 : ℕ)) (star G * G) := by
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
  exact dual_left_spectral_order G ε hε

/-- Trace estimate for the actual left Gram, not yet its square root. -/
theorem dual_actual_left_gram_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    (τ (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
      dualTestFamily G (CFC.log (regularizedGram G ε)) z)).re ≤
      (τ (cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (4 : ℕ))
        (star G * G))).re :=
  trace_re_monotone_of_starOrder τ hpos (dual_actual_left_gram_order G ε hε z hz)

end Parcet.Analysis
