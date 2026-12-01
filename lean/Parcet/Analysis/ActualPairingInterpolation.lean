import Parcet.Analysis.DualEndpointLimit
import Parcet.Analysis.SourceUnitary
import Parcet.Analysis.HolomorphicPairing

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The dual family inherits a uniform bound on the closed unit strip. -/
theorem dualTestFamily_uniform_bound (G L : A) (hL : IsSelfAdjoint L) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖dualTestFamily G L z‖ ≤ M := by
  obtain ⟨M, hM⟩ := sourceFamily_uniform_bound G L hL
  refine ⟨M, fun z hz0 hz1 => ?_⟩
  unfold dualTestFamily
  apply hM
  · rw [dualTestFamily_parameter_re]
    linarith
  · rw [dualTestFamily_parameter_re]
    linarith

/-- Actual bilinear pairing has a uniform strip bound for self-adjoint
logarithms, with no extra boundedness hypothesis. -/
theorem actual_pairing_uniform_bound (τ : A →L[ℂ] ℂ)
    (F G L K : A) (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖τ (sourceFamily F L z * dualTestFamily G K z)‖ ≤ M := by
  obtain ⟨a, ha⟩ := sourceFamily_uniform_bound F L hL
  obtain ⟨b, hb⟩ := dualTestFamily_uniform_bound G K hK
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by simp) (by simp))
  exact ⟨‖τ‖ * (a * b), product_pairing_strip_bound τ _ _ a b ha0 ha hb⟩

/-- Hadamard applied to the actual pairing: only its two endpoint
scalar estimates remain hypotheses. -/
theorem actual_pairing_midpoint_bound (τ : A →L[ℂ] ℂ)
    (F G L K : A) (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K)
    (a b : ℝ)
    (ha : ∀ z : ℂ, z.re = 0 →
      ‖τ (sourceFamily F L z * dualTestFamily G K z)‖ ≤ a)
    (hb : ∀ z : ℂ, z.re = 1 →
      ‖τ (sourceFamily F L z * dualTestFamily G K z)‖ ≤ b) :
    ‖τ (F * G)‖ ≤ Real.sqrt a * Real.sqrt b := by
  obtain ⟨M, hM⟩ := actual_pairing_uniform_bound τ F G L K hL hK
  have hd := holomorphic_product_pairing τ _ _
    (sourceFamily_differentiable F L) (dualTestFamily_differentiable G K)
  have h := hadamard_midpoint_sqrt
    (fun z => τ (sourceFamily F L z * dualTestFamily G K z))
    a b M hd.diffContOnCl hM ha hb
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sourceFamily_midpoint, dualTestFamily_midpoint] using h

end Parcet.Analysis
