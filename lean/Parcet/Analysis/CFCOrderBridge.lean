import Parcet.Analysis.PositiveOrderTrace
import Parcet.Analysis.DualRealPowers

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Separate the order comparison from the subsequent trace estimate.
The comparison is still an explicit obligation of the spectral calculus. -/
theorem dual_right_trace_bound_of_order
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (B Q : A) (h : star B * B ≤ Q) :
    (τ (star B * B)).re ≤ (τ Q).re :=
  trace_re_monotone_of_starOrder τ hpos h

/-- Actual right boundary Gram comparison, conditional on the operator bound. -/
theorem dual_right_boundary_trace_of_order
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G L Q : A) (z : ℂ)
    (hL : IsSelfAdjoint L) (hc : Commute (star G * G) L)
    (hz : z.re = 1)
    (h : (star G * G) * NormedSpace.exp ℂ ((-1 / 3 : ℂ) • L) ≤ Q) :
    (τ (star (dualTestFamily G L z) * dualTestFamily G L z)).re ≤ (τ Q).re := by
  apply dual_right_trace_bound_of_order τ hpos
  rw [dualTestFamily_right_gram G L z hL hc hz]
  exact h

end Parcet.Analysis
