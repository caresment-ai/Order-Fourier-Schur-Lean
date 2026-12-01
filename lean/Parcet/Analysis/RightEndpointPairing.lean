import Parcet.GroupTrace.TracialPairingCauchySchwarz

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Substitute the actual regularized families in the quadratic
pairing estimate. The Cauchy-Schwarz hypothesis is explicit and
can be discharged on the represented matrix algebra. -/
theorem actual_right_endpoint_pairing (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (F G : A) (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    ‖τ (sourceFamily F (CFC.log (regularizedGram F ε)) z *
      dualTestFamily G (CFC.log (regularizedGram G ε)) z)‖ ≤
      Real.sqrt ((τ ((star F * F) * (star F * F))).re +
        ε * (τ (star F * F)).re) * Real.sqrt (dualTraceMoment τ G 0) := by
  let X := sourceFamily F (CFC.log (regularizedGram F ε)) z
  let Y := dualTestFamily G (CFC.log (regularizedGram G ε)) z
  have hx : (τ (star X * X)).re =
      (τ ((star F * F) * (star F * F))).re + ε * (τ (star F * F)).re :=
    sourceFamily_right_trace_moment τ F hε z hz
  have hy : (τ (star Y * Y)).re ≤ dualTraceMoment τ G 0 := by
    simpa only [Y, dualTraceMoment, add_zero] using
      dual_actual_right_trace_bound τ hpos G ε hε z hz
  change ‖τ (X * Y)‖ ≤ _
  calc
    _ ≤ Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re :=
      hcs X Y
    _ ≤ _ := by
      rw [hx]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _)

end Parcet.Analysis
