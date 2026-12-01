import Parcet.Analysis.RightEndpointPairing
import Parcet.Analysis.LeftBoundaryNorm

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

omit [Nontrivial A] [IsOrderedAddMonoid A] in
/-- The absolute trace is nonnegative by positivity and the canonical
positive square root. -/
theorem absolute_trace_nonneg (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (Y : A) :
    0 ≤ (τ (CFC.sqrt (star Y * Y))).re := by
  have h := trace_re_monotone_of_starOrder τ hpos
    (CFC.sqrt_nonneg (a := star Y * Y))
  simpa only [map_zero, Complex.zero_re] using h

/-- The actual left endpoint estimate. The bounded operator/absolute
trace pairing inequality is an explicit hypothesis, not an axiom. -/
theorem actual_left_endpoint_pairing (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hpair : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      ‖X‖ * (τ (CFC.sqrt (star Y * Y))).re)
    (F G : A) (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    ‖τ (sourceFamily F (CFC.log (regularizedGram F ε)) z *
      dualTestFamily G (CFC.log (regularizedGram G ε)) z)‖ ≤
      dualTraceMoment τ G ε := by
  let X := sourceFamily F (CFC.log (regularizedGram F ε)) z
  let Y := dualTestFamily G (CFC.log (regularizedGram G ε)) z
  have hx : ‖X‖ ≤ 1 := sourceFamily_left_norm F hε z hz
  have hy : (τ (CFC.sqrt (star Y * Y))).re ≤ dualTraceMoment τ G ε :=
    dual_actual_left_absolute_trace_bound τ hpos G ε hε z hz
  change ‖τ (X * Y)‖ ≤ _
  calc
    _ ≤ ‖X‖ * (τ (CFC.sqrt (star Y * Y))).re := hpair X Y
    _ ≤ 1 * (τ (CFC.sqrt (star Y * Y))).re :=
      mul_le_mul_of_nonneg_right hx (absolute_trace_nonneg τ hpos Y)
    _ ≤ _ := by simpa only [one_mul] using hy

end Parcet.Analysis
