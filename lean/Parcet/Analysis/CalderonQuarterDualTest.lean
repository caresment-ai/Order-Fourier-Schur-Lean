import Parcet.Analysis.QuarterInterpolationFamilies
import Parcet.Analysis.RelativeWeightFamily
import Parcet.Analysis.AbsolutePairingClosure

/-!
# The actual weighted dual test for arbitrary Calderón families

The test is entire, bounded on the closed strip, and equals
exp(Lb) Z exp(La) at one quarter. On the left boundary the two scalar
weight factors are unitary, so the trace pairing is controlled by the
actual regularized four-thirds moment of Z.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The bounded-algebra dual family with the two actual analytic scalar weights. -/
def calderonQuarterDualTest (La Lb Z K : A) (z : ℂ) : A :=
  scaledExpFamily Lb 4 z * quarterDualFamily Z K z * scaledExpFamily La 4 z

theorem calderonQuarterDualTest_differentiable (La Lb Z K : A) :
    Differentiable ℂ (calderonQuarterDualTest La Lb Z K) :=
  ((scaledExpFamily_differentiable Lb 4).mul (quarterDualFamily_differentiable Z K)).mul
    (scaledExpFamily_differentiable La 4)

@[simp] theorem calderonQuarterDualTest_quarter (La Lb Z K : A) :
    calderonQuarterDualTest La Lb Z K (1 / 4 : ℂ) =
      NormedSpace.exp ℂ Lb * Z * NormedSpace.exp ℂ La := by
  simp only [calderonQuarterDualTest, quarterDualFamily_quarter, scaledExpFamily]
  norm_num

theorem calderonQuarterDualTest_uniform_bound
    (La Lb Z K : A) (ha : IsSelfAdjoint La) (hb : IsSelfAdjoint Lb) (hK : IsSelfAdjoint K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖calderonQuarterDualTest La Lb Z K z‖ ≤ M := by
  obtain ⟨Ma, hMa, ha'⟩ := scaledExpFamily_uniform_bound La ha 4
  obtain ⟨Mb, hMb, hb'⟩ := scaledExpFamily_uniform_bound Lb hb 4
  obtain ⟨MZ, hZ'⟩ := quarterDualFamily_uniform_bound Z K hK
  have hMZ : 0 ≤ MZ := (norm_nonneg _).trans (hZ' 0 (by simp) (by simp))
  refine ⟨Mb * MZ * Ma, mul_nonneg (mul_nonneg hMb hMZ) hMa, ?_⟩
  intro z hz0 hz1
  exact norm_mul_le_of_le (norm_mul_le_of_le (hb' z hz0 hz1) (hZ' z hz0 hz1))
    (ha' z hz0 hz1)

section TraceBoundary

variable [PartialOrder A] [StarOrderedRing A]

/-- The left boundary estimate applies to every bounded input operator. -/
theorem calderonQuarterDualTest_left_pairing_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (La Lb Z : A) (ha : IsSelfAdjoint La) (hb : IsSelfAdjoint Lb)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) (X : A) :
    ‖τ (X * calderonQuarterDualTest La Lb Z (CFC.log (regularizedGram Z ε)) z)‖ ≤
      dualTraceMoment τ Z ε * ‖X‖ := by
  let Q := quarterDualFamily Z (CFC.log (regularizedGram Z ε)) z
  let U := scaledExpFamily La 4 z
  let V := scaledExpFamily Lb 4 z
  have hrot : τ (X * calderonQuarterDualTest La Lb Z (CFC.log (regularizedGram Z ε)) z) =
      τ ((U * X * V) * Q) := by
    simpa only [calderonQuarterDualTest, U, V, Q, mul_assoc] using
      htr (X * V * Q) U
  have hnorm : ‖U * X * V‖ = ‖X‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (scaledExpFamily_left_unitary Lb hb 4 z hz),
      CStarRing.norm_mem_unitary_mul _ (scaledExpFamily_left_unitary La ha 4 z hz)]
  rw [hrot]
  calc
    _ ≤ ‖U * X * V‖ * (τ (CFC.sqrt (star Q * Q))).re :=
      absolute_trace_pairing τ hpos hcs _ Q
    _ ≤ ‖U * X * V‖ * dualTraceMoment τ Z ε :=
      mul_le_mul_of_nonneg_left
        (quarterDualFamily_left_absolute_trace_bound τ hpos Z hε z hz) (norm_nonneg _)
    _ = _ := by rw [hnorm, mul_comm]

end TraceBoundary

end Parcet.Analysis
