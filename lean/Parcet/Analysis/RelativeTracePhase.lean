import Parcet.Analysis.RelativeWeightFamily

/-!
# Removing the imaginary phases from a relative trace endpoint

This algebraic C-star step separates the noncommuting unitary phases
from the real boundary estimate. The invariant absolute-trace function
and the real boundary estimate are explicit inputs, both supplied by
concrete theorems in the represented application.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

theorem relativeWeight_trace_bound_of_real_bound
    (τ : A →ₗ[ℂ] ℂ) (htr : ∀ X Y, τ (X * Y) = τ (Y * X))
    (absoluteTrace : A → ℝ)
    (habs : ∀ U Z V : A, star U * U = 1 → V * star V = 1 →
      absoluteTrace (U * Z * V) = absoluteTrace Z)
    (La LA LB Lb : A)
    (hLa : IsSelfAdjoint La) (hLA : IsSelfAdjoint LA)
    (hLB : IsSelfAdjoint LB) (hLb : IsSelfAdjoint Lb)
    (F : A) (z : ℂ) (hz : z.re = 1)
    (hreal : ∀ Y : A,
      ‖τ (Y * relativeWeightFamily La LA LB Lb 1
        (scaledExpFamily LA (-4) ((z.im : ℂ) * Complex.I) * F *
          scaledExpFamily LB (-4) ((z.im : ℂ) * Complex.I)))‖ ≤
        ‖Y‖ * absoluteTrace
          (scaledExpFamily LA (-4) ((z.im : ℂ) * Complex.I) * F *
            scaledExpFamily LB (-4) ((z.im : ℂ) * Complex.I)))
    (Y : A) :
    ‖τ (relativeWeightFamily La LA LB Lb z F * Y)‖ ≤ ‖Y‖ * absoluteTrace F := by
  let t : ℂ := (z.im : ℂ) * Complex.I
  have ht : t.re = 0 := by simp [t]
  let Ua := scaledExpFamily La 4 t
  let Ub := scaledExpFamily Lb 4 t
  let UA := scaledExpFamily LA (-4) t
  let UB := scaledExpFamily LB (-4) t
  let M := UA * F * UB
  let Q := relativeWeightFamily La LA LB Lb 1 M
  have hua : Ua ∈ unitary A := scaledExpFamily_left_unitary La hLa 4 t ht
  have hub : Ub ∈ unitary A := scaledExpFamily_left_unitary Lb hLb 4 t ht
  have huA : UA ∈ unitary A := scaledExpFamily_left_unitary LA hLA (-4) t ht
  have huB : UB ∈ unitary A := scaledExpFamily_left_unitary LB hLB (-4) t ht
  have hM : absoluteTrace M = absoluteTrace F :=
    habs UA F UB (unitary.star_mul_self_of_mem huA) (unitary.mul_star_self_of_mem huB)
  have hnorm : ‖Ub * Y * Ua‖ = ‖Y‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hua, CStarRing.norm_mem_unitary_mul _ hub]
  have htrace : τ (relativeWeightFamily La LA LB Lb z F * Y) =
      τ ((Ub * Y * Ua) * Q) := by
    rw [relativeWeightFamily_real_imag, hz, Complex.ofReal_one]
    change τ ((Ua * Q * Ub) * Y) = _
    calc
      _ = τ (Ua * (Q * (Ub * Y))) := by simp only [mul_assoc]
      _ = τ ((Q * (Ub * Y)) * Ua) := htr _ _
      _ = τ (Q * (Ub * Y * Ua)) := by simp only [mul_assoc]
      _ = _ := htr _ _
  have h := hreal (Ub * Y * Ua)
  change ‖τ ((Ub * Y * Ua) * Q)‖ ≤ ‖Ub * Y * Ua‖ * absoluteTrace M at h
  rw [hnorm, hM] at h
  rw [htrace]
  exact h

end Parcet.Analysis
