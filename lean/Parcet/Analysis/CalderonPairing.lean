import Parcet.Analysis.CalderonCore
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Pairing arbitrary Calderón families with analytic test functions

The first argument is any admissible family in the ambient endpoint
space. It need not take values in the bounded core inside the strip.
A bounded analytic test family and endpoint pairing estimates therefore
control every representative of the independent interpolation quotient.
-/

noncomputable section

namespace Parcet.Analysis

open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {E₀ E₁ T : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- Bilinear pairing preserves the genuine bounded holomorphic strip
class when the test family is bounded on the strip. -/
def boundedHolomorphicStripPairing (B : E₁ →L[ℂ] T →L[ℂ] ℂ)
    (f : BoundedHolomorphicStrip E₁) (H : ℂ → T)
    (hH : Differentiable ℂ H) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ M) :
    BoundedHolomorphicStrip ℂ :=
  boundedHolomorphicStripOfFunction (fun z => B ((f : ℂ →ᵇ E₁) z) (H z))
    ((B.continuous.comp (f : ℂ →ᵇ E₁).continuous).clm_apply hH.continuous).continuousOn
    ((B.differentiable.comp_differentiableOn f.property.1).clm_apply hH.differentiableOn)
    (‖B‖ * ‖f‖ * M) (fun z hz => by
      calc
        ‖B ((f : ℂ →ᵇ E₁) z) (H z)‖ ≤
            ‖B ((f : ℂ →ᵇ E₁) z)‖ * ‖H z‖ := (B _).le_opNorm _
        _ ≤ (‖B‖ * ‖(f : ℂ →ᵇ E₁) z‖) * ‖H z‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg (H z))
        _ ≤ (‖B‖ * ‖f‖) * M := mul_le_mul
          (mul_le_mul_of_nonneg_left ((f : ℂ →ᵇ E₁).norm_coe_le_norm z) (norm_nonneg B))
          (hM z hz) (norm_nonneg (H z)) (mul_nonneg (norm_nonneg B) (norm_nonneg f)))

@[simp] theorem boundedHolomorphicStripPairing_apply (B : E₁ →L[ℂ] T →L[ℂ] ℂ)
    (f : BoundedHolomorphicStrip E₁) (H : ℂ → T)
    (hH : Differentiable ℂ H) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ M)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    (boundedHolomorphicStripPairing B f H hH M hM : ℂ →ᵇ ℂ) z =
      B ((f : ℂ →ᵇ E₁) z) (H z) :=
  boundedHolomorphicStripOfFunction_apply _ _ _ _ _ hz

/-- Three lines for a completely arbitrary admissible ambient family. -/
theorem calderonRaw_pairing_threeLines (j : E₀ →L[ℂ] E₁)
    (B : E₁ →L[ℂ] T →L[ℂ] ℂ) (p : CalderonRawFamily j)
    (H : ℂ → T) (hH : Differentiable ℂ H) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ M)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hleft : ∀ (t : ℝ) (x : E₀), ‖B (j x) (H (stripLeftBoundary t))‖ ≤ L * ‖x‖)
    (hright : ∀ (t : ℝ) (y : E₁), ‖B y (H (stripRightBoundary t))‖ ≤ R * ‖y‖)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖B ((p.val.2 : ℂ →ᵇ E₁) z) (H z)‖ ≤
      L ^ (1 - z.re) * R ^ z.re * ‖calderonBoundary j p‖ := by
  let q := boundedHolomorphicStripPairing B p.val.2 H hH M hM
  have hq : ‖(q : ℂ →ᵇ ℂ) z‖ ≤
      (L * ‖calderonBoundary j p‖) ^ (1 - z.re) *
        (R * ‖calderonBoundary j p‖) ^ z.re := by
    apply boundedHolomorphicStrip_threeLines q ?_ ?_ hz
    · intro t
      rw [boundedHolomorphicStripPairing_apply B p.val.2 H hH M hM
        (show stripLeftBoundary t ∈ verticalClosedStrip 0 1 by simp [verticalClosedStrip])]
      rw [← p.property t]
      exact (hleft t (p.val.1 t)).trans
        (mul_le_mul_of_nonneg_left ((p.val.1.norm_coe_le_norm t).trans (le_max_left _ _)) hL)
    · intro t
      rw [boundedHolomorphicStripPairing_apply B p.val.2 H hH M hM
        (show stripRightBoundary t ∈ verticalClosedStrip 0 1 by simp [verticalClosedStrip])]
      exact (hright t _).trans (mul_le_mul_of_nonneg_left
        ((((p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary).norm_coe_le_norm t).trans
          (le_max_right _ _)) hR)
  rw [boundedHolomorphicStripPairing_apply B p.val.2 H hH M hM hz] at hq
  rw [Real.mul_rpow hL (norm_nonneg _), Real.mul_rpow hR (norm_nonneg _)] at hq
  have he : ‖calderonBoundary j p‖ ^ (1 - z.re) * ‖calderonBoundary j p‖ ^ z.re =
      ‖calderonBoundary j p‖ := by
    rw [← Real.rpow_add' (norm_nonneg _) (by ring_nf; norm_num : 1 - z.re + z.re ≠ 0),
      sub_add_cancel, Real.rpow_one]
  calc
    ‖B ((p.val.2 : ℂ →ᵇ E₁) z) (H z)‖ ≤
        (L ^ (1 - z.re) * ‖calderonBoundary j p‖ ^ (1 - z.re)) *
          (R ^ z.re * ‖calderonBoundary j p‖ ^ z.re) := hq
    _ = (L ^ (1 - z.re) * R ^ z.re) *
        (‖calderonBoundary j p‖ ^ (1 - z.re) * ‖calderonBoundary j p‖ ^ z.re) := by ring
    _ = _ := by rw [he]

/-- The endpoint pairing bound applies to every element of the actual
family space; no core-valued analytic-family premise occurs. -/
theorem calderonFamily_pairing_threeLines (j : E₀ →L[ℂ] E₁)
    (B : E₁ →L[ℂ] T →L[ℂ] ℂ) (f : CalderonFamily j)
    (H : ℂ → T) (hH : Differentiable ℂ H) (M : ℝ)
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ M)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hleft : ∀ (t : ℝ) (x : E₀), ‖B (j x) (H (stripLeftBoundary t))‖ ≤ L * ‖x‖)
    (hright : ∀ (t : ℝ) (y : E₁), ‖B y (H (stripRightBoundary t))‖ ≤ R * ‖y‖)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖B (calderonEvaluation j z f) (H z)‖ ≤ L ^ (1 - z.re) * R ^ z.re * ‖f‖ := by
  have h := calderonRaw_pairing_threeLines j B (calderonRecover j f) H hH M hM
    hL hR hleft hright hz
  rw [calderonRecover_boundary] at h
  exact h

/-- A lower bound valid for all genuine families with value `j x` is a
lower bound for the independent core interpolation norm. -/
theorem calderonCore_lower_bound_of_all_families (j : E₀ →L[ℂ] E₁)
    (z : ℂ) (x : E₀) (C : ℝ)
    (h : ∀ f : CalderonFamily j, calderonEvaluation j z f = j x → C ≤ ‖f‖) :
    C ≤ ‖calderonCore j z x‖ := by
  apply QuotientAddGroup.le_norm_iff.mpr
  intro f hf
  change calderonClass j z f = calderonCore j z x at hf
  apply h f
  have hv := congrArg (calderonValue j z) hf
  simpa only [calderonValue_class, calderonValue_core] using hv

end Parcet.Analysis
