import Parcet.Analysis.ClarksonDualSmoothness

/-!
# Surjectivity of a closed norming image under cubic-scale smoothness

At scale `s^3`, an `O(s^4)` smoothness error forces two almost norming
functionals to approach one another. This gives the full dual without
appealing to reflexivity or to an unproved representation theorem.
-/

noncomputable section

namespace Parcet.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every unit dual functional is approximated in norm by the actual
norming image, using the cubic-scale smoothness estimate. -/
theorem norming_isometry_unit_dual_approximation_cubic
    (J : F →ₗᵢ[ℂ] NormedSpace.Dual ℂ E)
    (hnorming : ∀ x : E, ‖J.toContinuousLinearMap.flip x‖ = ‖x‖)
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      ‖x + (s ^ 3 : ℂ) • y‖ + ‖x - (s ^ 3 : ℂ) • y‖ ≤ 2 + 2 * s ^ 4)
    (f : NormedSpace.Dual ℂ E) (hf : ‖f‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : F, ‖y‖ ≤ 1 ∧ ‖f - J y‖ < ε := by
  let s : ℝ := ε / 6
  have hs : 0 < s := by dsimp [s]; positivity
  have hs4 : 0 < s ^ 4 := pow_pos hs 4
  obtain ⟨x, hx, hfx⟩ := dual_exists_re_gt_of_lt_norm f (1 - s ^ 4) (by rw [hf]; linarith)
  obtain ⟨y, hy, hyx⟩ := dual_exists_re_gt_of_lt_norm
    (J.toContinuousLinearMap.flip x) (‖x‖ - s ^ 4) (by rw [hnorming]; linarith)
  have hxlower : 1 - s ^ 4 < ‖x‖ :=
    hfx.trans_le ((Complex.re_le_norm (f x)).trans
      (by simpa only [hf, one_mul] using f.le_opNorm x))
  have hyx' : 1 - 2 * s ^ 4 < (J y x).re := by
    change ‖x‖ - s ^ 4 < (J y x).re at hyx
    linarith
  have hsum : 2 - 3 * s ^ 4 < ‖f + J y‖ := by
    have hre : (f x).re + (J y x).re ≤ ‖f + J y‖ := by
      calc
        _ = ((f + J y) x).re := by rw [ContinuousLinearMap.add_apply, Complex.add_re]
        _ ≤ ‖(f + J y) x‖ := Complex.re_le_norm _
        _ ≤ ‖f + J y‖ := (f + J y).unit_le_opNorm x hx
    linarith
  have hgap := dual_cubic_scale_gap hsmooth f (J y) 1 (by rw [hf])
    (by simpa only [J.norm_map] using hy) s hs.le
  have hdist : ‖f - J y‖ < ε := by
    have hsdist : s ^ 3 * ‖f - J y‖ < 5 * s ^ 4 := by nlinarith
    have hseps : 5 * s ^ 4 < s ^ 3 * ε := by
      dsimp [s]
      nlinarith [pow_pos hε 4]
    exact (mul_lt_mul_left (pow_pos hs 3)).mp (hsdist.trans hseps)
  exact ⟨y, hy, hdist⟩

/-- A complete norming isometric image fills the entire dual under the
proved cubic-scale smoothness modulus. -/
theorem norming_isometry_surjective_of_cubic_smoothness [CompleteSpace F]
    (J : F →ₗᵢ[ℂ] NormedSpace.Dual ℂ E)
    (hnorming : ∀ x : E, ‖J.toContinuousLinearMap.flip x‖ = ‖x‖)
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      ‖x + (s ^ 3 : ℂ) • y‖ + ‖x - (s ^ 3 : ℂ) • y‖ ≤ 2 + 2 * s ^ 4) :
    Function.Surjective J := by
  have hunit : ∀ f : NormedSpace.Dual ℂ E, ‖f‖ = 1 → f ∈ Set.range J := by
    intro f hf
    have hclosed := J.isometry.isClosedEmbedding.isClosed_range
    rw [← hclosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, _, hy⟩ := norming_isometry_unit_dual_approximation_cubic
      J hnorming hsmooth f hf ε hε
    exact ⟨J y, ⟨y, rfl⟩, by simpa only [dist_eq_norm] using hy⟩
  intro f
  by_cases hf : f = 0
  · exact ⟨0, by simpa only [map_zero] using hf.symm⟩
  have hnorm : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  let c : ℂ := (‖f‖ : ℂ)
  have hc : c ≠ 0 := by dsimp [c]; exact_mod_cast hnorm
  have hnormalized : ‖c⁻¹ • f‖ = 1 := by
    have hmul := norm_smul c⁻¹ f
    simpa only [c, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg f), inv_mul_cancel₀ hnorm] using hmul
  obtain ⟨y, hy⟩ := hunit (c⁻¹ • f) hnormalized
  refine ⟨c • y, ?_⟩
  rw [map_smul, hy, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Parcet.Analysis
