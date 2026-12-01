import Parcet.Analysis.DualQuadraticSmoothness

/-!
# A closed norming isometric image fills the dual of a quadratically smooth space

The proof approximates an arbitrary unit functional by actual elements of the
given image. Quadratic smoothness controls the distance between two functionals
that almost norm the same vector. Completeness closes the image. No reflexivity,
finite dimensionality, norm attainment, or dual surjectivity is assumed.
-/

noncomputable section

namespace Parcet.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Quantitative approximation of every unit dual functional by the norming image. -/
theorem norming_isometry_unit_dual_approximation
    (J : F →ₗᵢ[ℂ] NormedSpace.Dual ℂ E)
    (hnorming : ∀ x : E, ‖J.toContinuousLinearMap.flip x‖ = ‖x‖)
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      ‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖ ≤ 2 + 4 * t ^ 2)
    (f : NormedSpace.Dual ℂ E) (hf : ‖f‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : F, ‖y‖ ≤ 1 ∧ ‖f - J y‖ < ε := by
  let t : ℝ := ε / 8
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  obtain ⟨x, hx, hfx⟩ := dual_exists_re_gt_of_lt_norm f (1 - t ^ 2) (by rw [hf]; linarith)
  obtain ⟨y, hy, hyx⟩ := dual_exists_re_gt_of_lt_norm
    (J.toContinuousLinearMap.flip x) (‖x‖ - t ^ 2) (by rw [hnorming]; linarith)
  have hxlower : 1 - t ^ 2 < ‖x‖ :=
    hfx.trans_le ((Complex.re_le_norm (f x)).trans (by simpa only [hf, one_mul] using f.le_opNorm x))
  have hyx' : 1 - 2 * t ^ 2 < (J y x).re := by
    change ‖x‖ - t ^ 2 < (J y x).re at hyx
    linarith
  have hsum : 2 - 3 * t ^ 2 < ‖f + J y‖ := by
    have hre : (f x).re + (J y x).re ≤ ‖f + J y‖ := by
      calc
        _ = ((f + J y) x).re := by rw [ContinuousLinearMap.add_apply, Complex.add_re]
        _ ≤ ‖(f + J y) x‖ := Complex.re_le_norm _
        _ ≤ ‖f + J y‖ := (f + J y).unit_le_opNorm x hx
    linarith
  have hgap := dual_quadratic_gap hsmooth f (J y) 1 (by rw [hf])
    (by simpa only [J.norm_map] using hy) t ht.le
  have hdist : ‖f - J y‖ < ε := by
    have htdist : t * ‖f - J y‖ < 7 * t ^ 2 := by nlinarith
    have hteps : 7 * t ^ 2 < t * ε := by dsimp [t]; nlinarith [sq_pos_of_pos hε]
    exact (mul_lt_mul_left ht).mp (htdist.trans hteps)
  exact ⟨y, hy, hdist⟩

/-- A complete norming isometric image is all of the continuous dual. -/
theorem norming_isometry_surjective_of_quadratic_smoothness [CompleteSpace F]
    (J : F →ₗᵢ[ℂ] NormedSpace.Dual ℂ E)
    (hnorming : ∀ x : E, ‖J.toContinuousLinearMap.flip x‖ = ‖x‖)
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      ‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖ ≤ 2 + 4 * t ^ 2) :
    Function.Surjective J := by
  have hunit : ∀ f : NormedSpace.Dual ℂ E, ‖f‖ = 1 → f ∈ Set.range J := by
    intro f hf
    have hclosed := J.isometry.isClosedEmbedding.isClosed_range
    rw [← hclosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, _, hy⟩ := norming_isometry_unit_dual_approximation J hnorming hsmooth f hf ε hε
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
