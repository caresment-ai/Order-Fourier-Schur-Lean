import Parcet.Analysis.QuarterInterpolationFamilies

/-!
# The absolute-trace endpoint of the quarter source family

At real part one, the source Gram is the single spectral function
`x * (x + ε)^3` of the original Gram. Its positive square root is at
most `(x + ε)^2` by scalar calculus on that same spectrum. This proves
the actual absolute-trace bound without asserting operator monotonicity
for noncommuting square roots.

The regularized endpoint moment is a polynomial in ε and converges to
the fourth column moment. The final endpoint and limit include the
zero algebra; no nonempty matrix-index hypothesis is required.
-/

noncomputable section

namespace Parcet.Analysis

open Filter Set
open scoped Topology

/-- The scalar inequality needed on the nonnegative Gram spectrum. -/
theorem quarter_source_real_sqrt_bound (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    Real.sqrt (x * (x + ε) ^ (3 : ℕ)) ≤ (x + ε) ^ (2 : ℕ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg _, ?_⟩
  calc
    x * (x + ε) ^ (3 : ℕ) ≤ (x + ε) * (x + ε) ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε)
        (pow_nonneg (add_nonneg hx hε) 3)
    _ = ((x + ε) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring

variable {A : Type*} [CStarAlgebra A]

section SpectralEndpoint

variable [PartialOrder A] [StarOrderedRing A]

/-- The actual right endpoint Gram, with the fourth-power source parameter. -/
theorem quarterSourceFamily_right_gram_spectral [Nontrivial A]
    (F : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    star (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) *
        quarterSourceFamily F (CFC.log (regularizedGram F ε)) z =
      cfc (fun x : ℝ => x * (x + ε) ^ (3 : ℕ)) (star F * F) := by
  unfold quarterSourceFamily
  rw [sourceFamily_gram F _ (2 * z) (regularizedGram_log_selfAdjoint F ε)
    (regularizedGram_log_commute F ε (regularizedGram_exp_log F hε)),
    quarterSourceFamily_parameter_re, hz]
  norm_num
  have hr (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
  simpa only [Complex.ofReal_ofNat, hr, add_comm ε] using
    dual_gram_mul_scaled_exp F ε 3 hε

/-- Real CFC identifies the positive square root of that actual Gram. -/
theorem quarterSourceFamily_right_sqrt_spectral [Nontrivial A]
    (F : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    cfc Real.sqrt
      (star (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) *
        quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) =
      cfc (fun x : ℝ => Real.sqrt (x * (x + ε) ^ (3 : ℕ))) (star F * F) := by
  rw [quarterSourceFamily_right_gram_spectral F hε z hz]
  have hf : Continuous (fun x : ℝ => x * (x + ε) ^ (3 : ℕ)) := by fun_prop
  exact (cfc_comp' Real.sqrt (fun x : ℝ => x * (x + ε) ^ (3 : ℕ))
    (star F * F) Real.continuous_sqrt.continuousOn hf.continuousOn
    (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg F))).symm

/-- The canonical absolute value is bounded by the square of the regularized Gram. -/
theorem quarterSourceFamily_right_absolute_order
    (F : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    CFC.sqrt
      (star (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) *
        quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) ≤
      (regularizedGram F ε) ^ (2 : ℕ) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI := hA
    exact le_of_eq (Subsingleton.elim _ _)
  · letI := hA
    rw [← real_cfc_sqrt_eq_canonical _ (star_mul_self_nonneg _),
      quarterSourceFamily_right_sqrt_spectral F hε z hz]
    have hsa : IsSelfAdjoint (star F * F) :=
      IsSelfAdjoint.of_nonneg (star_mul_self_nonneg F)
    have hs : Continuous (fun x : ℝ => x + ε) := continuous_id.add continuous_const
    have hshift : cfc (fun x : ℝ => x + ε) (star F * F) = regularizedGram F ε := by
      calc
        _ = cfc (id : ℝ → ℝ) (star F * F) + algebraMap ℝ A ε :=
          cfc_add_const ε id (star F * F) continuous_id.continuousOn hsa
        _ = regularizedGram F ε := by
          rw [cfc_id ℝ (star F * F) hsa]
          exact add_comm _ _
    have hsq : cfc (fun x : ℝ => (x + ε) ^ (2 : ℕ)) (star F * F) =
        (regularizedGram F ε) ^ (2 : ℕ) := by
      rw [cfc_pow (fun x : ℝ => x + ε) 2 (star F * F) hs.continuousOn hsa, hshift]
    rw [← hsq]
    have hf : Continuous (fun x : ℝ => Real.sqrt (x * (x + ε) ^ (3 : ℕ))) := by
      fun_prop
    rw [cfc_le_iff (ha := hsa) (hf := hf.continuousOn) (hg := (hs.pow 2).continuousOn)]
    intro x hx
    exact quarter_source_real_sqrt_bound x ε
      (spectrum_nonneg_of_nonneg (star_mul_self_nonneg F) hx) hε.le

/-- Positive traces give the actual source endpoint needed at parameter one quarter. -/
theorem quarterSourceFamily_right_absolute_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (F : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 1) :
    (τ (CFC.sqrt
      (star (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) *
        quarterSourceFamily F (CFC.log (regularizedGram F ε)) z))).re ≤
      (τ ((regularizedGram F ε) ^ (2 : ℕ))).re :=
  trace_re_monotone_of_starOrder τ hpos
    (quarterSourceFamily_right_absolute_order F hε z hz)

end SpectralEndpoint

/-- The concrete regularized fourth moment governing the source endpoint. -/
def quarterSourceTraceMoment (τ : A →ₗ[ℂ] ℂ) (F : A) (ε : ℝ) : ℝ :=
  (τ ((regularizedGram F ε) ^ (2 : ℕ))).re

theorem quarterSourceTraceMoment_nonneg (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (F : A) (ε : ℝ) :
    0 ≤ quarterSourceTraceMoment τ F ε := by
  have h := hpos (regularizedGram F ε)
  rw [(regularizedGram_selfAdjoint F ε).star_eq, ← pow_two] at h
  exact h

@[simp] theorem quarterSourceTraceMoment_zero (τ : A →ₗ[ℂ] ℂ) (F : A) :
    quarterSourceTraceMoment τ F 0 = (τ ((star F * F) ^ (2 : ℕ))).re := by
  simp only [quarterSourceTraceMoment, regularizedGram, map_zero, zero_add]

/-- The source endpoint moment has an exact scalar-polynomial regularization. -/
theorem quarterSourceTraceMoment_expand (τ : A →ₗ[ℂ] ℂ) (F : A) (ε : ℝ) :
    quarterSourceTraceMoment τ F ε =
      (τ ((star F * F) ^ (2 : ℕ))).re +
        2 * ε * (τ (star F * F)).re + ε ^ (2 : ℕ) * (τ 1).re := by
  have hs : algebraMap ℝ A ε = (ε : ℂ) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (IsScalarTower.algebraMap_smul ℂ ε (1 : A)).symm
  have hexpand : (regularizedGram F ε) ^ (2 : ℕ) =
      (star F * F) ^ (2 : ℕ) + (ε : ℂ) • (star F * F) +
        (ε : ℂ) • (star F * F) + ((ε : ℂ) ^ (2 : ℕ)) • (1 : A) := by
    rw [pow_two, regularizedGram, hs, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]
    abel
  rw [quarterSourceTraceMoment, hexpand]
  simp [← Complex.ofReal_pow, Complex.mul_re]
  ring

/-- No continuity assumption on the trace is needed for this polynomial family. -/
theorem quarterSourceTraceMoment_continuous (τ : A →ₗ[ℂ] ℂ) (F : A) :
    Continuous (quarterSourceTraceMoment τ F) := by
  change Continuous (fun ε : ℝ => quarterSourceTraceMoment τ F ε)
  simp only [quarterSourceTraceMoment_expand]
  fun_prop

/-- Positive regularization tends to the exact fourth column moment. -/
theorem quarterSourceTraceMoment_tendsto (τ : A →ₗ[ℂ] ℂ) (F : A) :
    Tendsto (quarterSourceTraceMoment τ F) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (τ ((star F * F) ^ (2 : ℕ))).re) := by
  simpa only [ContinuousWithinAt, quarterSourceTraceMoment_zero] using
    ((quarterSourceTraceMoment_continuous τ F).continuousAt.continuousWithinAt :
      ContinuousWithinAt (quarterSourceTraceMoment τ F) (Set.Ioi (0 : ℝ)) 0)

end Parcet.Analysis
