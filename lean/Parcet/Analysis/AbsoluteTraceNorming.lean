import Parcet.Analysis.AbsolutePairingClosure
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul

/-!
# The operator-dual norm of a bounded trace density

The norm below is the existing continuous-linear-map norm on the dual of
the original C*-algebra.  It is not defined by an absolute trace formula.
A regularized polar test proves that this independent norm is exactly the
trace of the CFC absolute value.  No polar decomposition is assumed.
-/

noncomputable section

namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The regularized reciprocal of the absolute value, on the Gram spectrum. -/
def absoluteNormingInverse (Y : A) (δ : ℝ) : A :=
  cfc (fun x : ℝ => (Real.sqrt x + δ)⁻¹) (star Y * Y)

/-- A bounded regularized polar test. -/
def absoluteNormingWitness (Y : A) (δ : ℝ) : A :=
  absoluteNormingInverse Y δ * star Y

omit [PartialOrder A] [StarOrderedRing A] in
theorem absoluteNormingInverse_continuousOn (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    ContinuousOn (fun x : ℝ => (Real.sqrt x + δ)⁻¹)
      (spectrum ℝ (star Y * Y)) := by
  apply (Real.continuous_sqrt.add continuous_const).continuousOn.inv₀
  intro x _
  exact ne_of_gt (by linarith [Real.sqrt_nonneg x])

theorem absoluteNormingWitness_pairing (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    absoluteNormingWitness Y δ * Y =
      cfc (fun x : ℝ => x / (Real.sqrt x + δ)) (star Y * Y) := by
  have hsa := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg Y)
  have hf := absoluteNormingInverse_continuousOn Y δ hδ
  calc
    _ = cfc (fun x : ℝ => (Real.sqrt x + δ)⁻¹) (star Y * Y) *
        cfc (id : ℝ → ℝ) (star Y * Y) := by
      rw [cfc_id ℝ (star Y * Y) hsa]
      simp only [absoluteNormingWitness, absoluteNormingInverse, mul_assoc]
    _ = cfc (fun x : ℝ => (Real.sqrt x + δ)⁻¹ * x) (star Y * Y) :=
      (cfc_mul _ _ _ hf continuous_id.continuousOn).symm
    _ = _ := by
      apply cfc_congr
      intro x _
      dsimp
      ring

theorem absoluteNormingWitness_rowGram (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    absoluteNormingWitness Y δ * star (absoluteNormingWitness Y δ) =
      cfc (fun x : ℝ => x / (Real.sqrt x + δ) ^ 2) (star Y * Y) := by
  have hf := absoluteNormingInverse_continuousOn Y δ hδ
  have hq : ContinuousOn (fun x : ℝ => x / (Real.sqrt x + δ))
      (spectrum ℝ (star Y * Y)) := by
    simpa only [div_eq_mul_inv] using continuous_id.continuousOn.mul hf
  have hs : star (absoluteNormingInverse Y δ) = absoluteNormingInverse Y δ :=
    IsSelfAdjoint.cfc.star_eq
  calc
    _ = (absoluteNormingWitness Y δ * Y) * absoluteNormingInverse Y δ := by
      simp only [absoluteNormingWitness, star_mul, star_star, hs, mul_assoc]
    _ = cfc (fun x : ℝ => x / (Real.sqrt x + δ)) (star Y * Y) *
        cfc (fun x : ℝ => (Real.sqrt x + δ)⁻¹) (star Y * Y) := by
      rw [absoluteNormingWitness_pairing Y δ hδ]
      rfl
    _ = cfc (fun x : ℝ => (x / (Real.sqrt x + δ)) *
        (Real.sqrt x + δ)⁻¹) (star Y * Y) :=
      (cfc_mul _ _ _ hq hf).symm
    _ = _ := by
      apply cfc_congr
      intro x _
      dsimp
      simp only [div_eq_mul_inv, inv_pow, pow_two, mul_inv_rev, mul_assoc]

theorem absoluteNormingWitness_rowGram_le_one (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    absoluteNormingWitness Y δ * star (absoluteNormingWitness Y δ) ≤ 1 := by
  have hsa := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg Y)
  have hf := absoluteNormingInverse_continuousOn Y δ hδ
  have hq : ContinuousOn (fun x : ℝ => x / (Real.sqrt x + δ) ^ 2)
      (spectrum ℝ (star Y * Y)) := by
    simpa only [div_eq_mul_inv, inv_pow] using continuous_id.continuousOn.mul (hf.pow 2)
  rw [absoluteNormingWitness_rowGram Y δ hδ]
  rw [← cfc_const_one ℝ (star Y * Y) hsa,
    cfc_le_iff (ha := hsa) (hf := hq) (hg := continuous_const.continuousOn)]
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg (star_mul_self_nonneg Y) hx
  have hp : 0 < Real.sqrt x + δ := by linarith [Real.sqrt_nonneg x]
  change x / (Real.sqrt x + δ) ^ 2 ≤ 1
  apply (div_le_iff₀ (pow_pos hp 2)).mpr
  nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg x]

/-- These tests belong to the actual operator-norm unit ball, including
singular densities and the zero C*-algebra. -/
theorem absoluteNormingWitness_norm_le_one (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    ‖absoluteNormingWitness Y δ‖ ≤ 1 := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg
    (absoluteNormingWitness Y δ * star (absoluteNormingWitness Y δ))
    (mul_star_self_nonneg _)).mpr (absoluteNormingWitness_rowGram_le_one Y δ hδ)
  rw [CStarRing.norm_self_mul_star] at h
  nlinarith [norm_nonneg (absoluteNormingWitness Y δ)]

theorem absolute_norming_uniform_error (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) :
    0 ≤ Real.sqrt x - x / (Real.sqrt x + δ) ∧
      Real.sqrt x - x / (Real.sqrt x + δ) ≤ δ := by
  have hs := Real.sqrt_nonneg x
  have hs2 := Real.sq_sqrt hx
  have hp : 0 < Real.sqrt x + δ := by linarith
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    nlinarith
  · have hh : Real.sqrt x - δ ≤ x / (Real.sqrt x + δ) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith
    linarith

theorem absoluteNormingWitness_trace_error (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ (τ (CFC.sqrt (star Y * Y))).re -
      (τ (absoluteNormingWitness Y δ * Y)).re ∧
    (τ (CFC.sqrt (star Y * Y))).re -
      (τ (absoluteNormingWitness Y δ * Y)).re ≤ δ * (τ 1).re := by
  have hm := trace_re_monotone_of_starOrder τ hpos
  have hG := star_mul_self_nonneg Y
  have hsa := IsSelfAdjoint.of_nonneg hG
  have hf := absoluteNormingInverse_continuousOn Y δ hδ
  have hq : ContinuousOn (fun x : ℝ => x / (Real.sqrt x + δ))
      (spectrum ℝ (star Y * Y)) := by
    simpa only [div_eq_mul_inv] using continuous_id.continuousOn.mul hf
  have hlo : cfc (fun x : ℝ => x / (Real.sqrt x + δ)) (star Y * Y) ≤
      cfc Real.sqrt (star Y * Y) := by
    rw [cfc_le_iff (ha := hsa) (hf := hq) (hg := Real.continuous_sqrt.continuousOn)]
    intro x hx
    exact sub_nonneg.mp (absolute_norming_uniform_error x δ
      (spectrum_nonneg_of_nonneg hG hx) hδ).1
  have hhi : cfc Real.sqrt (star Y * Y) ≤ algebraMap ℝ A δ +
      cfc (fun x : ℝ => x / (Real.sqrt x + δ)) (star Y * Y) := by
    rw [← cfc_const_add δ _ _ hq hsa,
      cfc_le_iff (ha := hsa) (hf := Real.continuous_sqrt.continuousOn)
        (hg := continuous_const.continuousOn.add hq)]
    intro x hx
    have hh := (absolute_norming_uniform_error x δ
      (spectrum_nonneg_of_nonneg hG hx) hδ).2
    change Real.sqrt x ≤ δ + x / (Real.sqrt x + δ)
    linarith
  have hl := hm hlo
  have hu := hm hhi
  dsimp only at hl hu
  have hs : (τ (algebraMap ℝ A δ)).re = δ * (τ 1).re := by
    rw [Algebra.algebraMap_eq_smul_one, absolute_trace_real_smul]
  rw [map_add, Complex.add_re, hs] at hu
  rw [absoluteNormingWitness_pairing Y δ hδ,
    ← real_cfc_sqrt_eq_canonical _ hG]
  exact ⟨sub_nonneg.mpr hl, by linarith⟩

theorem absoluteNormingWitness_trace_tendsto (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (Y : A) :
    Tendsto (fun δ : ℝ => (τ (absoluteNormingWitness Y δ * Y)).re)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (τ (CFC.sqrt (star Y * Y))).re) := by
  have hc : Continuous (fun δ : ℝ =>
      (τ (CFC.sqrt (star Y * Y))).re - δ * (τ 1).re) := by fun_prop
  have ht : Tendsto (fun δ : ℝ =>
      (τ (CFC.sqrt (star Y * Y))).re - δ * (τ 1).re)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (τ (CFC.sqrt (star Y * Y))).re) := by
    simpa only [ContinuousWithinAt, zero_mul, sub_zero] using
      (hc.continuousAt.continuousWithinAt : ContinuousWithinAt
        (fun δ : ℝ => (τ (CFC.sqrt (star Y * Y))).re - δ * (τ 1).re)
        (Set.Ioi (0 : ℝ)) 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hh := (absoluteNormingWitness_trace_error τ hpos Y δ hδ).2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact sub_nonneg.mp (absoluteNormingWitness_trace_error τ hpos Y δ hδ).1

omit [PartialOrder A] [StarOrderedRing A] in
/-- Right trace density in the ordinary continuous dual of the C*-algebra. -/
def rightTraceDensityFunctional (τ : A →L[ℂ] ℂ) (Y : A) : A →L[ℂ] ℂ :=
  τ.comp ((ContinuousLinearMap.mul ℂ A).flip Y)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] theorem rightTraceDensityFunctional_apply (τ : A →L[ℂ] ℂ) (Y X : A) :
    rightTraceDensityFunctional τ Y X = τ (X * Y) := rfl

/-- Equality with an independently defined operator-dual norm. -/
theorem norm_rightTraceDensityFunctional (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (Y : A) :
    ‖rightTraceDensityFunctional τ Y‖ = (τ (CFC.sqrt (star Y * Y))).re := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (absolute_trace_nonneg τ.toLinearMap hpos Y)
    intro X
    simpa only [rightTraceDensityFunctional_apply, mul_comm] using
      absolute_trace_pairing τ.toLinearMap hpos hcs X Y
  · apply le_of_tendsto (absoluteNormingWitness_trace_tendsto τ.toLinearMap hpos Y)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (Complex.re_le_norm _).trans
      (((rightTraceDensityFunctional τ Y).le_opNorm (absoluteNormingWitness Y δ)).trans
        (mul_le_of_le_one_right (norm_nonneg _)
          (absoluteNormingWitness_norm_le_one Y δ hδ)))

omit [PartialOrder A] [StarOrderedRing A] in
/-- The standard left trace-density functional, with no norm assigned by formula. -/
def traceDensityFunctional (τ : A →L[ℂ] ℂ) (Y : A) : A →L[ℂ] ℂ :=
  τ.comp (ContinuousLinearMap.mul ℂ A Y)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] theorem traceDensityFunctional_apply (τ : A →L[ℂ] ℂ) (Y X : A) :
    traceDensityFunctional τ Y X = τ (Y * X) := rfl

omit [PartialOrder A] [StarOrderedRing A] in
theorem traceDensityFunctional_eq_right (τ : A →L[ℂ] ℂ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X)) (Y : A) :
    traceDensityFunctional τ Y = rightTraceDensityFunctional τ Y := by
  ext X
  exact htr Y X

/-- The usual trace-density realization has its exact absolute-trace norm. -/
theorem norm_traceDensityFunctional (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (Y : A) :
    ‖traceDensityFunctional τ Y‖ = (τ (CFC.sqrt (star Y * Y))).re := by
  rw [traceDensityFunctional_eq_right τ htr Y]
  exact norm_rightTraceDensityFunctional τ hpos hcs Y

end Parcet.Analysis
