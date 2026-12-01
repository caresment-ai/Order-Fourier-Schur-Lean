import Parcet.Analysis.FourthMomentDualWitness

/-!
# A regularized norming witness for the tracial four-thirds moment

The inverse cube root is used only after positive regularization. All
limits include singular Gram operators. No abstract Lp duality is assumed.
-/

noncomputable section

namespace Parcet.Analysis

open Filter Set
open scoped Topology

theorem dual_pairing_uniform_error (x ε : ℝ) (hx : 0 ≤ x) (he : 0 < ε) :
    0 ≤ (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) - x / ((x + ε) ^ (1 / 3 : ℝ)) ∧
    (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) - x / ((x + ε) ^ (1 / 3 : ℝ)) ≤
      (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
  let a := x ^ (1 / 3 : ℝ)
  let b := (x + ε) ^ (1 / 3 : ℝ)
  let d := ε ^ (1 / 3 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hd : 0 ≤ d := Real.rpow_nonneg he.le _
  have hab : a ≤ b := Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have hdb : d ≤ b := Real.rpow_le_rpow he.le (by linarith) (by norm_num)
  have hb3 : b ^ 3 = x + ε := dual_real_cube_root_cube _ (by linarith)
  have hd3 : d ^ 3 = ε := dual_real_cube_root_cube _ he.le
  constructor
  · exact sub_nonneg.mpr (dual_right_real_power_bound x ε hx he)
  · change a ^ 2 - x / b ≤ d ^ 2
    have hab2 : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hediv : ε / b ≤ d ^ 2 := by
      apply (div_le_iff₀ hb).mpr
      calc
        ε = d ^ 2 * d := by rw [← hd3]; ring
        _ ≤ d ^ 2 * b := mul_le_mul_of_nonneg_left hdb (sq_nonneg d)
    have hbd : b ^ 2 - x / b = ε / b := by
      apply (mul_right_cancel₀ hb.ne')
      rw [sub_mul, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne']
      nlinarith [hb3]
    exact (sub_le_sub_right hab2 _).trans (hbd ▸ hediv)

theorem dual_norming_fourth_scalar_bound (x ε : ℝ) (hx : 0 ≤ x) (he : 0 < ε) :
    (x / ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) ≤
      (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
  let a := x ^ (1 / 3 : ℝ)
  let b := (x + ε) ^ (1 / 3 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hab : a ≤ b := Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have ha3 : a ^ 3 = x := dual_real_cube_root_cube _ hx
  have hq : x / b ^ 2 ≤ a := by
    apply (div_le_iff₀ (pow_pos hb 2)).mpr
    have hs : a ^ 2 ≤ b ^ 2 := by nlinarith
    calc
      x = a * a ^ 2 := by rw [← ha3]; ring
      _ ≤ a * b ^ 2 := mul_le_mul_of_nonneg_left hs ha
  have hq0 : 0 ≤ x / b ^ 2 := div_nonneg hx (sq_nonneg b)
  change (x / b ^ 2) ^ 2 ≤ a ^ 2
  nlinarith

section Operator

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

def dualNormingInverseRoot (G : A) (ε : ℝ) : A :=
  cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ))⁻¹) (star G * G)

def dualNormingWitness (G : A) (ε : ℝ) : A :=
  dualNormingInverseRoot G ε * star G

theorem dualNormingInverseRoot_continuousOn (G : A) (ε : ℝ) (he : 0 < ε) :
    ContinuousOn (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ))⁻¹)
      (spectrum ℝ (star G * G)) := by
  have hr : Continuous (fun x : ℝ => (x + ε) ^ (1 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).comp
      (continuous_id.add continuous_const)
  apply hr.continuousOn.inv₀
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg (star_mul_self_nonneg G) hx
  exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)

theorem dualNormingWitness_pairing (G : A) (ε : ℝ) (he : 0 < ε) :
    dualNormingWitness G ε * G =
      cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ))) (star G * G) := by
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg G)
  have hf := dualNormingInverseRoot_continuousOn G ε he
  calc
    _ = cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ))⁻¹) (star G * G) *
        cfc (id : ℝ → ℝ) (star G * G) := by
      rw [cfc_id ℝ (star G * G) hsa]
      simp only [dualNormingWitness, dualNormingInverseRoot, mul_assoc]
    _ = cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ))⁻¹ * x) (star G * G) :=
      (cfc_mul _ _ _ hf continuous_id.continuousOn).symm
    _ = _ := by
      apply cfc_congr
      intro x _
      dsimp
      ring

theorem dualNormingWitness_rowGram (G : A) (ε : ℝ) (he : 0 < ε) :
    dualNormingWitness G ε * star (dualNormingWitness G ε) =
      cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        (star G * G) := by
  have hf := dualNormingInverseRoot_continuousOn G ε he
  have hq : ContinuousOn (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ)))
      (spectrum ℝ (star G * G)) := by
    simpa only [div_eq_mul_inv] using continuous_id.continuousOn.mul hf
  have hstar : star (dualNormingInverseRoot G ε) = dualNormingInverseRoot G ε :=
    IsSelfAdjoint.cfc.star_eq
  calc
    _ = (dualNormingWitness G ε * G) * dualNormingInverseRoot G ε := by
      simp only [dualNormingWitness, star_mul, star_star, hstar, mul_assoc]
    _ = cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ))) (star G * G) *
        cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ))⁻¹) (star G * G) := by
      rw [dualNormingWitness_pairing G ε he]
      rfl
    _ = cfc (fun x : ℝ => (x / ((x + ε) ^ (1 / 3 : ℝ))) *
        ((x + ε) ^ (1 / 3 : ℝ))⁻¹) (star G * G) :=
      (cfc_mul _ _ _ hq hf).symm
    _ = _ := by
      apply cfc_congr
      intro x _
      dsimp
      simp only [div_eq_mul_inv, inv_pow, pow_two, mul_inv_rev, mul_assoc]

theorem dualNormingWitness_fourth_order (G : A) (ε : ℝ) (he : 0 < ε) :
    (dualNormingWitness G ε * star (dualNormingWitness G ε)) ^ 2 ≤
      cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) := by
  have hf := dualNormingInverseRoot_continuousOn G ε he
  have hq : ContinuousOn (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (spectrum ℝ (star G * G)) := by
    simpa only [div_eq_mul_inv, inv_pow] using continuous_id.continuousOn.mul (hf.pow 2)
  have hr : Continuous (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).pow 2
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg G)
  rw [dualNormingWitness_rowGram G ε he, ← cfc_pow _ 2 _ hq,
    cfc_le_iff (ha := hsa) (hf := hq.pow 2) (hg := hr.continuousOn)]
  intro x hx
  exact dual_norming_fourth_scalar_bound x ε
    (spectrum_nonneg_of_nonneg (star_mul_self_nonneg G) hx) he

theorem dualNormingWitness_trace_error (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (he : 0 < ε) :
    0 ≤ dualTraceMoment τ G 0 - (τ (dualNormingWitness G ε * G)).re ∧
    dualTraceMoment τ G 0 - (τ (dualNormingWitness G ε * G)).re ≤
      (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re := by
  have hm := trace_re_monotone_of_starOrder τ hpos
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg G)
  have hf := dualNormingInverseRoot_continuousOn G ε he
  have hq : ContinuousOn (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ)))
      (spectrum ℝ (star G * G)) := by
    simpa only [div_eq_mul_inv] using continuous_id.continuousOn.mul hf
  have hr : Continuous (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).pow 2
  have hu : cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) ≤
      algebraMap ℝ A ((ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) +
        cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ))) (star G * G) := by
    rw [← cfc_const_add _ _ _ hq hsa,
      cfc_le_iff (ha := hsa) (hf := hr.continuousOn)
        (hg := continuous_const.continuousOn.add hq)]
    intro x hx
    have h := (dual_pairing_uniform_error x ε
      (spectrum_nonneg_of_nonneg (star_mul_self_nonneg G) hx) he).2
    change (x ^ (1 / 3 : ℝ)) ^ 2 ≤
      (ε ^ (1 / 3 : ℝ)) ^ 2 + x / ((x + ε) ^ (1 / 3 : ℝ))
    linarith
  have hlo := hm (dual_right_spectral_order G ε he)
  have hhi := hm hu
  dsimp only at hlo hhi
  rw [map_add, Complex.add_re] at hhi
  let r : ℝ := (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
  have heq : algebraMap ℝ A r = (r : ℂ) • (1 : A) := by
    rw [Algebra.smul_def, mul_one]
    exact (IsScalarTower.algebraMap_apply ℝ ℂ A r).symm
  have hs : (τ (algebraMap ℝ A r)).re = r * (τ 1).re := by
    rw [heq, map_smul]
    simp [Complex.smul_re]
  change (τ (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G))).re ≤
    (τ (algebraMap ℝ A r)).re +
      (τ (cfc (fun x : ℝ => x / ((x + ε) ^ (1 / 3 : ℝ))) (star G * G))).re at hhi
  rw [hs] at hhi
  rw [dualNormingWitness_pairing G ε he]
  simp only [dualTraceMoment, add_zero]
  exact ⟨sub_nonneg.mpr hlo, by change _ ≤ r * (τ 1).re; linarith⟩

theorem dualNormingWitness_trace_tendsto (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (G : A) :
    Tendsto (fun ε : ℝ => (τ (dualNormingWitness G ε * G)).re)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (dualTraceMoment τ G 0)) := by
  have hr : Continuous (fun ε : ℝ => (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).pow 2
  have hc : Continuous (fun ε : ℝ =>
      dualTraceMoment τ G 0 - (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re) :=
    continuous_const.sub (hr.mul continuous_const)
  have ht : Tendsto (fun ε : ℝ =>
      dualTraceMoment τ G 0 - (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (dualTraceMoment τ G 0)) := by
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, sub_zero] using
      (hc.continuousAt.continuousWithinAt : ContinuousWithinAt
        (fun ε : ℝ => dualTraceMoment τ G 0 -
          (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re) (Set.Ioi (0 : ℝ)) 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have h := (dualNormingWitness_trace_error τ hpos G ε he).2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact sub_nonneg.mp (dualNormingWitness_trace_error τ hpos G ε he).1

theorem dualNormingWitness_fourth_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (he : 0 < ε) :
    (τ ((dualNormingWitness G ε * star (dualNormingWitness G ε)) ^ 2)).re ≤
      dualTraceMoment τ G 0 := by
  simpa only [dualTraceMoment, add_zero] using
    trace_re_monotone_of_starOrder τ hpos (dualNormingWitness_fourth_order G ε he)

theorem dualTraceMoment_nonneg (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (G : A) :
    0 ≤ dualTraceMoment τ G 0 := by
  have hp : 0 ≤ cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (star G * G) := cfc_nonneg (fun x _ => sq_nonneg _)
  simpa only [map_zero, Complex.zero_re, dualTraceMoment, add_zero] using
    trace_re_monotone_of_starOrder τ hpos hp

/-- Converse to four/four-thirds Hölder: bounded pairings against all
fourth-moment tests bound the actual four-thirds fractional trace root.
The regularized witness works even when the Gram has zero in its spectrum. -/
theorem dual_trace_root_le_of_pairing_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ F : A, ‖τ (F * G)‖ ≤
      K * Real.sqrt (Real.sqrt (τ ((F * star F) ^ 2)).re)) :
    Real.sqrt (dualTraceMoment τ G 0) *
      Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) ≤ K := by
  have hm0 := dualTraceMoment_nonneg τ hpos G
  have hm : dualTraceMoment τ G 0 ≤
      K * Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) := by
    apply le_of_tendsto (dualNormingWitness_trace_tendsto τ hpos G)
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (Complex.re_le_norm _).trans ((hbound (dualNormingWitness G ε)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
        (dualNormingWitness_fourth_trace_bound τ hpos G ε he))) hK))
  let r := Real.sqrt (Real.sqrt (dualTraceMoment τ G 0))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.sqrt (dualTraceMoment τ G 0) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  change Real.sqrt (dualTraceMoment τ G 0) * r ≤ K
  by_cases hz : r = 0
  · simpa only [hz, mul_zero] using hK
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    apply (mul_le_mul_iff_of_pos_right hp).mp
    calc
      (Real.sqrt (dualTraceMoment τ G 0) * r) * r =
          dualTraceMoment τ G 0 := by
        rw [mul_assoc, ← pow_two, hr2, Real.mul_self_sqrt hm0]
      _ ≤ K * r := hm

end Operator

end Parcet.Analysis
