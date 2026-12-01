import Parcet.Analysis.AbsolutePairingFactorization
import Parcet.Analysis.DualCanonicalAbsolute

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The scalar estimate is valid at zero as well as positive spectral points. -/
theorem absolute_scalar_inverse_gram_le (x δ : ℝ) (hx : 0 ≤ x)
    (hδ : 0 < δ) :
    (Real.sqrt x + δ) ^ (-1 / 2 : ℝ) * x *
      (Real.sqrt x + δ) ^ (-1 / 2 : ℝ) ≤ Real.sqrt x := by
  have hp : 0 < Real.sqrt x + δ := by linarith [Real.sqrt_nonneg x]
  calc
    _ = x * ((Real.sqrt x + δ) ^ (-1 / 2 : ℝ) *
      (Real.sqrt x + δ) ^ (-1 / 2 : ℝ)) := by ring
    _ = x / (Real.sqrt x + δ) := by
      rw [← Real.rpow_add hp, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring,
        Real.rpow_neg_one, div_eq_mul_inv]
    _ ≤ Real.sqrt x := by
      apply (div_le_iff₀ hp).2
      nlinarith [Real.sq_sqrt hx, mul_nonneg (Real.sqrt_nonneg x) hδ.le]

theorem absoluteInverseRoot_nonneg (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ absoluteInverseRoot Y δ := by
  unfold absoluteInverseRoot
  apply cfc_nonneg
  intro x hx
  exact Real.rpow_nonneg (by linarith [Real.sqrt_nonneg x]) _

theorem absolutePositiveRoot_nonneg (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ absolutePositiveRoot Y δ := by
  unfold absolutePositiveRoot
  apply cfc_nonneg
  intro x hx
  exact Real.rpow_nonneg (by linarith [Real.sqrt_nonneg x]) _

theorem absolute_inverse_gram_order (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    star (Y * absoluteInverseRoot Y δ) * (Y * absoluteInverseRoot Y δ) ≤
      CFC.sqrt (star Y * Y) := by
  have hs := (IsSelfAdjoint.of_nonneg (absoluteInverseRoot_nonneg Y δ hδ)).star_eq
  have hG : 0 ≤ star Y * Y := star_mul_self_nonneg Y
  have hsa := IsSelfAdjoint.of_nonneg hG
  let g : ℝ → ℝ := fun x => (Real.sqrt x + δ) ^ (-1 / 2 : ℝ)
  have hg : ContinuousOn g (spectrum ℝ (star Y * Y)) :=
    absolute_shift_power_continuousOn Y δ _ hδ
  rw [star_mul, hs, ← mul_assoc, mul_assoc (absoluteInverseRoot Y δ) (star Y),
    ← real_cfc_sqrt_eq_canonical _ hG]
  change cfc g (star Y * Y) * (star Y * Y) * cfc g (star Y * Y) ≤ _
  nth_rw 2 [← cfc_id ℝ (star Y * Y) hsa]
  rw [← cfc_mul _ _ _ hg continuous_id.continuousOn,
    ← cfc_mul _ _ _ (hg.mul continuous_id.continuousOn) hg]
  rw [cfc_le_iff (ha := hsa) (hf := (hg.mul continuous_id.continuousOn).mul hg)
    (hg := Real.continuous_sqrt.continuousOn)]
  intro x hx
  exact absolute_scalar_inverse_gram_le x δ (spectrum_nonneg_of_nonneg hG hx) hδ

theorem absolute_positive_gram_eq (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    star (absolutePositiveRoot Y δ) * absolutePositiveRoot Y δ =
      CFC.sqrt (star Y * Y) + algebraMap ℝ A δ := by
  have hG : 0 ≤ star Y * Y := star_mul_self_nonneg Y
  have hsa := IsSelfAdjoint.of_nonneg hG
  rw [(IsSelfAdjoint.of_nonneg (absolutePositiveRoot_nonneg Y δ hδ)).star_eq,
    absolutePositiveRoot, ← cfc_mul _ _ _
      (absolute_shift_power_continuousOn Y δ _ hδ)
      (absolute_shift_power_continuousOn Y δ _ hδ),
    ← real_cfc_sqrt_eq_canonical _ hG,
    ← cfc_add_const δ Real.sqrt (star Y * Y) Real.continuous_sqrt.continuousOn hsa]
  apply cfc_congr
  intro x hx
  change (Real.sqrt x + δ) ^ (1 / 2 : ℝ) *
    (Real.sqrt x + δ) ^ (1 / 2 : ℝ) = Real.sqrt x + δ
  have hp : 0 < Real.sqrt x + δ := by linarith [Real.sqrt_nonneg x]
  rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one]

end Parcet.Analysis
