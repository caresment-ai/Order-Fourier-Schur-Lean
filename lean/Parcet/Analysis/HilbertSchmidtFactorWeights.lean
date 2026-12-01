import Parcet.Analysis.NonnegativeRealCfcPowers

/-!
# Regularized scalar weights for Hilbert--Schmidt factorization

The positive three-eighths weight and its inverse are constructed by the
actual CFC on a nonnegative operator. They multiply to one for positive
regularization. Their fractional and residual moments provide the sharp
S8/3 times S8 factorization cost in the matrix application.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The positive regularized three-eighths power. -/
def hsFactorWeight (P : A) (ε : ℝ) : A :=
  cfc (fun x : ℝ => (x + ε) ^ (3 / 8 : ℝ)) P

/-- Its inverse, defined on the positive regularized spectrum. -/
def hsFactorInverseWeight (P : A) (ε : ℝ) : A :=
  cfc (fun x : ℝ => ((x + ε) ^ (3 / 8 : ℝ))⁻¹) P

theorem hsFactorWeight_continuous (ε : ℝ) :
    Continuous (fun x : ℝ => (x + ε) ^ (3 / 8 : ℝ)) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 8 : ℝ))).comp
    (continuous_id.add continuous_const)

theorem hsFactorInverseWeight_continuousOn (P : A) (hP : 0 ≤ P)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ => ((x + ε) ^ (3 / 8 : ℝ))⁻¹) (spectrum ℝ P) := by
  apply (hsFactorWeight_continuous ε).continuousOn.inv₀
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg hP hx
  exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)

omit [PartialOrder A] [StarOrderedRing A] in
theorem hsFactorWeight_selfAdjoint (P : A) (ε : ℝ) :
    IsSelfAdjoint (hsFactorWeight P ε) := IsSelfAdjoint.cfc

omit [PartialOrder A] [StarOrderedRing A] in
theorem hsFactorInverseWeight_selfAdjoint (P : A) (ε : ℝ) :
    IsSelfAdjoint (hsFactorInverseWeight P ε) := IsSelfAdjoint.cfc

/-- Exact cancellation, including the zero algebra. -/
theorem hsFactorWeight_mul_inverse (P : A) (hP : 0 ≤ P)
    {ε : ℝ} (hε : 0 < ε) :
    hsFactorWeight P ε * hsFactorInverseWeight P ε = 1 := by
  rw [hsFactorWeight, hsFactorInverseWeight, ← cfc_mul _ _ _
    (hsFactorWeight_continuous ε).continuousOn
    (hsFactorInverseWeight_continuousOn P hP hε), ← cfc_const_one ℝ P]
  apply cfc_congr
  intro x hx
  dsimp only
  have hx0 := spectrum_nonneg_of_nonneg hP hx
  exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by linarith) _))

/-- The 8/3 moment of the regularized weight is the original shifted operator. -/
theorem hsFactorWeight_fractional_gram (P : A) (hP : 0 ≤ P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    cfc (fun x : ℝ => x ^ (4 / 3 : ℝ))
      (star (hsFactorWeight P ε) * hsFactorWeight P ε) =
        P + algebraMap ℝ A ε := by
  rw [(hsFactorWeight_selfAdjoint P ε).star_eq, ← pow_two, hsFactorWeight,
    ← cfc_pow _ 2 _ (hsFactorWeight_continuous ε).continuousOn
      (IsSelfAdjoint.of_nonneg hP),
    ← cfc_comp' _ _ _
      (Real.continuous_rpow_const (by norm_num : 0 ≤ (4 / 3 : ℝ))).continuousOn
      ((hsFactorWeight_continuous ε).pow 2).continuousOn (IsSelfAdjoint.of_nonneg hP)]
  have he : cfc (fun x : ℝ => (((x + ε) ^ (3 / 8 : ℝ)) ^ (2 : ℕ)) ^ (4 / 3 : ℝ)) P =
      cfc (fun x : ℝ => x + ε) P := by
    apply cfc_congr
    intro x hx
    dsimp only
    have hx0 : 0 ≤ x + ε := add_nonneg (spectrum_nonneg_of_nonneg hP hx) hε
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0]
    norm_num
  rw [he]
  calc
    _ = cfc (id : ℝ → ℝ) P + algebraMap ℝ A ε :=
      cfc_add_const ε id P continuous_id.continuousOn (IsSelfAdjoint.of_nonneg hP)
    _ = _ := by rw [cfc_id ℝ P (IsSelfAdjoint.of_nonneg hP)]

/-- The residual row Gram is a single real spectral function. -/
theorem hsFactorInverseWeight_gram (P : A) (hP : 0 ≤ P)
    {ε : ℝ} (hε : 0 < ε) :
    hsFactorInverseWeight P ε * P * hsFactorInverseWeight P ε =
      cfc (fun x : ℝ => x / ((x + ε) ^ (3 / 8 : ℝ)) ^ (2 : ℕ)) P := by
  have hi := hsFactorInverseWeight_continuousOn P hP hε
  calc
    _ = (cfc (fun x : ℝ => ((x + ε) ^ (3 / 8 : ℝ))⁻¹) P *
        cfc (id : ℝ → ℝ) P) * cfc (fun x : ℝ => ((x + ε) ^ (3 / 8 : ℝ))⁻¹) P := by
      rw [cfc_id ℝ P (IsSelfAdjoint.of_nonneg hP)]
      rfl
    _ = cfc (fun x : ℝ => (((x + ε) ^ (3 / 8 : ℝ))⁻¹ * x) *
        ((x + ε) ^ (3 / 8 : ℝ))⁻¹) P := by
      rw [← cfc_mul _ _ _ hi continuous_id.continuousOn,
        ← cfc_mul _ _ _ (hi.mul continuous_id.continuousOn) hi]
      rfl
    _ = _ := by
      apply cfc_congr
      intro x _
      dsimp only
      simp only [div_eq_mul_inv, inv_pow, pow_two]
      ring

/-- The scalar moment comparison is sharp as the regularization vanishes. -/
theorem hsFactorInverseWeight_fourth_scalar (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε) :
    (x / ((x + ε) ^ (3 / 8 : ℝ)) ^ (2 : ℕ)) ^ (4 : ℕ) ≤ x + ε := by
  have hy : 0 < x + ε := by linarith
  have hf : ((x + ε) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) = (x + ε) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num [Real.rpow_natCast]
    exact Real.rpow_natCast _ 3
  rw [div_pow, ← pow_mul, hf]
  apply (div_le_iff₀ (pow_pos hy 3)).mpr
  calc
    x ^ 4 ≤ (x + ε) ^ 4 := pow_le_pow_left₀ hx (by linarith) 4
    _ = (x + ε) * (x + ε) ^ 3 := by ring

/-- Actual operator inequality for the fourth power of the residual row Gram. -/
theorem hsFactorInverseWeight_fourth_le (P : A) (hP : 0 ≤ P)
    {ε : ℝ} (hε : 0 < ε) :
    (hsFactorInverseWeight P ε * P * hsFactorInverseWeight P ε) ^ (4 : ℕ) ≤
      P + algebraMap ℝ A ε := by
  have hi := hsFactorInverseWeight_continuousOn P hP hε
  have hg : ContinuousOn
      (fun x : ℝ => x / ((x + ε) ^ (3 / 8 : ℝ)) ^ (2 : ℕ)) (spectrum ℝ P) := by
    simpa only [div_eq_mul_inv, inv_pow] using continuous_id.continuousOn.mul (hi.pow 2)
  have hs : cfc (fun x : ℝ => x + ε) P = P + algebraMap ℝ A ε := by
    calc
      _ = cfc (id : ℝ → ℝ) P + algebraMap ℝ A ε :=
        cfc_add_const ε id P continuous_id.continuousOn (IsSelfAdjoint.of_nonneg hP)
      _ = _ := by rw [cfc_id ℝ P (IsSelfAdjoint.of_nonneg hP)]
  rw [hsFactorInverseWeight_gram P hP hε, ← cfc_pow _ 4 _ hg
    (IsSelfAdjoint.of_nonneg hP), ← hs]
  apply (cfc_le_iff _ _ P (hf := hg.pow 4)
    (hg := (continuous_id.add continuous_const).continuousOn)
    (ha := IsSelfAdjoint.of_nonneg hP)).mpr
  intro x hx
  exact hsFactorInverseWeight_fourth_scalar x ε (spectrum_nonneg_of_nonneg hP hx) hε

end Parcet.Analysis
