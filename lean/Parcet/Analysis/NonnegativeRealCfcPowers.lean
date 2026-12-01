import Parcet.Analysis.DualNormingWitness

/-!
# Real nonnegative powers in the self-adjoint CFC

Explicit composition and product identities for the real CFC on positive
operators. These include singular operators and the zero algebra.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Products of nonnegative real powers use the actual real CFC. -/
theorem nonnegative_cfc_rpow_mul (a : A) (ha : 0 ≤ a)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    cfc (fun x : ℝ => x ^ r) a * cfc (fun x : ℝ => x ^ s) a =
      cfc (fun x : ℝ => x ^ (r + s)) a := by
  rw [← cfc_mul _ _ _ (Real.continuous_rpow_const hr).continuousOn
    (Real.continuous_rpow_const hs).continuousOn]
  apply cfc_congr
  intro x hx
  exact (Real.rpow_add_of_nonneg (spectrum_nonneg_of_nonneg ha hx) hr hs).symm

/-- Natural powers of a real CFC power multiply the exponents. -/
theorem nonnegative_cfc_rpow_pow (a : A) (ha : 0 ≤ a)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    cfc (fun x : ℝ => x ^ r) a ^ n =
      cfc (fun x : ℝ => x ^ (r * n)) a := by
  rw [← cfc_pow _ n _ (Real.continuous_rpow_const hr).continuousOn
    (IsSelfAdjoint.of_nonneg ha)]
  apply cfc_congr
  intro x hx
  dsimp only
  rw [← Real.rpow_natCast, ← Real.rpow_mul (spectrum_nonneg_of_nonneg ha hx)]

/-- Composition of nonnegative real powers multiplies the exponents. -/
theorem nonnegative_cfc_rpow_comp (a : A) (ha : 0 ≤ a)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    cfc (fun x : ℝ => x ^ s) (cfc (fun x : ℝ => x ^ r) a) =
      cfc (fun x : ℝ => x ^ (r * s)) a := by
  rw [← cfc_comp' _ _ _ (Real.continuous_rpow_const hs).continuousOn
    (Real.continuous_rpow_const hr).continuousOn (IsSelfAdjoint.of_nonneg ha)]
  apply cfc_congr
  intro x hx
  exact (Real.rpow_mul (spectrum_nonneg_of_nonneg ha hx) r s).symm

/-- Applying a nonnegative power to a natural power of a positive operator. -/
theorem nonnegative_cfc_rpow_nat_pow (a : A) (ha : 0 ≤ a)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    cfc (fun x : ℝ => x ^ r) (a ^ n) =
      cfc (fun x : ℝ => x ^ ((n : ℝ) * r)) a := by
  rw [← cfc_comp_pow _ n _ (Real.continuous_rpow_const hr).continuousOn
    (IsSelfAdjoint.of_nonneg ha)]
  apply cfc_congr
  intro x hx
  dsimp only
  rw [← Real.rpow_natCast, ← Real.rpow_mul (spectrum_nonneg_of_nonneg ha hx)]

end Parcet.Analysis
