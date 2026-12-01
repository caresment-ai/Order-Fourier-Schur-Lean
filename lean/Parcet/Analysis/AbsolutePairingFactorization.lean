import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The inverse square root of the shifted absolute value, expressed directly
on the original Gram spectrum. -/
def absoluteInverseRoot (Y : A) (δ : ℝ) : A :=
  cfc (fun x : ℝ => (Real.sqrt x + δ) ^ (-1 / 2 : ℝ)) (star Y * Y)

/-- The complementary positive square root. -/
def absolutePositiveRoot (Y : A) (δ : ℝ) : A :=
  cfc (fun x : ℝ => (Real.sqrt x + δ) ^ (1 / 2 : ℝ)) (star Y * Y)

omit [PartialOrder A] [StarOrderedRing A] in
theorem absolute_shift_power_continuousOn (Y : A) (δ t : ℝ) (hδ : 0 < δ) :
    ContinuousOn (fun x : ℝ => (Real.sqrt x + δ) ^ t)
      (spectrum ℝ (star Y * Y)) := by
  intro x hx
  have hp : 0 < Real.sqrt x + δ := by linarith [Real.sqrt_nonneg x]
  have hg : Continuous (fun u : ℝ => Real.sqrt u + δ) :=
    Real.continuous_sqrt.add continuous_const
  exact ((hg.continuousAt (x := x)).rpow_const
    (Or.inl (ne_of_gt hp))).continuousWithinAt

/-- The regularized factors are exact inverses, even for singular Y. -/
theorem absolute_roots_mul (Y : A) (δ : ℝ) (hδ : 0 < δ) :
    absoluteInverseRoot Y δ * absolutePositiveRoot Y δ = 1 := by
  rw [absoluteInverseRoot, absolutePositiveRoot,
    ← cfc_mul _ _ _ (absolute_shift_power_continuousOn Y δ _ hδ)
      (absolute_shift_power_continuousOn Y δ _ hδ)]
  calc
    _ = cfc (fun _ : ℝ => 1) (star Y * Y) := by
      apply cfc_congr
      intro x hx
      change (Real.sqrt x + δ) ^ (-1 / 2 : ℝ) *
        (Real.sqrt x + δ) ^ (1 / 2 : ℝ) = 1
      have hp : 0 < Real.sqrt x + δ := by linarith [Real.sqrt_nonneg x]
      rw [← Real.rpow_add hp, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring,
        Real.rpow_zero]
    _ = 1 := by
      simp [cfc_const_one, IsSelfAdjoint.of_nonneg (star_mul_self_nonneg Y)]

/-- An exact factorization inside the original bounded algebra. -/
theorem absolute_pairing_factorization (X Y : A) (δ : ℝ) (hδ : 0 < δ) :
    (X * Y * absoluteInverseRoot Y δ) * absolutePositiveRoot Y δ = X * Y := by
  rw [mul_assoc (X * Y), absolute_roots_mul Y δ hδ, mul_one]

end Parcet.Analysis
