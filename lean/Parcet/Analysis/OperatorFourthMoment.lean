import Parcet.Analysis.OperatorPairingInterpolation
import Parcet.Analysis.FourthMomentDualWitness

/-!
# Fourth-moment interpolation from the two operator endpoints

The cubic dual test closes the scalar interpolation estimate into an
actual fourth-root estimate. Degenerate source and target algebras are
included, so the concrete theorem can also cover empty matrix indices.
-/

noncomputable section
namespace Parcet.Analysis

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]
variable [PartialOrder B] [StarOrderedRing B]

/-- Interpolate an actual continuous linear operator from its operator-norm
and tracial quadratic bounds. No fourth-moment bound or duality theorem
is assumed. The conclusion also holds for trivial algebras. -/
theorem operator_fourth_moment_bound
    (T : A →L[ℂ] B) (τA : A →ₗ[ℂ] ℂ) (τB : B →L[ℂ] ℂ)
    (hpos : ∀ X : B, 0 ≤ (τB (star X * X)).re)
    (hcs : ∀ X Y : B, ‖τB (X * Y)‖ ≤
      Real.sqrt (τB (star X * X)).re * Real.sqrt (τB (star Y * Y)).re)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h_op : ∀ X : A, ‖T X‖ ≤ a * ‖X‖)
    (h₂ : ∀ X : A, Real.sqrt (τB (star (T X) * T X)).re ≤
      b * Real.sqrt (τA (star X * X)).re)
    (F : A) :
    Real.sqrt (Real.sqrt (τB ((T F * star (T F)) * (T F * star (T F)))).re) ≤
      Real.sqrt (a * b) *
        Real.sqrt (Real.sqrt (τA ((star F * F) * (star F * F))).re) := by
  classical
  by_cases hA : Subsingleton A
  · letI := hA
    simp [Subsingleton.elim F 0]
  · letI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    by_cases hB : Subsingleton B
    · letI := hB
      have hTF : T F = 0 := Subsingleton.elim _ _
      simp only [hTF, star_zero, zero_mul, map_zero, Complex.zero_re, Real.sqrt_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · letI : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
      apply fourth_root_bound_of_dual_pairing τB.toLinearMap hpos (T F)
        (Real.sqrt (a * b) *
          Real.sqrt (Real.sqrt (τA ((star F * F) * (star F * F))).re))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      intro G
      calc
        _ ≤ Real.sqrt (a * b) * Real.sqrt (dualTraceMoment τB.toLinearMap G 0) *
            Real.sqrt (Real.sqrt (dualTraceMoment τB.toLinearMap G 0)) *
            Real.sqrt (Real.sqrt (τA ((star F * F) * (star F * F))).re) :=
          operator_pairing_unregularized T τA τB hpos hcs a b ha hb h_op h₂ F G
        _ = _ := by ring

end Parcet.Analysis
