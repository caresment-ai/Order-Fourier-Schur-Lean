import Parcet.Analysis.DualTraceLimit

/-!
# An explicit dual test for the fourth tracial moment

The cubic test `(star Z * Z) * star Z` turns the dual `4/3` moment into
the fourth row moment of `Z`. This gives a fourth-root bound from a
uniform scalar pairing estimate without abstract Lp duality, trace
cyclicity, or faithfulness. Zero moments are handled explicitly.
-/

noncomputable section

namespace Parcet.Analysis

/-- Cancel the three dual root factors, including at a zero moment. -/
theorem fourth_root_le_of_dual_moment_bound (N K : ℝ) (hN : 0 ≤ N)
    (hK : 0 ≤ K)
    (h : N ≤ K * Real.sqrt N * Real.sqrt (Real.sqrt N)) :
    Real.sqrt (Real.sqrt N) ≤ K := by
  let r : ℝ := Real.sqrt (Real.sqrt N)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = N := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = N := by rw [hr2, Real.sq_sqrt hN]
  change r ≤ K
  by_cases hz : r = 0
  · simpa only [hz] using hK
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    apply (mul_le_mul_iff_of_pos_right (pow_pos hp 3)).mp
    calc
      r * r ^ 3 = N := by rw [← hr4]; ring
      _ ≤ K * Real.sqrt N * r := h
      _ = K * r ^ 3 := by rw [← hr2]; ring

variable {A : Type*} [CStarAlgebra A]

/-- The unnormalized cubic dual test for a fourth-moment estimate. -/
def fourthMomentDualWitness (Z : A) : A :=
  (star Z * Z) * star Z

/-- Its pairing with `Z` is the square of the row Gram. -/
theorem fourthMomentDualWitness_pairing (Z : A) :
    Z * fourthMomentDualWitness Z = (Z * star Z) ^ 2 := by
  simp only [fourthMomentDualWitness, pow_two, mul_assoc]

/-- Its Gram is the cube of the row Gram; no commutation is used. -/
theorem fourthMomentDualWitness_gram (Z : A) :
    star (fourthMomentDualWitness Z) * fourthMomentDualWitness Z =
      (Z * star Z) ^ 3 := by
  simp only [fourthMomentDualWitness, star_mul, star_star, pow_succ,
    pow_zero, one_mul, mul_assoc]

/-- Positivity on squares suffices for the fourth row moment. -/
theorem fourth_row_moment_nonneg (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (Z : A) :
    0 ≤ (τ ((Z * star Z) ^ 2)).re := by
  simpa only [star_mul, star_star, pow_two] using hpos (Z * star Z)

variable [PartialOrder A] [StarOrderedRing A]

/-- A nonnegative cube has the expected real cube root, including at zero. -/
theorem nonneg_cube_rpow_third (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The real dual-moment function takes a positive cube to its square. -/
theorem dual_moment_cfc_cube (P : A) (hP : 0 ≤ P) :
    cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (P ^ 3) = P ^ 2 := by
  have hsa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg hP
  have hf : Continuous (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).pow 2
  calc
    _ = cfc (fun x : ℝ => ((x ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) P :=
      (cfc_comp_pow (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        3 P hf.continuousOn hsa).symm
    _ = cfc (fun x : ℝ => x ^ (2 : ℕ)) P := by
      apply cfc_congr
      intro x hx
      change ((x ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = x ^ (2 : ℕ)
      rw [nonneg_cube_rpow_third x (spectrum_nonneg_of_nonneg hP hx)]
    _ = P ^ 2 := cfc_pow_id P 2 hsa

/-- The dual `4/3` moment of the cubic test is exactly the fourth row
moment. This is an algebraic CFC identity for any complex linear functional. -/
theorem dualTraceMoment_fourthMomentDualWitness (τ : A →ₗ[ℂ] ℂ) (Z : A) :
    dualTraceMoment τ (fourthMomentDualWitness Z) 0 =
      (τ ((Z * star Z) ^ 2)).re := by
  simp only [dualTraceMoment, add_zero, fourthMomentDualWitness_gram]
  rw [dual_moment_cfc_cube (Z * star Z) (mul_star_self_nonneg Z)]

/-- A bound against all actual dual tests controls the fourth row root.
Neither trace cyclicity nor faithfulness nor completed Lp spaces are needed. -/
theorem fourth_root_bound_of_dual_pairing (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (Z : A) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ G : A, ‖τ (Z * G)‖ ≤
      K * Real.sqrt (dualTraceMoment τ G 0) *
        Real.sqrt (Real.sqrt (dualTraceMoment τ G 0))) :
    Real.sqrt (Real.sqrt (τ ((Z * star Z) * (Z * star Z))).re) ≤ K := by
  have h := hbound (fourthMomentDualWitness Z)
  rw [fourthMomentDualWitness_pairing,
    dualTraceMoment_fourthMomentDualWitness] at h
  have hreal := (Complex.re_le_norm (τ ((Z * star Z) ^ 2))).trans h
  simpa only [pow_two] using fourth_root_le_of_dual_moment_bound
    (τ ((Z * star Z) ^ 2)).re K (fourth_row_moment_nonneg τ hpos Z) hK hreal

end Parcet.Analysis
