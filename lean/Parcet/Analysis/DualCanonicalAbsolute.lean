import Parcet.Analysis.DualLeftSqrtTrace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The real CFC square root agrees with the canonical positive square
root of a nonnegative element, by uniqueness. -/
theorem real_cfc_sqrt_eq_canonical (a : A) (ha : 0 ≤ a) :
    cfc Real.sqrt a = CFC.sqrt a := by
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  have hn : 0 ≤ cfc Real.sqrt a := by
    apply cfc_nonneg
    intro x hx
    exact Real.sqrt_nonneg x
  have hm : cfc Real.sqrt a * cfc Real.sqrt a = a := by
    calc
      _ = cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) a :=
        (cfc_mul Real.sqrt Real.sqrt a Real.continuous_sqrt.continuousOn
          Real.continuous_sqrt.continuousOn).symm
      _ = cfc (id : ℝ → ℝ) a := by
        apply cfc_congr
        intro x hx
        change Real.sqrt x * Real.sqrt x = x
        rw [← pow_two, Real.sq_sqrt (spectrum_nonneg_of_nonneg ha hx)]
      _ = a := cfc_id ℝ a hsa
  exact (CFC.sqrt_unique hm hn).symm

variable [Nontrivial A]

/-- The actual left boundary estimate in terms of the canonical positive
square root of the Gram, i.e. the operator absolute value. -/
theorem dual_actual_left_absolute_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    (τ (CFC.sqrt
      (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
        dualTestFamily G (CFC.log (regularizedGram G ε)) z))).re ≤
      (τ (cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        (star G * G))).re := by
  rw [← real_cfc_sqrt_eq_canonical _ (star_mul_self_nonneg _)]
  exact dual_actual_left_sqrt_trace_bound τ hpos G ε hε z hz

end Parcet.Analysis
