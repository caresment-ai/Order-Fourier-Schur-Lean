import Parcet.Analysis.DualTraceLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Regularized dual spectral moment in the original bounded algebra. -/
def dualOperatorMoment (G : A) (ε : ℝ) : A :=
  cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G)

/-- The operator norm error has the same uniform scalar modulus.
This includes singular Grams and requires no trace. -/
theorem dual_operator_moment_norm_error (G : A) (ε : ℝ) (he : 0 ≤ ε) :
    ‖dualOperatorMoment G ε - dualOperatorMoment G 0‖ ≤
      (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hr : Continuous (fun x : ℝ => x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hf : Continuous (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) := hr.pow 2
  have hg : Continuous (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (hr.comp (continuous_id.add continuous_const)).pow 2
  have hz : dualOperatorMoment G 0 =
      cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) := by
    simp [dualOperatorMoment]
  rw [hz, dualOperatorMoment, ← cfc_sub _ _ _ hg.continuousOn hf.continuousOn]
  apply norm_cfc_le (sq_nonneg _)
  intro x hx
  obtain ⟨hl, hu⟩ := dual_moment_uniform_error x ε
    (spectrum_nonneg_of_nonneg hG hx) he
  change ‖((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) -
    (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)‖ ≤ (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
  rw [Real.norm_eq_abs, abs_of_nonneg hl]
  exact hu

/-- Norm convergence of the actual regularized dual spectral operator. -/
theorem dual_operator_moment_tendsto (G : A) :
    Tendsto (dualOperatorMoment G) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (dualOperatorMoment G 0)) := by
  have hr : Continuous (fun ε : ℝ => (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).pow 2
  have ht : Tendsto (fun ε : ℝ => (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hr.continuousAt.continuousWithinAt :
        ContinuousWithinAt (fun ε : ℝ => (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
          (Set.Ioi (0 : ℝ)) 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Filter.Eventually.of_forall (fun ε => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact dual_operator_moment_norm_error G ε (le_of_lt hε)

end Parcet.Analysis
