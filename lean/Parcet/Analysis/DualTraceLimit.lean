import Parcet.Analysis.DualUniformMoment

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual regularized dual trace moment. -/
def dualTraceMoment (τ : A →ₗ[ℂ] ℂ) (G : A) (ε : ℝ) : ℝ :=
  (τ (cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
    (star G * G))).re

/-- Quantitative trace error: no continuity assumption on the positive
linear functional is needed for this particular spectral family. -/
theorem dual_trace_moment_error (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (he : 0 ≤ ε) :
    0 ≤ dualTraceMoment τ G ε - dualTraceMoment τ G 0 ∧
    dualTraceMoment τ G ε - dualTraceMoment τ G 0 ≤
      (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re := by
  have hm := trace_re_monotone_of_starOrder τ hpos
  obtain ⟨hl, hu⟩ := dual_moment_operator_squeeze G ε he
  have hlow := hm hl
  have hupp := hm hu
  change (τ (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (star G * G))).re ≤ dualTraceMoment τ G ε at hlow
  have hz : dualTraceMoment τ G 0 =
      (τ (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        (star G * G))).re := by
    simp [dualTraceMoment]
  change dualTraceMoment τ G ε ≤
    (τ (algebraMap ℝ A ((ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) +
      cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        (star G * G))).re at hupp
  rw [map_add, Complex.add_re] at hupp
  let r : ℝ := (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
  have hr : algebraMap ℝ A r = (r : ℂ) • (1 : A) := by
    rw [Algebra.smul_def, mul_one]
    exact (IsScalarTower.algebraMap_apply ℝ ℂ A r).symm
  have hscalar : (τ (algebraMap ℝ A r)).re = r * (τ 1).re := by
    rw [hr, map_smul]
    simp [Complex.smul_re]
  change dualTraceMoment τ G ε ≤
    (τ (algebraMap ℝ A r)).re +
      (τ (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
        (star G * G))).re at hupp
  rw [hscalar, ← hz] at hupp
  rw [← hz] at hlow
  exact ⟨sub_nonneg.mpr hlow, by
    change dualTraceMoment τ G ε - dualTraceMoment τ G 0 ≤ r * (τ 1).re
    linarith⟩

/-- Actual trace convergence by squeezing, including at a singular Gram. -/
theorem dual_trace_moment_tendsto (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (G : A) :
    Tendsto (dualTraceMoment τ G) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (dualTraceMoment τ G 0)) := by
  have hr : Continuous (fun ε : ℝ => (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).pow 2
  have hc : Continuous (fun ε : ℝ =>
      dualTraceMoment τ G 0 + (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re) :=
    continuous_const.add (hr.mul continuous_const)
  have ht : Tendsto (fun ε : ℝ =>
      dualTraceMoment τ G 0 + (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (dualTraceMoment τ G 0)) := by
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, add_zero] using
      (hc.continuousAt.continuousWithinAt :
        ContinuousWithinAt (fun ε : ℝ =>
          dualTraceMoment τ G 0 + (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * (τ 1).re)
          (Set.Ioi (0 : ℝ)) 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact sub_nonneg.mp (dual_trace_moment_error τ hpos G ε (le_of_lt hε)).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := (dual_trace_moment_error τ hpos G ε (le_of_lt hε)).2
    linarith

end Parcet.Analysis
