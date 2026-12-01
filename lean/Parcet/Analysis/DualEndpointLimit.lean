import Parcet.Analysis.DualOperatorNormLimit

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual endpoint bounds in terms of a single trace moment function. -/
theorem dual_endpoint_moment_bounds (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (ε : ℝ) (hε : 0 < ε) (z w : ℂ)
    (hz : z.re = 0) (hw : w.re = 1) :
    (τ (CFC.sqrt
      (star (dualTestFamily G (CFC.log (regularizedGram G ε)) z) *
        dualTestFamily G (CFC.log (regularizedGram G ε)) z))).re ≤
        dualTraceMoment τ G ε ∧
    (τ (star (dualTestFamily G (CFC.log (regularizedGram G ε)) w) *
      dualTestFamily G (CFC.log (regularizedGram G ε)) w)).re ≤
        dualTraceMoment τ G 0 := by
  constructor
  · exact dual_actual_left_absolute_trace_bound τ hpos G ε hε z hz
  · simpa only [dualTraceMoment, add_zero] using
      dual_actual_right_trace_bound τ hpos G ε hε w hw

omit [Nontrivial A] in
/-- Remove dual regularization from a uniform scalar estimate with
both endpoint moment factors. The estimate itself is an explicit
hypothesis; this theorem proves its limit for the actual trace moments. -/
theorem dual_trace_endpoint_remove_regularization (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (r c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      c ≤ Real.sqrt (dualTraceMoment τ G ε * r)) :
    c ≤ Real.sqrt (dualTraceMoment τ G 0 * r) := by
  have hm := dual_trace_moment_tendsto τ hpos G
  have hc : Continuous (fun x : ℝ => Real.sqrt (x * r)) :=
    Real.continuous_sqrt.comp (continuous_id.mul continuous_const)
  have ht : Tendsto (fun ε : ℝ => Real.sqrt (dualTraceMoment τ G ε * r))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (Real.sqrt (dualTraceMoment τ G 0 * r))) :=
    (hc.continuousAt : ContinuousAt (fun x : ℝ => Real.sqrt (x * r))
      (dualTraceMoment τ G 0)).tendsto.comp hm
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

omit [Nontrivial A] in
/-- Simultaneous source fourth-moment and dual trace-moment limit.
Both regularizations can tend to zero along the same positive parameter.
The regularized interpolation inequality remains an explicit hypothesis. -/
theorem source_dual_moment_remove_regularization (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) (m n c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      c ≤ Real.sqrt (dualTraceMoment τ G ε) *
        Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) *
        Real.sqrt (Real.sqrt (m + ε * n))) :
    c ≤ Real.sqrt (dualTraceMoment τ G 0) *
        Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) *
        Real.sqrt (Real.sqrt m) := by
  have hm := dual_trace_moment_tendsto τ hpos G
  have hs : Continuous (fun ε : ℝ => Real.sqrt (Real.sqrt (m + ε * n))) := by
    fun_prop
  have ht : Tendsto (fun ε : ℝ => Real.sqrt (Real.sqrt (m + ε * n)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (Real.sqrt (Real.sqrt m))) := by
    simpa only [ContinuousWithinAt, zero_mul, add_zero] using
      (hs.continuousAt.continuousWithinAt :
        ContinuousWithinAt (fun ε : ℝ => Real.sqrt (Real.sqrt (m + ε * n)))
          (Set.Ioi (0 : ℝ)) 0)
  have hroot : Tendsto (fun ε : ℝ => Real.sqrt (dualTraceMoment τ G ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (Real.sqrt (dualTraceMoment τ G 0))) :=
    (Real.continuous_sqrt.continuousAt :
      ContinuousAt Real.sqrt (dualTraceMoment τ G 0)).tendsto.comp hm
  have htotal := (hroot.mul (tendsto_const_nhds (x :=
      Real.sqrt (Real.sqrt (dualTraceMoment τ G 0))))).mul ht
  apply ge_of_tendsto htotal
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

end Parcet.Analysis
