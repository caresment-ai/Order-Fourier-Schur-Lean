import Parcet.Analysis.QuarterSourceTrace
import Parcet.Analysis.DualNormingWitness

/-!
# Closing the quarter-interpolation moment estimate

Positive regularization of the source fourth moment and the dual
two-thirds moment can be removed simultaneously from the three-quarter
times one-quarter product. The resulting bound on all actual trace
pairings controls the output fourth root by the previously proved cubic
norming witness. No representation of the full Banach dual is needed.

All statements include zero moments and the zero algebra.
-/

noncomputable section

namespace Parcet.Analysis

open Filter Set
open scoped Topology

/-- The nonnegative fourth root in fractional-power and square-root notation. -/
theorem quarter_rpow_eq_fourth_root (x : ℝ) (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hx]
  norm_num

/-- The conjugate-exponent norm factor, including a zero moment. -/
theorem three_quarter_rpow_eq_dual_root (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 4 : ℝ) = Real.sqrt x * Real.sqrt (Real.sqrt x) := by
  symm
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hx]
  rw [← Real.rpow_add' hx
    (by norm_num : (1 / (2 : ℝ) + 1 / 2 * (1 / 2)) ≠ 0)]
  norm_num

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The actual quarter-interpolation product converges along positive regularization. -/
theorem quarter_moment_product_tendsto (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (F G : A) :
    Tendsto
      (fun ε : ℝ => (dualTraceMoment τ G ε) ^ (3 / 4 : ℝ) *
        (quarterSourceTraceMoment τ F ε) ^ (1 / 4 : ℝ))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 ((dualTraceMoment τ G 0) ^ (3 / 4 : ℝ) *
        (τ ((star F * F) ^ (2 : ℕ))).re ^ (1 / 4 : ℝ))) := by
  have hd : Continuous (fun x : ℝ => x ^ (3 / 4 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hs : Continuous (fun x : ℝ => x ^ (1 / 4 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  exact (hd.continuousAt.tendsto.comp (dual_trace_moment_tendsto τ hpos G)).mul
    (hs.continuousAt.tendsto.comp (quarterSourceTraceMoment_tendsto τ F))

/-- A scalar estimate uniform over positive regularization passes to the exact moments. -/
theorem quarter_moment_product_limit_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (F G : A) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → c ≤
      (dualTraceMoment τ G ε) ^ (3 / 4 : ℝ) *
        (quarterSourceTraceMoment τ F ε) ^ (1 / 4 : ℝ)) :
    c ≤ (dualTraceMoment τ G 0) ^ (3 / 4 : ℝ) *
      (τ ((star F * F) ^ (2 : ℕ))).re ^ (1 / 4 : ℝ) := by
  apply ge_of_tendsto (quarter_moment_product_tendsto τ hpos F G)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

/-- The same closure in the square-root notation of the cubic norming theorem. -/
theorem quarter_moment_product_remove_regularization (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (F G : A) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → c ≤
      (dualTraceMoment τ G ε) ^ (3 / 4 : ℝ) *
        (quarterSourceTraceMoment τ F ε) ^ (1 / 4 : ℝ)) :
    c ≤ Real.sqrt (dualTraceMoment τ G 0) *
      Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) *
        Real.sqrt (Real.sqrt (τ ((star F * F) ^ (2 : ℕ))).re) := by
  have hF : 0 ≤ (τ ((star F * F) ^ (2 : ℕ))).re := by
    simpa only [quarterSourceTraceMoment_zero] using quarterSourceTraceMoment_nonneg τ hpos F 0
  have hlim := quarter_moment_product_limit_bound τ hpos F G c h
  rw [three_quarter_rpow_eq_dual_root _ (dualTraceMoment_nonneg τ hpos G),
    quarter_rpow_eq_fourth_root _ hF] at hlim
  exact hlim

/-- Quarter interpolation against every genuine q test bounds the output
fourth row root by the input fourth column root. The proof uses the
concrete cubic witness, without duality or surjectivity hypotheses. -/
theorem fourth_root_bound_of_quarter_regularized_pairings (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) (F Z : A)
    (hbound : ∀ G : A, ∀ ε : ℝ, 0 < ε →
      ‖τ (Z * G)‖ ≤ (dualTraceMoment τ G ε) ^ (3 / 4 : ℝ) *
        (quarterSourceTraceMoment τ F ε) ^ (1 / 4 : ℝ)) :
    Real.sqrt (Real.sqrt (τ ((Z * star Z) ^ (2 : ℕ))).re) ≤
      Real.sqrt (Real.sqrt (τ ((star F * F) ^ (2 : ℕ))).re) := by
  have h :
      Real.sqrt (Real.sqrt (τ ((Z * star Z) * (Z * star Z))).re) ≤
        Real.sqrt (Real.sqrt (τ ((star F * F) ^ (2 : ℕ))).re) := by
    apply fourth_root_bound_of_dual_pairing τ hpos Z
      (Real.sqrt (Real.sqrt (τ ((star F * F) ^ (2 : ℕ))).re)) (Real.sqrt_nonneg _)
    intro G
    calc
      ‖τ (Z * G)‖ ≤ Real.sqrt (dualTraceMoment τ G 0) *
          Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) *
            Real.sqrt (Real.sqrt (τ ((star F * F) ^ (2 : ℕ))).re) :=
        quarter_moment_product_remove_regularization τ hpos F G ‖τ (Z * G)‖ (hbound G)
      _ = _ := by ring
  simpa only [pow_two] using h

end Parcet.Analysis
