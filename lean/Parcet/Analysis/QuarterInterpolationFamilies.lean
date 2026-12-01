import Parcet.Analysis.ActualPairingInterpolation
import Parcet.Analysis.LeftBoundaryNorm

/-!
# Actual tracial source and dual families at parameter one quarter

The source is the regularized polar-power family with exponent `4*z`;
the dual family has exponent `(4/3)*(1-z)`. Both are expressed in the
existing bounded-algebra exponential construction, so their value at
one quarter is exact even when the input is singular.

The source left endpoint and dual right endpoint are contractions in
operator norm. The dual left endpoint has its actual absolute trace
bounded by the regularized two-thirds moment. No polar decomposition
or analytic-family hypothesis is assumed.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The actual fourth-power source family centered at one quarter. -/
def quarterSourceFamily (F L : A) (z : ℂ) : A :=
  sourceFamily F L (2 * z)

/-- The actual conjugate-exponent test family centered at one quarter. -/
def quarterDualFamily (G K : A) (z : ℂ) : A :=
  sourceFamily G K ((2 / 3 : ℂ) * (1 - z))

theorem quarterSourceFamily_differentiable (F L : A) :
    Differentiable ℂ (quarterSourceFamily F L) :=
  (sourceFamily_differentiable F L).comp ((differentiable_const (2 : ℂ)).mul differentiable_id)

theorem quarterDualFamily_differentiable (G K : A) :
    Differentiable ℂ (quarterDualFamily G K) :=
  (sourceFamily_differentiable G K).comp
    ((differentiable_const (2 / 3 : ℂ)).mul
      ((differentiable_const (1 : ℂ)).sub differentiable_id))

@[simp] theorem quarterSourceFamily_quarter (F L : A) :
    quarterSourceFamily F L (1 / 4 : ℂ) = F := by
  unfold quarterSourceFamily
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, sourceFamily_midpoint]

@[simp] theorem quarterDualFamily_quarter (G K : A) :
    quarterDualFamily G K (1 / 4 : ℂ) = G := by
  unfold quarterDualFamily
  rw [show (2 / 3 : ℂ) * (1 - 1 / 4) = 1 / 2 by norm_num, sourceFamily_midpoint]

theorem quarterSourceFamily_parameter_re (z : ℂ) : (2 * z).re = 2 * z.re := by
  simp [Complex.mul_re]

theorem quarterDualFamily_parameter_re (z : ℂ) :
    ((2 / 3 : ℂ) * (1 - z)).re = (2 / 3 : ℝ) * (1 - z.re) := by
  norm_num [Complex.mul_re, Complex.div_re, Complex.normSq]

/-- The dual family is the previously verified dual family at twice the parameter. -/
theorem quarterDualFamily_eq_dualTestFamily (G K : A) (z : ℂ) :
    quarterDualFamily G K z = dualTestFamily G K (2 * z) := by
  unfold quarterDualFamily dualTestFamily
  congr 1
  ring

/-- Imaginary-direction norm invariance gives a bound on any finite real strip. -/
theorem sourceFamily_uniform_bound_between (F L : A) (hL : IsSelfAdjoint L)
    (a b : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖sourceFamily F L z‖ ≤ M := by
  have hc : Continuous (fun x : ℝ => ‖sourceFamily F L (x : ℂ)‖) :=
    ((sourceFamily_differentiable F L).continuous.comp Complex.continuous_ofReal).norm
  have hk : IsCompact ((fun x : ℝ => ‖sourceFamily F L (x : ℂ)‖) '' Set.Icc a b) :=
    isCompact_Icc.image hc
  obtain ⟨M, hM⟩ := hk.bddAbove
  refine ⟨M, fun z hza hzb => ?_⟩
  rw [sourceFamily_norm_real F L hL]
  exact hM ⟨z.re, ⟨hza, hzb⟩, rfl⟩

theorem quarterSourceFamily_uniform_bound (F L : A) (hL : IsSelfAdjoint L) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖quarterSourceFamily F L z‖ ≤ M := by
  obtain ⟨M, hM⟩ := sourceFamily_uniform_bound_between F L hL 0 2
  refine ⟨M, fun z hz0 hz1 => ?_⟩
  apply hM
  · rw [quarterSourceFamily_parameter_re]
    linarith
  · rw [quarterSourceFamily_parameter_re]
    linarith

theorem quarterDualFamily_uniform_bound (G K : A) (hK : IsSelfAdjoint K) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖quarterDualFamily G K z‖ ≤ M := by
  obtain ⟨M, hM⟩ := sourceFamily_uniform_bound G K hK
  refine ⟨M, fun z hz0 hz1 => ?_⟩
  apply hM
  · rw [quarterDualFamily_parameter_re]
    linarith
  · rw [quarterDualFamily_parameter_re]
    linarith

section Endpoints

variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

/-- The actual source contracts in operator norm on the left boundary. -/
theorem quarterSourceFamily_left_norm (F : A) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 0) :
    ‖quarterSourceFamily F (CFC.log (regularizedGram F ε)) z‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI := hA
    rw [Subsingleton.elim (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) 0,
      norm_zero]
    exact zero_le_one
  · letI := hA
    apply sourceFamily_left_norm F hε
    rw [quarterSourceFamily_parameter_re, hz, mul_zero]

/-- The actual q test contracts in operator norm on the right boundary. -/
theorem quarterDualFamily_right_norm (G : A) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 1) :
    ‖quarterDualFamily G (CFC.log (regularizedGram G ε)) z‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI := hA
    rw [Subsingleton.elim (quarterDualFamily G (CFC.log (regularizedGram G ε)) z) 0,
      norm_zero]
    exact zero_le_one
  · letI := hA
    apply sourceFamily_left_norm G hε
    rw [quarterDualFamily_parameter_re, hz, sub_self, mul_zero]

omit [IsOrderedAddMonoid A] in
/-- The left test has the genuine absolute-trace bound of exponent four thirds. -/
theorem quarterDualFamily_left_absolute_trace_bound (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (G : A) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    (τ (CFC.sqrt
      (star (quarterDualFamily G (CFC.log (regularizedGram G ε)) z) *
        quarterDualFamily G (CFC.log (regularizedGram G ε)) z))).re ≤
      dualTraceMoment τ G ε := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI := hA
    have hτ : ∀ X : A, τ X = 0 := by
      intro X
      rw [Subsingleton.elim X 0, map_zero]
    simp only [dualTraceMoment, hτ, Complex.zero_re, le_refl]
  · letI := hA
    rw [quarterDualFamily_eq_dualTestFamily]
    apply dual_actual_left_absolute_trace_bound τ hpos G ε hε
    rw [quarterSourceFamily_parameter_re, hz, mul_zero]

end Endpoints

end Parcet.Analysis
