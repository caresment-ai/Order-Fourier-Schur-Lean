import Parcet.Analysis.FiniteDualSmoothness

/-!
# Quadratic smoothness and the full continuous dual

Approximate norming vectors replace the finite-dimensional compactness argument.
The resulting midpoint estimate holds for every continuous functional on an
arbitrary complex normed space, without a representation or norm-attainment
hypothesis.
-/

noncomputable section

namespace Parcet.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every continuous complex functional has unit-ball vectors whose real
evaluation is arbitrarily close to its operator norm. -/
theorem dual_exists_approx_norming_vector (f : NormedSpace.Dual ℂ E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖f‖ - ε < (f x).re := by
  by_cases hneg : ‖f‖ - ε < 0
  · refine ⟨0, by simp, ?_⟩
    simpa only [map_zero, Complex.zero_re] using hneg
  have hnonneg : 0 ≤ ‖f‖ - ε := le_of_not_gt hneg
  by_contra h
  push_neg at h
  have hop : ‖f‖ ≤ ‖f‖ - ε := by
    have hh := ContinuousLinearMap.opNorm_le_of_unit_norm
      (f := f.restrictScalars ℝ) hnonneg (fun x hx => ?_)
    · simpa only [ContinuousLinearMap.norm_restrictScalars] using hh
    obtain ⟨c, hc, hcf⟩ := Complex.exists_norm_eq_mul_self (f x)
    have hr := h (c • x) (by simp only [norm_smul, hc, hx, one_mul, le_refl])
    have heq : (f (c • x)).re = ‖f x‖ := by
      rw [map_smul, smul_eq_mul, ← hcf]
      exact Complex.ofReal_re _
    rw [heq] at hr
    exact hr
  linarith

/-- A strict lower bound for the operator norm is exceeded by a real
evaluation on the closed unit ball. -/
theorem dual_exists_re_gt_of_lt_norm (f : NormedSpace.Dual ℂ E)
    (r : ℝ) (hr : r < ‖f‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ r < (f x).re := by
  obtain ⟨x, hx, hfx⟩ :=
    dual_exists_approx_norming_vector f (‖f‖ - r) (sub_pos.mpr hr)
  refine ⟨x, hx, ?_⟩
  linarith

/-- Quadratic smoothness controls the midpoint gap of the entire continuous
dual. No finite-dimensionality, completeness or norm-attainment assumption is
needed. -/
theorem dual_quadratic_gap
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      ‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖ ≤ 2 + 4 * t ^ 2)
    (f g : NormedSpace.Dual ℂ E) (C : ℝ) (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖f + g‖ + t * ‖f - g‖ ≤ C * (2 + 4 * t ^ 2) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (1 + t)
  have hden : 0 < 1 + t := by linarith
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨x, hx, hfx⟩ := dual_exists_approx_norming_vector (f + g) δ hδ
  obtain ⟨y, hy, hgy⟩ := dual_exists_approx_norming_vector (f - g) δ hδ
  have hvalue : f (x + (t : ℂ) • y) + g (x - (t : ℂ) • y) =
      (f + g) x + (t : ℂ) * ((f - g) y) := by
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    ring
  have hC : 0 ≤ C := (norm_nonneg f).trans hf
  have hpair : ((f + g) x).re + t * ((f - g) y).re ≤
      C * (2 + 4 * t ^ 2) := by
    calc
      _ = (f (x + (t : ℂ) • y) + g (x - (t : ℂ) • y)).re := by
        rw [hvalue]
        simp
      _ ≤ ‖f (x + (t : ℂ) • y)‖ + ‖g (x - (t : ℂ) • y)‖ := by
        rw [Complex.add_re]
        exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
      _ ≤ C * ‖x + (t : ℂ) • y‖ + C * ‖x - (t : ℂ) • y‖ :=
        add_le_add (f.le_of_opNorm_le hf _) (g.le_of_opNorm_le hg _)
      _ = C * (‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖) := by ring
      _ ≤ C * (2 + 4 * t ^ 2) :=
        mul_le_mul_of_nonneg_left (hsmooth x y hx hy t ht) hC
  have herr : δ + t * δ = ε := by
    dsimp [δ]
    field_simp
    ring
  have hgy' := mul_le_mul_of_nonneg_left hgy.le ht
  linarith

end Parcet.Analysis
