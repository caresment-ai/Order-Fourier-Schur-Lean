import Parcet.Analysis.DualQuadraticSmoothness

/-!
# Cubic-scale smoothness of the dual of a fourth-power Clarkson space

The fourth-power Clarkson estimate gives a concrete modulus on the full
continuous dual. The parameter is written as a cube so that all scalar
estimates are polynomial: at scale `s^3` the error is at most `2*s^4`.
Only approximate norming vectors are used; no reflexivity, compactness
or norm-attainment theorem enters the argument.
-/

noncomputable section

namespace Parcet.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem clarkson_scalar_cubic_bound (a b s : ℝ)
    (h : a ^ 4 + b ^ 4 ≤ 16) : a + s ^ 3 * b ≤ 2 + 2 * s ^ 4 := by
  have ha := mul_nonneg (sq_nonneg (a - 2))
    (add_nonneg (sq_nonneg (a + 2)) (by norm_num : (0 : ℝ) ≤ 8))
  have hb := mul_nonneg (sq_nonneg (b - 2 * s))
    (add_nonneg (sq_nonneg (b + 2 * s))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg s)))
  nlinarith [sq_nonneg (s ^ 2)]

/-- Fourth-power Clarkson on a space yields a dimension-free smoothness
estimate on its entire continuous dual at the scale `s^3`. -/
theorem dual_cubic_scale_smoothness
    (hclarkson : ∀ x y : E, ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤
      8 * (‖x‖ ^ 4 + ‖y‖ ^ 4))
    (f g : NormedSpace.Dual ℂ E) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖f + (s ^ 3 : ℂ) • g‖ + ‖f - (s ^ 3 : ℂ) • g‖ ≤ 2 + 2 * s ^ 4 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨x, hx, hfx⟩ := dual_exists_approx_norming_vector
    (f + (s ^ 3 : ℂ) • g) (ε / 2) hhalf
  obtain ⟨y, hy, hgy⟩ := dual_exists_approx_norming_vector
    (f - (s ^ 3 : ℂ) • g) (ε / 2) hhalf
  have hvalue : (f + (s ^ 3 : ℂ) • g) x + (f - (s ^ 3 : ℂ) • g) y =
      f (x + y) + (s ^ 3 : ℂ) * g (x - y) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, map_add, map_sub, smul_eq_mul]
    ring
  have hx4 : ‖x‖ ^ 4 ≤ 1 := by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 4]
  have hy4 : ‖y‖ ^ 4 ≤ 1 := by nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 4]
  have hcl : ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 16 := by
    have hh := hclarkson x y
    linarith
  have hpair : ((f + (s ^ 3 : ℂ) • g) x).re +
      ((f - (s ^ 3 : ℂ) • g) y).re ≤ 2 + 2 * s ^ 4 := by
    calc
      _ = (f (x + y)).re + s ^ 3 * (g (x - y)).re := by
        rw [← Complex.add_re, hvalue]
        simp only [← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ ≤ ‖f (x + y)‖ + s ^ 3 * ‖g (x - y)‖ :=
        add_le_add (Complex.re_le_norm _)
          (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (pow_nonneg hs 3))
      _ ≤ ‖x + y‖ + s ^ 3 * ‖x - y‖ := by
        exact add_le_add (by simpa only [one_mul] using f.le_of_opNorm_le hf (x + y))
          (mul_le_mul_of_nonneg_left
            (by simpa only [one_mul] using g.le_of_opNorm_le hg (x - y)) (pow_nonneg hs 3))
      _ ≤ 2 + 2 * s ^ 4 := clarkson_scalar_cubic_bound _ _ s hcl
  linarith

/-- The cubic-scale smoothness bound gives the matching full-dual gap. -/
theorem dual_cubic_scale_gap
    (hsmooth : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      ‖x + (s ^ 3 : ℂ) • y‖ + ‖x - (s ^ 3 : ℂ) • y‖ ≤ 2 + 2 * s ^ 4)
    (f g : NormedSpace.Dual ℂ E) (C : ℝ) (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ C)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖f + g‖ + s ^ 3 * ‖f - g‖ ≤ C * (2 + 2 * s ^ 4) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (1 + s ^ 3)
  have ht : 0 ≤ s ^ 3 := pow_nonneg hs 3
  have hden : 0 < 1 + s ^ 3 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨x, hx, hfx⟩ := dual_exists_approx_norming_vector (f + g) δ hδ
  obtain ⟨y, hy, hgy⟩ := dual_exists_approx_norming_vector (f - g) δ hδ
  have hvalue : f (x + (s ^ 3 : ℂ) • y) + g (x - (s ^ 3 : ℂ) • y) =
      (f + g) x + (s ^ 3 : ℂ) * ((f - g) y) := by
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    ring
  have hC : 0 ≤ C := (norm_nonneg f).trans hf
  have hpair : ((f + g) x).re + s ^ 3 * ((f - g) y).re ≤
      C * (2 + 2 * s ^ 4) := by
    calc
      _ = (f (x + (s ^ 3 : ℂ) • y) + g (x - (s ^ 3 : ℂ) • y)).re := by
        rw [hvalue]
        simp only [← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ ≤ ‖f (x + (s ^ 3 : ℂ) • y)‖ + ‖g (x - (s ^ 3 : ℂ) • y)‖ := by
        rw [Complex.add_re]
        exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
      _ ≤ C * ‖x + (s ^ 3 : ℂ) • y‖ + C * ‖x - (s ^ 3 : ℂ) • y‖ :=
        add_le_add (f.le_of_opNorm_le hf _) (g.le_of_opNorm_le hg _)
      _ = C * (‖x + (s ^ 3 : ℂ) • y‖ + ‖x - (s ^ 3 : ℂ) • y‖) := by ring
      _ ≤ C * (2 + 2 * s ^ 4) :=
        mul_le_mul_of_nonneg_left (hsmooth x y hx hy s hs) hC
  have herr : δ + s ^ 3 * δ = ε := by
    dsimp [δ]
    field_simp
    ring
  have hgy' := mul_le_mul_of_nonneg_left hgy.le ht
  linarith

/-- The smoothness estimate transports to any linearly isometric subspace
of the full dual; no surjectivity of this inclusion is needed. -/
theorem isometric_dual_cubic_scale_smoothness
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J : F →ₗᵢ[ℂ] NormedSpace.Dual ℂ E)
    (hclarkson : ∀ x y : E, ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤
      8 * (‖x‖ ^ 4 + ‖y‖ ^ 4))
    (x y : F) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ‖x + (s ^ 3 : ℂ) • y‖ + ‖x - (s ^ 3 : ℂ) • y‖ ≤ 2 + 2 * s ^ 4 := by
  have h := dual_cubic_scale_smoothness hclarkson
    (J x) (J y) (by simpa only [J.norm_map] using hx)
    (by simpa only [J.norm_map] using hy) s hs
  have hadd : J (x + (s ^ 3 : ℂ) • y) = J x + (s ^ 3 : ℂ) • J y := by
    simp only [map_add, map_smul]
  have hsub : J (x - (s ^ 3 : ℂ) • y) = J x - (s ^ 3 : ℂ) • J y := by
    simp only [map_sub, map_smul]
  rw [← hadd, ← hsub, J.norm_map, J.norm_map] at h
  exact h

end Parcet.Analysis
