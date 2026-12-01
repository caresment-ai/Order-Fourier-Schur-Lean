import Parcet.Analysis.ClarksonDirectedCauchy

/-! # Directed Cauchy convergence from a quadratic dual midpoint gap -/

namespace Parcet.Analysis

variable {E J : Type*} [NormedAddCommGroup E] [Nonempty J] [SemilatticeSup J]

theorem quadratic_gap_cauchySeq (u : J → E)
    (hgap : ∀ i j (t : ℝ), 0 ≤ t →
      ‖u i + u j‖ + t * ‖u i - u j‖ ≤
        max ‖u i‖ ‖u j‖ * (2 + 4 * t ^ 2))
    (hcompatible : ∀ i j, i ≤ j → 2 * ‖u i‖ ≤ ‖u i + u j‖)
    (hbounded : BddAbove (Set.range (fun i => ‖u i‖))) : CauchySeq u := by
  let M := sSup (Set.range (fun i => ‖u i‖))
  have hM (i : J) : ‖u i‖ ≤ M := le_csSup hbounded ⟨i, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg (u (Classical.choice inferInstance))).trans (hM _)
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  let t := ε / (8 * (M + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  have ht_eq : t * (8 * (M + 1)) = ε := by
    exact div_mul_cancel₀ ε (by positivity)
  obtain ⟨v, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun i => ‖u i‖))
    (show M - ε * t / 8 < M by nlinarith)
  refine ⟨i, ?_⟩
  intro j hij
  have hg := hgap i j t ht.le
  have hc := hcompatible i j hij
  have hmax : max ‖u i‖ ‖u j‖ ≤ M := max_le (hM i) (hM j)
  have hb := mul_le_mul_of_nonneg_right hmax
    (show 0 ≤ 2 + 4 * t ^ 2 by positivity)
  have hsmall : 4 * M * t < ε / 2 := by nlinarith
  have hsmall' := mul_lt_mul_of_pos_right hsmall ht
  have hdiff : ‖u i - u j‖ < ε := by
    nlinarith
  simpa only [dist_eq_norm, norm_sub_rev] using hdiff

end Parcet.Analysis
