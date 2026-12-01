import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Cauchy convergence from compatible contractive compressions

A bounded directed family satisfying the p=4 Clarkson inequality is Cauchy
when every earlier element is a contractive image of the midpoint with a
later element. The assumption is stated as the resulting norm inequality.
-/

namespace Parcet.Analysis

variable {E J : Type*} [NormedAddCommGroup E] [Nonempty J] [SemilatticeSup J]

theorem clarkson_four_cauchySeq (u : J → E)
    (hclarkson : ∀ i j, ‖u i + u j‖ ^ 4 + ‖u i - u j‖ ^ 4 ≤
      8 * (‖u i‖ ^ 4 + ‖u j‖ ^ 4))
    (hcompatible : ∀ i j, i ≤ j → 2 * ‖u i‖ ≤ ‖u i + u j‖)
    (hbounded : BddAbove (Set.range (fun i => ‖u i‖ ^ 4))) : CauchySeq u := by
  let M := sSup (Set.range (fun i => ‖u i‖ ^ 4))
  have hM (i : J) : ‖u i‖ ^ 4 ≤ M := le_csSup hbounded ⟨i, rfl⟩
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have hε4 : 0 < ε ^ 4 := pow_pos hε 4
  obtain ⟨v, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun i => ‖u i‖ ^ 4))
    (show M - ε ^ 4 / 8 < M by linarith)
  refine ⟨i, ?_⟩
  intro j hij
  have hsum := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (norm_nonneg (u i))) (hcompatible i j hij) 4
  have hcl := hclarkson i j
  have hdiff : ‖u i - u j‖ ^ 4 < ε ^ 4 := by
    have hj := hM j
    nlinarith
  rw [dist_eq_norm, norm_sub_rev]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 4 ≠ 0)).mp hdiff

end Parcet.Analysis
