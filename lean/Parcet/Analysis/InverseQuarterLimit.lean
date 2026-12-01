import Parcet.Analysis.InverseQuarterFamily

/-!
# Removing the inverse family's source regularization in the genuine quotient

Only a continuous right-boundary cost is passed to the limit. The value
of the family at one quarter is exact for every regularization, so no
limit or topology change of the prescribed core element is involved.
-/

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A]

theorem inverseQuarterFamily_reconstructed_quarter (LA LB X : A) (δ : ℝ) :
    inverseQuarterFamily LA LB (NormedSpace.exp ℂ LA * X * NormedSpace.exp ℂ LB) δ
        ((1 / 4 : ℝ) : ℂ) = X := by
  rw [inverseQuarterFamily_quarter]
  have hl : NormedSpace.exp ℂ (-LA) * NormedSpace.exp ℂ LA = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl LA).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hr : NormedSpace.exp ℂ LB * NormedSpace.exp ℂ (-LB) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl LB).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  calc
    _ = (NormedSpace.exp ℂ (-LA) * NormedSpace.exp ℂ LA) * X *
        (NormedSpace.exp ℂ LB * NormedSpace.exp ℂ (-LB)) := by simp only [mul_assoc]
    _ = X := by rw [hl, hr, one_mul, mul_one]

variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

theorem inverseQuarterFamily_calderon_limit (j : A →L[ℂ] E₁)
    (LA LB U : A) (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB)
    (C : ℝ → ℝ) (hC : ContinuousAt C 0)
    (hCpos : ∀ δ : ℝ, 0 < δ → 0 < C δ)
    (hright : ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, z.re = 1 →
      ‖j (inverseQuarterFamily LA LB U δ z)‖ ≤ C δ) :
    ‖calderonCore j ((1 / 4 : ℝ) : ℂ)
      (NormedSpace.exp ℂ (-LA) * U * NormedSpace.exp ℂ (-LB))‖ ≤ C 0 ^ (1 / 4 : ℝ) := by
  have ht : Tendsto (fun δ : ℝ => C δ ^ (1 / 4 : ℝ)) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (C 0 ^ (1 / 4 : ℝ))) :=
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).continuousAt.comp hC).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact inverseQuarterFamily_calderon_bound j LA LB U hδ hLA hLB (hCpos δ hδ) (hright δ hδ)

theorem inverseQuarterFamily_reconstructed_calderon_limit (j : A →L[ℂ] E₁)
    (LA LB X U : A) (hU : U = NormedSpace.exp ℂ LA * X * NormedSpace.exp ℂ LB)
    (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB)
    (C : ℝ → ℝ) (hC : ContinuousAt C 0)
    (hCpos : ∀ δ : ℝ, 0 < δ → 0 < C δ)
    (hright : ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, z.re = 1 →
      ‖j (inverseQuarterFamily LA LB U δ z)‖ ≤ C δ) :
    ‖calderonCore j ((1 / 4 : ℝ) : ℂ) X‖ ≤ C 0 ^ (1 / 4 : ℝ) := by
  have he : NormedSpace.exp ℂ (-LA) * U * NormedSpace.exp ℂ (-LB) = X := by
    rw [← inverseQuarterFamily_quarter LA LB U 1, hU,
      inverseQuarterFamily_reconstructed_quarter]
  simpa only [he] using inverseQuarterFamily_calderon_limit j LA LB U hLA hLB C hC hCpos hright

end Parcet.Analysis
