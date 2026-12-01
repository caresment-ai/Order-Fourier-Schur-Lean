import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- Factor the exponential of a self-adjoint element as a star square. -/
theorem exp_selfAdjoint_star_square (L : A) (hL : IsSelfAdjoint L) :
    NormedSpace.exp ℂ L =
      star (NormedSpace.exp ℂ ((1 / 2 : ℂ) • L)) *
        NormedSpace.exp ℂ ((1 / 2 : ℂ) • L) := by
  let X : A := (1 / 2 : ℂ) • L
  have hx : star X = X := by
    dsimp [X]
    rw [star_smul, hL.star_eq]
    norm_num
  have hsum : X + X = L := by
    dsimp [X]
    rw [← add_smul]
    norm_num
  change NormedSpace.exp ℂ L =
    star (NormedSpace.exp ℂ X) * NormedSpace.exp ℂ X
  rw [NormedSpace.star_exp, hx,
    ← NormedSpace.exp_add_of_commute (Commute.refl X), hsum]

variable [PartialOrder A] [StarOrderedRing A]

/-- The negative exponential of the actual regularized logarithm is positive. -/
theorem regularizedGram_exp_neg_nonneg (F : A) (ε : ℝ) :
    0 ≤ NormedSpace.exp ℂ (-CFC.log (regularizedGram F ε)) := by
  have hL : IsSelfAdjoint (-CFC.log (regularizedGram F ε)) := by
    exact (regularizedGram_log_selfAdjoint F ε).neg
  rw [exp_selfAdjoint_star_square _ hL]
  exact star_mul_self_nonneg _

end Parcet.Analysis
