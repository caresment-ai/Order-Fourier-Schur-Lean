import Parcet.Analysis.QuarterInterpolationFamilies

/-!
# A two-factor decomposition of the right quarter-source boundary

The actual regularized source splits into a half-source and its
regularized Gram. Its row Gram is bounded by the square of the
regularized row Gram. These are algebraic exponential and order
identities; no polar decomposition is needed.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The row Gram requires no commutation between the input and its logarithm. -/
theorem sourceFamily_rowGram (F L : A) (hL : IsSelfAdjoint L) (z : ℂ) :
    sourceFamily F L z * star (sourceFamily F L z) =
      F * NormedSpace.exp ℂ ((2 * (z.re : ℂ) - 1) • L) * star F := by
  let w : ℂ := z - 1 / 2
  have hw : w + star w = 2 * (z.re : ℂ) - 1 := by
    apply Complex.ext <;> simp [w]
    ring
  change (F * NormedSpace.exp ℂ (w • L)) * star (F * NormedSpace.exp ℂ (w • L)) = _
  rw [star_mul, NormedSpace.star_exp, star_smul, hL.star_eq]
  calc
    _ = F * (NormedSpace.exp ℂ (w • L) * NormedSpace.exp ℂ (star w • L)) * star F := by
      simp only [mul_assoc]
    _ = _ := by
      rw [← NormedSpace.exp_add_of_commute (source_smul_commute L _ _), ← add_smul, hw]

/-- The factor which carries half of the source fourth power on the right boundary. -/
def quarterSourceRightHalf (F L : A) (z : ℂ) : A :=
  sourceFamily F L (2 * z - 1)

theorem quarterSourceFamily_factor (F L : A) (z : ℂ) :
    quarterSourceFamily F L z = quarterSourceRightHalf F L z * NormedSpace.exp ℂ L := by
  unfold quarterSourceFamily quarterSourceRightHalf sourceFamily
  rw [mul_assoc, ← NormedSpace.exp_add_of_commute
    (show Commute (((2 * z - 1) - (1 / 2 : ℂ)) • L) L from
      by simpa only [one_smul] using source_smul_commute L ((2 * z - 1) - (1 / 2 : ℂ)) 1)]
  congr 2
  calc
    (2 * z - (1 / 2 : ℂ)) • L =
        (((2 * z - 1) - (1 / 2 : ℂ)) + 1) • L := by congr 1; ring
    _ = _ := by rw [add_smul, one_smul]

theorem quarterSourceRightHalf_rowGram (F L : A) (hL : IsSelfAdjoint L)
    (z : ℂ) (hz : z.re = 1) :
    quarterSourceRightHalf F L z * star (quarterSourceRightHalf F L z) =
      F * NormedSpace.exp ℂ L * star F := by
  rw [quarterSourceRightHalf, sourceFamily_rowGram F L hL]
  have hre : (2 * z - 1).re = 1 := by norm_num [Complex.mul_re, hz]
  rw [hre]
  norm_num

section Ordered

variable [PartialOrder A] [StarOrderedRing A]

/-- The regularized exponential identity also includes the zero algebra. -/
theorem marginal_regularizedGram_exp_log (F : A) {δ : ℝ} (hδ : 0 < δ) :
    NormedSpace.exp ℂ (CFC.log (regularizedGram F δ)) = regularizedGram F δ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · letI := hA
    exact Subsingleton.elim _ _
  · letI := hA
    exact regularizedGram_exp_log F hδ

theorem quarterSourceFamily_regularized_factor (F : A) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    quarterSourceFamily F (CFC.log (regularizedGram F δ)) z =
      quarterSourceRightHalf F (CFC.log (regularizedGram F δ)) z * regularizedGram F δ := by
  rw [quarterSourceFamily_factor, marginal_regularizedGram_exp_log F hδ]

theorem quarterSourceRightHalf_regularized_rowGram
    (F : A) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (hz : z.re = 1) :
    quarterSourceRightHalf F (CFC.log (regularizedGram F δ)) z *
        star (quarterSourceRightHalf F (CFC.log (regularizedGram F δ)) z) =
      F * regularizedGram F δ * star F := by
  rw [quarterSourceRightHalf_rowGram F _ (regularizedGram_log_selfAdjoint F δ) z hz,
    marginal_regularizedGram_exp_log F hδ]

omit [PartialOrder A] [StarOrderedRing A] in
theorem regularizedRowGram_square_expand (F : A) (δ : ℝ) :
    (regularizedGram (star F) δ) ^ 2 =
      F * regularizedGram F δ * star F +
        δ • (F * star F) + δ ^ 2 • (1 : A) := by
  simp only [regularizedGram, star_star, Algebra.algebraMap_eq_smul_one, pow_two,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
  simp only [mul_assoc]
  abel

variable [IsOrderedAddMonoid A]

theorem regularizedGram_sandwich_le_row_square (F : A) {δ : ℝ} (hδ : 0 ≤ δ) :
    F * regularizedGram F δ * star F ≤ (regularizedGram (star F) δ) ^ 2 := by
  rw [regularizedRowGram_square_expand]
  exact (le_add_of_nonneg_right (smul_nonneg hδ (mul_star_self_nonneg F))).trans
    (le_add_of_nonneg_right (smul_nonneg (sq_nonneg δ) (zero_le_one : (0 : A) ≤ 1)))

/-- The left half of the actual source is controlled by the regularized row fourth moment. -/
theorem quarterSourceRightHalf_rowGram_le
    (F : A) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (hz : z.re = 1) :
    quarterSourceRightHalf F (CFC.log (regularizedGram F δ)) z *
        star (quarterSourceRightHalf F (CFC.log (regularizedGram F δ)) z) ≤
      (regularizedGram (star F) δ) ^ 2 := by
  rw [quarterSourceRightHalf_regularized_rowGram F hδ z hz]
  exact regularizedGram_sandwich_le_row_square F hδ.le

end Ordered
end Parcet.Analysis
