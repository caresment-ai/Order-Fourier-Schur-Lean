import Parcet.Analysis.QuarterSourceFactorization
import Parcet.Analysis.RelativeWeightFamily
import Parcet.Analysis.CalderonBalance

/-!
# A regularized inverse interpolation family with fixed scalar weights

The family has the exact prescribed value at one quarter even when its
source is singular. Its right boundary splits into two quadratic factors,
whose Grams are explicit polynomial regularizations. The positive scalar
marginal bounds used at the L1 endpoint are proved separately.
-/

noncomputable section

namespace Parcet.Analysis

open Complex.HadamardThreeLines

variable {A : Type*} [CStarAlgebra A]

/-- The relative regularized source with inverse outside weights. -/
def inverseQuarterFamily (LA LB U : A) (δ : ℝ) (z : ℂ) : A :=
  scaledExpFamily LA (-4) z *
    quarterSourceFamily U (CFC.log (regularizedGram U δ)) z *
      scaledExpFamily LB (-4) z

theorem inverseQuarterFamily_differentiable (LA LB U : A) (δ : ℝ) :
    Differentiable ℂ (inverseQuarterFamily LA LB U δ) :=
  ((scaledExpFamily_differentiable LA (-4)).mul
    (quarterSourceFamily_differentiable U (CFC.log (regularizedGram U δ)))).mul
      (scaledExpFamily_differentiable LB (-4))

theorem inverseQuarterFamily_quarter (LA LB U : A) (δ : ℝ) :
    inverseQuarterFamily LA LB U δ ((1 / 4 : ℝ) : ℂ) =
      NormedSpace.exp ℂ (-LA) * U * NormedSpace.exp ℂ (-LB) := by
  rw [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num]
  simp only [inverseQuarterFamily, quarterSourceFamily_quarter]
  norm_num [scaledExpFamily]

theorem inverseQuarterFamily_uniform_bound (LA LB U : A) (δ : ℝ)
    (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB) :
    ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖inverseQuarterFamily LA LB U δ z‖ ≤ M := by
  obtain ⟨l, hl0, hl⟩ := scaledExpFamily_uniform_bound LA hLA (-4)
  obtain ⟨r, hr0, hr⟩ := scaledExpFamily_uniform_bound LB hLB (-4)
  obtain ⟨s, hs⟩ := quarterSourceFamily_uniform_bound U
    (CFC.log (regularizedGram U δ)) (regularizedGram_log_selfAdjoint U δ)
  refine ⟨l * s * r, fun z hz => ?_⟩
  exact norm_mul_le_of_le (norm_mul_le_of_le (hl z hz.1 hz.2) (hs z hz.1 hz.2))
    (hr z hz.1 hz.2)

theorem inverseQuarterFamily_left_norm (LA LB U : A) (δ : ℝ)
    (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB) (z : ℂ) (hz : z.re = 0) :
    ‖inverseQuarterFamily LA LB U δ z‖ =
      ‖quarterSourceFamily U (CFC.log (regularizedGram U δ)) z‖ := by
  unfold inverseQuarterFamily
  rw [CStarRing.norm_mul_mem_unitary _ (scaledExpFamily_left_unitary LB hLB (-4) z hz),
    CStarRing.norm_mem_unitary_mul _ (scaledExpFamily_left_unitary LA hLA (-4) z hz)]

/-- First quadratic factor of the right boundary. -/
def inverseQuarterLeftFactor (LA U : A) (δ : ℝ) (z : ℂ) : A :=
  scaledExpFamily LA (-4) z * quarterSourceRightHalf U (CFC.log (regularizedGram U δ)) z

/-- Second quadratic factor of the right boundary. -/
def inverseQuarterRightFactor (LB U : A) (δ : ℝ) (z : ℂ) : A :=
  regularizedGram U δ * scaledExpFamily LB (-4) z

section Ordered

variable [PartialOrder A] [StarOrderedRing A]

theorem inverseQuarterFamily_factor (LA LB U : A) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    inverseQuarterFamily LA LB U δ z =
      inverseQuarterLeftFactor LA U δ z * inverseQuarterRightFactor LB U δ z := by
  unfold inverseQuarterFamily inverseQuarterLeftFactor inverseQuarterRightFactor
  rw [quarterSourceFamily_regularized_factor U hδ]
  simp only [mul_assoc]

/-- The first row Gram is independent of the source imaginary phase. -/
theorem inverseQuarterLeftFactor_rowGram (LA U : A) {δ : ℝ} (hδ : 0 < δ)
    (z : ℂ) (hz : z.re = 1) :
    inverseQuarterLeftFactor LA U δ z * star (inverseQuarterLeftFactor LA U δ z) =
      scaledExpFamily LA (-4) z * (U * regularizedGram U δ * star U) *
        star (scaledExpFamily LA (-4) z) := by
  unfold inverseQuarterLeftFactor
  rw [star_mul]
  calc
    _ = scaledExpFamily LA (-4) z *
        (quarterSourceRightHalf U (CFC.log (regularizedGram U δ)) z *
          star (quarterSourceRightHalf U (CFC.log (regularizedGram U δ)) z)) *
            star (scaledExpFamily LA (-4) z) := by simp only [mul_assoc]
    _ = _ := by rw [quarterSourceRightHalf_regularized_rowGram U hδ z hz]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The second column Gram is the square of the regularized source Gram. -/
theorem inverseQuarterRightFactor_colGram (LB U : A) (δ : ℝ) (z : ℂ) :
    star (inverseQuarterRightFactor LB U δ z) * inverseQuarterRightFactor LB U δ z =
      star (scaledExpFamily LB (-4) z) * (regularizedGram U δ) ^ 2 *
        scaledExpFamily LB (-4) z := by
  unfold inverseQuarterRightFactor
  rw [star_mul, (regularizedGram_selfAdjoint U δ).star_eq, pow_two]
  simp only [mul_assoc]

variable [IsOrderedAddMonoid A]

theorem inverseQuarterFamily_left_contraction (LA LB U : A) {δ : ℝ} (hδ : 0 < δ)
    (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB) (z : ℂ) (hz : z.re = 0) :
    ‖inverseQuarterFamily LA LB U δ z‖ ≤ 1 := by
  rw [inverseQuarterFamily_left_norm LA LB U δ hLA hLB z hz]
  exact quarterSourceFamily_left_norm U hδ z hz

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- An actual right endpoint estimate for this family gives the genuine
independent core interpolation bound. No Schatten norm is defined here. -/
theorem inverseQuarterFamily_calderon_bound (j : A →L[ℂ] E₁)
    (LA LB U : A) {δ : ℝ} (hδ : 0 < δ)
    (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB) {C : ℝ} (hC : 0 < C)
    (hright : ∀ z : ℂ, z.re = 1 → ‖j (inverseQuarterFamily LA LB U δ z)‖ ≤ C) :
    ‖calderonCore j ((1 / 4 : ℝ) : ℂ)
      (NormedSpace.exp ℂ (-LA) * U * NormedSpace.exp ℂ (-LB))‖ ≤ C ^ (1 / 4 : ℝ) := by
  obtain ⟨M, hM⟩ := inverseQuarterFamily_uniform_bound LA LB U δ hLA hLB
  have h := calderonCore_quarter_bound j (inverseQuarterFamily LA LB U δ)
    (inverseQuarterFamily_differentiable LA LB U δ) M hM hC
      (inverseQuarterFamily_left_contraction LA LB U hδ hLA hLB) hright
  simpa only [inverseQuarterFamily_quarter] using h

end Ordered
end Parcet.Analysis
