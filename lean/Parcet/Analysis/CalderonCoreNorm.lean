import Parcet.Analysis.InverseQuarterLimit

/-!
# A scalar interface to the independent core interpolation norm

This function is literally the already constructed quotient norm. The
interface lets concrete C-star algebras use it without unfolding the
quotient's normed structures in every analytic application.
-/

noncomputable section
namespace Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

section Normed
variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- The scalar value of the independent quotient norm on the bounded core. -/
def calderonCoreNorm (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) : ℝ :=
  ‖calderonCore j z x‖

@[simp] theorem calderonCoreNorm_eq (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) :
    calderonCoreNorm j z x = ‖calderonCore j z x‖ := rfl

theorem calderonCoreNorm_nonneg (j : E₀ →L[ℂ] E₁) (z : ℂ) (x : E₀) :
    0 ≤ calderonCoreNorm j z x := norm_nonneg _

theorem calderonCoreNorm_zero (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    calderonCoreNorm j z 0 = 0 := by
  change ‖calderonCoreLinear j z 0‖ = 0
  rw [map_zero, norm_zero]

end Normed

section CStar
variable {A E₁ : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- The proved source-regularization limit, expressed through the literal
scalar quotient-norm interface. -/
theorem inverseQuarterFamily_reconstructed_coreNorm_limit (j : A →L[ℂ] E₁)
    (LA LB X U : A) (hU : U = NormedSpace.exp ℂ LA * X * NormedSpace.exp ℂ LB)
    (hLA : IsSelfAdjoint LA) (hLB : IsSelfAdjoint LB)
    (C : ℝ → ℝ) (hC : ContinuousAt C 0)
    (hCpos : ∀ δ : ℝ, 0 < δ → 0 < C δ)
    (hright : ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, z.re = 1 →
      ‖j (inverseQuarterFamily LA LB U δ z)‖ ≤ C δ) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤ C 0 ^ (1 / 4 : ℝ) :=
  inverseQuarterFamily_reconstructed_calderon_limit j LA LB X U hU hLA hLB C hC hCpos hright

end CStar
end Parcet.Analysis
