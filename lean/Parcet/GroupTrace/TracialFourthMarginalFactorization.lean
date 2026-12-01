import Parcet.GroupTrace.TracialMarginalSandwichContraction
import Parcet.GroupTrace.TracialPartialTraceWeights

/-!
# Exact marginal factorization of the represented bounded core

Each bounded core element factors through the actual completed
sandwich unit ball. The scalar S8 cost can be made arbitrarily close to
its represented L4 norm. The matrices inverted below are strictly
positive regularized margins, including at the empty matrix level.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery Filter Topology
open scoped ComplexOrder

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

def representedPartialTraceNormalizedFourth
    (X : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    matrixActionRange (G := G) (ι := ι) :=
  representedScalarSandwich (representedPartialTraceLeftEighthWeight X δ)⁻¹
    (representedPartialTraceRightEighthWeight X δ)⁻¹ X

theorem representedPartialTraceNormalizedFourth_reconstruction
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ) :
    representedScalarSandwich (representedPartialTraceLeftEighthWeight X δ)
      (representedPartialTraceRightEighthWeight X δ)
      (representedPartialTraceNormalizedFourth X δ) = X := by
  unfold representedPartialTraceNormalizedFourth
  rw [representedScalarSandwich_comp,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (representedPartialTraceLeftEighthWeight_posDef X δ hδ).isUnit),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (representedPartialTraceRightEighthWeight_posDef X δ hδ).isUnit), representedScalarSandwich_one]

variable [DecidableEq G]

theorem representedPartialTraceNormalizedFourth_sandwichNorm_le
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ) :
    representedTracialL4SandwichNorm
      (representedTracialL4Inclusion (representedPartialTraceNormalizedFourth X δ)) ≤ 1 :=
  representedTracialL4SandwichNorm_normalized_marginals_le X hδ
    (representedPartialTraceLeftEighthWeight_posDef X δ hδ)
    (representedPartialTraceRightEighthWeight_posDef X δ hδ)
    (representedPartialTraceLeftEighthWeight_pow_eight X δ)
    (representedPartialTraceRightEighthWeight_pow_eight X δ)

theorem representedPartialTraceNormalizedFourth_completed_reconstruction
    (X : matrixActionRange (G := G) (ι := ι)) {δ : ℝ} (hδ : 0 < δ) :
    representedTracialL4ScalarSandwich (representedPartialTraceLeftEighthWeight X δ)
      (representedPartialTraceRightEighthWeight X δ)
      (representedTracialL4Inclusion (representedPartialTraceNormalizedFourth X δ)) =
        representedTracialL4Inclusion X := by
  rw [representedTracialL4ScalarSandwich_inclusion,
    representedPartialTraceNormalizedFourth_reconstruction X hδ]

/-- Approximate optimal factorization of the bounded core with constant one. -/
theorem exists_representedTracialFourth_sandwich_factorization
    (X : matrixActionRange (G := G) (ι := ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Matrix ι ι ℂ, ∃ U : matrixActionRange (G := G) (ι := ι),
      a.PosSemidef ∧ b.PosSemidef ∧ X = representedScalarSandwich a b U ∧
        representedTracialL4SandwichNorm (representedTracialL4Inclusion U) ≤ 1 ∧
        schattenEight a * schattenEight b < representedTracialFourthRoot X + ε := by
  have ht := (representedPartialTraceEighthWeight_normProduct_tendsto X).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hs : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      schattenEight (representedPartialTraceLeftEighthWeight X δ) *
        schattenEight (representedPartialTraceRightEighthWeight X δ) < representedTracialFourthRoot X + ε :=
    (tendsto_order.mp ht).2 _ (lt_add_of_pos_right _ hε)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsmall⟩ := (hpos.and hs).exists
  exact ⟨representedPartialTraceLeftEighthWeight X δ, representedPartialTraceRightEighthWeight X δ,
    representedPartialTraceNormalizedFourth X δ,
    representedPartialTraceLeftEighthWeight_posSemidef X δ,
    representedPartialTraceRightEighthWeight_posSemidef X δ,
    (representedPartialTraceNormalizedFourth_reconstruction X hδ).symm,
    representedPartialTraceNormalizedFourth_sandwichNorm_le X hδ, hsmall⟩

end Parcet.GroupTrace
