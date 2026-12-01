import Parcet.Recovery.PartialTraceSandwichContraction

/-!
# Exact finite S4 factorization through the sandwich unit ball

Regularized scalar fourth-moment marginals give an explicit
factorization of every matrix. Its middle factor has sandwich norm at
most one, and the product of the scalar S8 norms tends to the actual S4
norm. No inverse of a singular limiting marginal is taken.
-/

noncomputable section

namespace Parcet.Recovery

open Filter Topology
open scoped ComplexOrder

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι]

/-- The actual matrix normalized by the two regularized scalar marginals. -/
def partialTraceNormalizedFourth (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) :
    Matrix (A × ι) (A × ι) ℂ :=
  scalarBlockSandwich (partialTraceLeftEighthWeight X δ)⁻¹
    (partialTraceRightEighthWeight X δ)⁻¹ X

theorem partialTraceNormalizedFourth_sandwichNorm_le
    (X : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    schattenFourSandwichNorm (partialTraceNormalizedFourth X δ) ≤ 1 := by
  rcases isEmpty_or_nonempty A with hA | hA
  · letI := hA
    have hz : partialTraceNormalizedFourth X δ = 0 := Subsingleton.elim _ _
    rw [hz, schattenFourSandwichNorm_zero]
    exact zero_le_one
  · letI := hA
    exact schattenFourSandwichNorm_normalized_marginals_le X hδ
      (partialTraceLeftEighthWeight_posDef X δ hδ)
      (partialTraceRightEighthWeight_posDef X δ hδ)
      (partialTraceLeftEighthWeight_pow_eight X δ)
      (partialTraceRightEighthWeight_pow_eight X δ)

theorem partialTraceNormalizedFourth_reconstruction
    (X : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    scalarBlockSandwich (partialTraceLeftEighthWeight X δ) (partialTraceRightEighthWeight X δ)
      (partialTraceNormalizedFourth X δ) = X := by
  rcases isEmpty_or_nonempty A with hA | hA
  · letI := hA
    exact Subsingleton.elim _ _
  · letI := hA
    unfold partialTraceNormalizedFourth
    rw [scalarBlockSandwich_comp,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (partialTraceLeftEighthWeight_posDef X δ hδ).isUnit),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (partialTraceRightEighthWeight_posDef X δ hδ).isUnit), scalarBlockSandwich_one]

/-- Every finite S4 matrix factors through the genuine sandwich unit ball
with scalar S8 cost arbitrarily close to its S4 norm. Empty indices are included. -/
theorem exists_schattenFour_sandwich_factorization
    (X : Matrix (A × ι) (A × ι) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Matrix ι ι ℂ, ∃ U : Matrix (A × ι) (A × ι) ℂ,
      a.PosSemidef ∧ b.PosSemidef ∧ X = scalarBlockSandwich a b U ∧
        schattenFourSandwichNorm U ≤ 1 ∧
        schattenEight a * schattenEight b < schattenFour X + ε := by
  have ht := (partialTraceEighthWeight_normProduct_tendsto X).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hs : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      schattenEight (partialTraceLeftEighthWeight X δ) *
        schattenEight (partialTraceRightEighthWeight X δ) < schattenFour X + ε :=
    (tendsto_order.mp ht).2 _ (lt_add_of_pos_right _ hε)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsmall⟩ := (hpos.and hs).exists
  exact ⟨partialTraceLeftEighthWeight X δ, partialTraceRightEighthWeight X δ,
    partialTraceNormalizedFourth X δ,
    partialTraceLeftEighthWeight_posSemidef X δ, partialTraceRightEighthWeight_posSemidef X δ,
    (partialTraceNormalizedFourth_reconstruction X hδ).symm,
    partialTraceNormalizedFourth_sandwichNorm_le X hδ, hsmall⟩

end Parcet.Recovery
