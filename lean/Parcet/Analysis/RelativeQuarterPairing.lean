import Parcet.Analysis.RelativeWeightFamily
import Parcet.Analysis.QuarterSourceTrace
import Parcet.Analysis.AbsolutePairingClosure

/-!
# Actual scalar pairing for relative-weight interpolation at one quarter

The holomorphy and strip bound are proved for the explicit source,
relative-weight and dual families. The left endpoint follows from the
actual unitary factors and the proved absolute-trace bound. The right
trace estimate is stated explicitly as the remaining endpoint to be
instantiated by the concrete block-isometry construction.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

def relativeQuarterPairing (τ : A →L[ℂ] ℂ)
    (La LA LB Lb F L G K : A) (z : ℂ) : ℂ :=
  τ (relativeWeightFamily La LA LB Lb z (quarterSourceFamily F L z) *
    quarterDualFamily G K z)

theorem relativeQuarterPairing_differentiable (τ : A →L[ℂ] ℂ)
    (La LA LB Lb F L G K : A) :
    Differentiable ℂ (relativeQuarterPairing τ La LA LB Lb F L G K) :=
  holomorphic_product_pairing τ _ _
    (relativeWeightFamily_differentiable La LA LB Lb _
      (quarterSourceFamily_differentiable F L))
    (quarterDualFamily_differentiable G K)

@[simp] theorem relativeQuarterPairing_quarter (τ : A →L[ℂ] ℂ)
    (La LA LB Lb F L G K : A) :
    relativeQuarterPairing τ La LA LB Lb F L G K (1 / 4 : ℂ) =
      τ (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F * G) := by
  simp only [relativeQuarterPairing, quarterSourceFamily_quarter, quarterDualFamily_quarter]

theorem relativeQuarterPairing_uniform_bound (τ : A →L[ℂ] ℂ)
    (La LA LB Lb F L G K : A)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖relativeQuarterPairing τ La LA LB Lb F L G K z‖ ≤ M := by
  obtain ⟨m, hm0, hm⟩ := relativeWeightFamily_uniform_bound La LA LB Lb ha hA hB hb
  obtain ⟨f, hf⟩ := quarterSourceFamily_uniform_bound F L hL
  obtain ⟨g, hg⟩ := quarterDualFamily_uniform_bound G K hK
  have hf0 : 0 ≤ f := (norm_nonneg _).trans (hf 0 (by simp) (by simp))
  have hmf : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖relativeWeightFamily La LA LB Lb z (quarterSourceFamily F L z)‖ ≤ m * f := by
    intro z hz0 hz1
    exact (hm z hz0 hz1 _).trans (mul_le_mul_of_nonneg_left (hf z hz0 hz1) hm0)
  exact ⟨‖τ‖ * ((m * f) * g),
    product_pairing_strip_bound τ _ _ (m * f) g (mul_nonneg hm0 hf0) hmf hg⟩

/-- Three lines applied to the actual relative-weight scalar pairing. -/
theorem relativeWeight_pairing_quarter_bound (τ : A →L[ℂ] ℂ)
    (La LA LB Lb F L G K : A)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K)
    (a b : ℝ)
    (hleft : ∀ z : ℂ, z.re = 0 →
      ‖relativeQuarterPairing τ La LA LB Lb F L G K z‖ ≤ a)
    (hright : ∀ z : ℂ, z.re = 1 →
      ‖relativeQuarterPairing τ La LA LB Lb F L G K z‖ ≤ b) :
    ‖τ (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F * G)‖ ≤
      a ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
  obtain ⟨M, hM⟩ := relativeQuarterPairing_uniform_bound τ La LA LB Lb F L G K
    ha hA hB hb hL hK
  have hi := hadamard_quarter_rpow
    (relativeQuarterPairing τ La LA LB Lb F L G K) a b M
    (relativeQuarterPairing_differentiable τ La LA LB Lb F L G K).diffContOnCl
    hM hleft hright
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    relativeQuarterPairing_quarter] using hi

section RegularizedEndpoints

variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

/-- The actual left endpoint incurs no constant: all four weight factors are unitary. -/
theorem relativeQuarterPairing_left_bound (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (La LA LB Lb F G : A)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    ‖relativeQuarterPairing τ La LA LB Lb
      F (CFC.log (regularizedGram F ε)) G (CFC.log (regularizedGram G ε)) z‖ ≤
      dualTraceMoment τ.toLinearMap G ε := by
  let X := relativeWeightFamily La LA LB Lb z
    (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z)
  let Y := quarterDualFamily G (CFC.log (regularizedGram G ε)) z
  have hX : ‖X‖ ≤ 1 := by
    dsimp only [X]
    rw [relativeWeightFamily_left_norm La LA LB Lb ha hA hB hb z hz]
    exact quarterSourceFamily_left_norm F hε z hz
  calc
    ‖relativeQuarterPairing τ La LA LB Lb
        F (CFC.log (regularizedGram F ε)) G (CFC.log (regularizedGram G ε)) z‖ =
        ‖τ (X * Y)‖ := rfl
    _ ≤ ‖X‖ * (τ (CFC.sqrt (star Y * Y))).re :=
      absolute_trace_pairing τ.toLinearMap hpos hcs X Y
    _ ≤ 1 * (τ (CFC.sqrt (star Y * Y))).re :=
      mul_le_mul_of_nonneg_right hX (absolute_trace_nonneg τ.toLinearMap hpos Y)
    _ ≤ dualTraceMoment τ.toLinearMap G ε := by
      rw [one_mul]
      exact quarterDualFamily_left_absolute_trace_bound τ.toLinearMap hpos G hε z hz

/-- An explicit absolute-trace contraction of the right weight family supplies its endpoint. -/
theorem relativeQuarterPairing_right_bound (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (La LA LB Lb F G : A) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hz : z.re = 1)
    (htrace : ∀ Y : A,
      ‖τ (relativeWeightFamily La LA LB Lb z
          (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) * Y)‖ ≤
        ‖Y‖ * (τ (CFC.sqrt
          (star (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) *
            quarterSourceFamily F (CFC.log (regularizedGram F ε)) z))).re) :
    ‖relativeQuarterPairing τ La LA LB Lb
      F (CFC.log (regularizedGram F ε)) G (CFC.log (regularizedGram G ε)) z‖ ≤
      quarterSourceTraceMoment τ.toLinearMap F ε := by
  let Y := quarterDualFamily G (CFC.log (regularizedGram G ε)) z
  let X := quarterSourceFamily F (CFC.log (regularizedGram F ε)) z
  have hY : ‖Y‖ ≤ 1 := quarterDualFamily_right_norm G hε z hz
  calc
    ‖relativeQuarterPairing τ La LA LB Lb
        F (CFC.log (regularizedGram F ε)) G (CFC.log (regularizedGram G ε)) z‖ ≤
        ‖Y‖ * (τ (CFC.sqrt (star X * X))).re := htrace Y
    _ ≤ 1 * (τ (CFC.sqrt (star X * X))).re :=
      mul_le_mul_of_nonneg_right hY (absolute_trace_nonneg τ.toLinearMap hpos X)
    _ ≤ quarterSourceTraceMoment τ.toLinearMap F ε := by
      rw [one_mul]
      exact quarterSourceFamily_right_absolute_trace_bound τ.toLinearMap hpos F hε z hz

end RegularizedEndpoints
end Parcet.Analysis
