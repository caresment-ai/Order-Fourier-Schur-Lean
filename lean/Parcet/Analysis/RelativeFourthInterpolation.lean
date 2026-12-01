import Parcet.Analysis.RelativeQuarterPairing
import Parcet.Analysis.QuarterMomentClosure

/-!
# Fourth-root control for an actual relative-weight family

All analytic-family, left-endpoint, strip and regularization obligations
are discharged by the explicit constructions. The one remaining input
is the stated absolute-trace bound on the right boundary for the source
family. The concrete block-isometry theorem supplies that input after
the block and logarithm identities have been established.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

/-- Relative-weight interpolation from the explicit right absolute-trace endpoint.
No fourth-norm estimate, duality representation, or Ruan axiom is assumed. -/
theorem relativeWeight_fourth_root_bound (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (La LA LB Lb F : A)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (htrace : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, z.re = 1 → ∀ Y : A,
      ‖τ (relativeWeightFamily La LA LB Lb z
          (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) * Y)‖ ≤
        ‖Y‖ * (τ (CFC.sqrt
          (star (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) *
            quarterSourceFamily F (CFC.log (regularizedGram F ε)) z))).re) :
    Real.sqrt (Real.sqrt (τ
      ((relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F *
        star (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F)) ^ 2)).re) ≤
      Real.sqrt (Real.sqrt (τ ((star F * F) ^ 2)).re) := by
  apply fourth_root_bound_of_quarter_regularized_pairings τ.toLinearMap hpos F
    (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F)
  intro G ε hε
  apply relativeWeight_pairing_quarter_bound τ La LA LB Lb
    F (CFC.log (regularizedGram F ε)) G (CFC.log (regularizedGram G ε))
    ha hA hB hb (regularizedGram_log_selfAdjoint F ε)
      (regularizedGram_log_selfAdjoint G ε)
  · intro z hz
    exact relativeQuarterPairing_left_bound τ hpos hcs La LA LB Lb F G
      ha hA hB hb hε z hz
  · intro z hz
    exact relativeQuarterPairing_right_bound τ hpos La LA LB Lb F G hε z hz
      (htrace ε hε z hz)

end Parcet.Analysis
