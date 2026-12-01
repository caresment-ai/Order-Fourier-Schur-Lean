import Parcet.Analysis.LeftEndpointPairing

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

/-- Both endpoint estimates imply the unregularized midpoint estimate.
Only the two generic tracial pairing inequalities are hypotheses. -/
theorem actual_pairing_unregularized (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (hpair : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      ‖X‖ * (τ (CFC.sqrt (star Y * Y))).re)
    (F G : A) :
    ‖τ (F * G)‖ ≤ Real.sqrt (dualTraceMoment τ.toLinearMap G 0) *
      Real.sqrt (Real.sqrt (dualTraceMoment τ.toLinearMap G 0)) *
      Real.sqrt (Real.sqrt (τ ((star F * F) * (star F * F))).re) := by
  apply source_dual_moment_remove_regularization τ.toLinearMap hpos G
    (τ ((star F * F) * (star F * F))).re (τ (star F * F)).re
  intro ε hε
  let L := CFC.log (regularizedGram F ε)
  let K := CFC.log (regularizedGram G ε)
  have hl := actual_left_endpoint_pairing τ.toLinearMap hpos hpair F G ε hε
  have hr := actual_right_endpoint_pairing τ.toLinearMap hpos hcs F G ε hε
  have hi := actual_pairing_midpoint_bound τ F G L K
    (regularizedGram_log_selfAdjoint F ε) (regularizedGram_log_selfAdjoint G ε)
    (dualTraceMoment τ.toLinearMap G ε)
    (Real.sqrt ((τ ((star F * F) * (star F * F))).re +
      ε * (τ (star F * F)).re) * Real.sqrt (dualTraceMoment τ.toLinearMap G 0))
    hl hr
  rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at hi
  calc
    _ ≤ _ := hi
    _ = _ := by ring

end Parcet.Analysis
