import Parcet.GroupTrace.CompletedTraceDualMatrixNorm

/-!
# The actual trace cb supremum is attained at the matrix size

The supremum runs over the operator norms of the actual completed finite
trace amplifications. The proved all-level inequality and same-level
identity determine it exactly, including the zero matrix size.
-/

noncomputable section
namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}

/-- Literal supremum over all finite completed trace amplifications. -/
def representedTraceDualCbNorm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    ‖representedCompletedTraceDualAmplification (G := G) (κ := Fin k) y‖))

theorem representedTraceDualCbValues_bddAbove
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    BddAbove (Set.range (fun k : ℕ =>
      ‖representedCompletedTraceDualAmplification (G := G) (κ := Fin k) y‖)) := by
  refine ⟨representedCompletedTraceDualMatrixNorm y, ?_⟩
  rintro t ⟨k, rfl⟩
  exact representedCompletedTraceDualAmplification_norm_le_matrixNorm y

/-- The actual cb supremum is attained at the same-size amplification. -/
theorem representedTraceDualCbNorm_eq_matrixNorm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedTraceDualCbNorm y = representedCompletedTraceDualMatrixNorm y := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro t ⟨k, rfl⟩
    exact representedCompletedTraceDualAmplification_norm_le_matrixNorm y
  · exact le_csSup (representedTraceDualCbValues_bddAbove y) ⟨n, rfl⟩

/-- Exact q sandwich identification with the literal opposite/transpose convention. -/
theorem representedTraceDualCbNorm_eq_fourThirdsSandwichTranspose
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedTraceDualCbNorm y = representedTracialFourThirdsSandwichNorm
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := Fin n) y) := by
  rw [representedTraceDualCbNorm_eq_matrixNorm,
    representedCompletedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose]

end Parcet.GroupTrace
