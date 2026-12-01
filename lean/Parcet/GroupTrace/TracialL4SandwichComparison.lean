import Parcet.GroupTrace.TracialL4SandwichCut
import Parcet.GroupTrace.TracialL4SandwichTopology
import Parcet.Recovery.LocalSchurSandwichNorm

/-!
# Direct local Fourier--Schur comparison in the actual sandwich norms

Extraction and recovery commute with the scalar S8 tests. Apply their
separate sandwich estimates around the actual finite Schur action. This
gives the same factor `sqrt (2 * (N + 1))` with the Schur sandwich operator
norm on the right, first at each matrix level and then at the supremum
of all finite levels. Continuity of the sandwich norm extends the bound
from the represented bounded core to the actual L4 completion.

Both sides are norms of explicitly constructed maps on the stated normed
carriers. The remaining Ruan direct-sum equality and canonical
operator-space identification are not hypotheses of these theorems.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α]
variable [Fintype ι] [DecidableEq ι]

/-- The two literal sandwich estimates retain the original D025 constant. -/
theorem representedFreeSymbolOutput_sandwichNorm_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur : ∀ X : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
      schattenFourSandwichNorm (freeWordBallSchur N a X) ≤
        D * schattenFourSandwichNorm X)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialL4SandwichNorm
        (representedTracialL4Inclusion (representedFreeSymbolOutput N a T)) ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D *
        representedTracialL4SandwichNorm (representedTracialL4Inclusion T) := by
  calc
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFourSandwichNorm
          (freeWordBallSchur N a (freeRegularCut N (representedMatrix T))) :=
      representedFreeSymbolOutput_sandwichRecovery_bound N a ha T
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        (D * schattenFourSandwichNorm (freeRegularCut N (representedMatrix T))) :=
      mul_le_mul_of_nonneg_left (hSchur _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        (D * (representedFreeCutL4Constant N *
          representedTracialL4SandwichNorm (representedTracialL4Inclusion T))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (representedFreeCut_sandwichNorm_bound N T) hD)
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 * Real.sqrt 2 * D *
        representedTracialL4SandwichNorm (representedTracialL4Inclusion T) := by
      unfold representedFreeCutL4Constant
      ring
    _ = Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt 2 * D *
        representedTracialL4SandwichNorm (representedTracialL4Inclusion T) := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- The exact Schur sandwich operator norm at the same finite matrix level. -/
theorem representedTracialL4SymbolLocal_sandwichLocal_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ∀ x : representedTracialL4Completion (G := FreeGroup α) (ι := ι),
      representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι)
          (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x) ≤
        Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) *
          ‖localSchurSandwichAmplification (fun g : FreeWordBall α N => g.val) a ι‖ *
            representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι) x := by
  apply isClosed_property
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (isClosed_le
      ((representedTracialL4SandwichNorm_continuous (G := FreeGroup α) (ι := ι)).comp
        (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha).continuous)
      (continuous_const.mul (representedTracialL4SandwichNorm_continuous (G := FreeGroup α) (ι := ι))))
  intro X
  change representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι)
      (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha
        (representedTracialL4Inclusion
          ((WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) X))) ≤ _
  rw [representedTracialL4SymbolLocal_inclusion]
  apply representedFreeSymbolOutput_sandwichNorm_bound N a ha _ (norm_nonneg _)
  exact (finiteSectionSchurSandwichContinuous_opNorm_le_iff
    (fun g : FreeWordBall α N => g.val) a ι (norm_nonneg _)).mp le_rfl

/-- The actual Fourier map is bounded by the actual Schur map at every matrix level. -/
theorem representedTracialL4SandwichSymbol_opNorm_le_localSandwich
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SandwichSymbol (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) *
        ‖localSchurSandwichAmplification (fun g : FreeWordBall α N => g.val) a ι‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  intro x
  exact representedTracialL4SymbolLocal_sandwichLocal_bound N a ha
    (representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι) x)

/-- D025 with the local sandwich Schur supremum and the unchanged radius constant. -/
theorem representedTracialL4SandwichAmplifiedNorm_le_localSandwich
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichAmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) *
        freeBallSchurSandwichAmplifiedNorm N a := by
  apply csSup_le (show (Set.range (fun k : ℕ =>
    ‖representedTracialL4SandwichSymbol (ι := Fin k) N a ha‖)).Nonempty from
      ⟨_, ⟨0, rfl⟩⟩)
  rintro _ ⟨k, rfl⟩
  exact (representedTracialL4SandwichSymbol_opNorm_le_localSandwich N a ha).trans
    (mul_le_mul_of_nonneg_left
      (localSchurSandwichAmplification_opNorm_le
        (fun g : FreeWordBall α N => g.val) a k) (Real.sqrt_nonneg _))

/-- The strengthened local comparison and its relation to the earlier finite S4 norm. -/
theorem d025_sandwich_local_comparison
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichAmplifiedNorm N a ha ≤
        Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurSandwichAmplifiedNorm N a ∧
      freeBallSchurSandwichAmplifiedNorm N a ≤ freeBallSchurAmplifiedNorm N a ∧
      freeBallSchurAmplifiedNorm N a ≤ finiteSchurTestNorm a :=
  ⟨representedTracialL4SandwichAmplifiedNorm_le_localSandwich N a ha,
    freeBallSchurSandwichAmplifiedNorm_le_schattenFour N a,
    freeBallSchurAmplifiedNorm_le_global N a ha⟩

end Parcet.GroupTrace
