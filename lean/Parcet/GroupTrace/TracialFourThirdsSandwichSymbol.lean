import Parcet.GroupTrace.TracialFourThirdsMatrixCoordinates
import Parcet.GroupTrace.TracialFourThirdsSandwichSpace
import Parcet.GroupTrace.TracialFourThirdsComparison

/-!
# Entrywise Fourier action and its actual completed S8/3 norm

The bounded represented action commutes with every scalar rectangular
sandwich. Density extends this identity to q completions and shows that
the Fourier map acts entrywise under the proved coordinate equivalence.
Its norm for the literal S8/3 sandwich supremum satisfies D025.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α : Type*} [Fintype α] [DecidableEq α]

local instance qSandwichSymbolCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore (FreeGroup α) ι)).toModule

/-- Naturality of the Fourier action on every completed matrix level, derived
from the actual bounded scalar block products and density. -/
theorem representedTracialFourThirdsSymbol_scalarSandwich
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :
    representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha
        (representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B x) =
      representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B
        (representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha x) := by
  have h :
      (representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha).comp
          (representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B) =
        (representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B).comp
          (representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha) := by
    apply representedTracialFourThirds_continuousLinearMap_ext
    intro T
    simp only [ContinuousLinearMap.comp_apply]
    calc
      representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha
          (representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B
            (representedTracialFourThirdsInclusion T)) =
          representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha
            (representedTracialFourThirdsInclusion (representedScalarSandwich (G := FreeGroup α) A B T)) :=
        congrArg (representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha)
          (representedTracialFourThirdsScalarSandwich_inclusion (G := FreeGroup α) A B T)
      _ = representedTracialFourThirdsInclusion
          (representedFreeSymbolOutput N a (representedScalarSandwich (G := FreeGroup α) A B T)) :=
        representedTracialFourThirdsSymbol_inclusion (α := α) (ι := κ) N a ha _
      _ = representedTracialFourThirdsInclusion
          (representedScalarSandwich (G := FreeGroup α) A B (representedFreeSymbolOutput N a T)) :=
        congrArg (representedTracialFourThirdsInclusion (G := FreeGroup α) (ι := κ))
          (representedFreeSymbolOutput_scalarSandwich N a ha A B T)
      _ = representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B
          (representedTracialFourThirdsInclusion (representedFreeSymbolOutput N a T)) :=
        (representedTracialFourThirdsScalarSandwich_inclusion (G := FreeGroup α) A B
          (representedFreeSymbolOutput N a T)).symm
      _ = representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B
          (representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha
            (representedTracialFourThirdsInclusion T)) :=
        congrArg (representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B)
          (representedTracialFourThirdsSymbol_inclusion (α := α) (ι := ι) N a ha T).symm
  exact congrArg (fun f => f x) h

/-- The multiplier estimate holds for each scalar sandwich test, with exactly
its operator norm at the output level. This includes every S8/3-weighted test. -/
theorem representedTracialFourThirdsSymbol_scalarSandwich_norm_le
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :
    ‖representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B
      (representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha x)‖ ≤
      ‖representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha‖ *
        ‖representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B x‖ := by
  rw [← representedTracialFourThirdsSymbol_scalarSandwich N a ha A B x]
  exact (representedTracialFourThirdsSymbol (α := α) (ι := κ) N a ha).le_opNorm _


omit [Fintype κ] [DecidableEq κ] in
/-- Every completed q Fourier matrix entry is the actual scalar Fourier action. -/
theorem representedTracialFourThirdsEntry_symbol
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) (i j : ι) :
    representedTracialFourThirdsEntry (G := FreeGroup α) i j
        (representedTracialFourThirdsSymbol (ι := ι) N a ha y) =
      representedTracialFourThirdsSymbol (ι := Fin 1) N a ha
        (representedTracialFourThirdsEntry (G := FreeGroup α) i j y) :=
  (representedTracialFourThirdsSymbol_scalarSandwich N a ha
    (scalarCoordinateRow i) (scalarCoordinateColumn j) y).symm

omit [Fintype κ] [DecidableEq κ] in
section

/-- The Fourier estimate in the S8/3 sandwich norm before inserting a Schur bound. -/
theorem representedTracialFourThirdsSymbol_sandwichNorm_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm (G := FreeGroup α) (ι := ι)
        (representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha x) ≤
      ‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖ *
        representedTracialFourThirdsSandwichNorm (G := FreeGroup α) (ι := ι) x := by
  apply representedTracialFourThirdsSandwichNorm_le (G := FreeGroup α) (ι := ι) _ _
    (mul_nonneg (norm_nonneg _) (representedTracialFourThirdsSandwichNorm_nonneg (G := FreeGroup α) (ι := ι) x))
  intro A B
  calc
    ‖representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B
        (representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha x)‖ ≤
        ‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖ *
          ‖representedTracialFourThirdsScalarSandwich (G := FreeGroup α) A B x‖ :=
      representedTracialFourThirdsSymbol_scalarSandwich_norm_le N a ha A B x
    _ ≤ ‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖ *
        (representedTracialFourThirdsSandwichNorm (G := FreeGroup α) (ι := ι) x * schattenEightThird A * schattenEightThird B) :=
      mul_le_mul_of_nonneg_left (representedTracialFourThirdsSandwichNorm_bound (G := FreeGroup α) (ι := ι) x A B) (norm_nonneg _)
    _ = (‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖ *
        representedTracialFourThirdsSandwichNorm (G := FreeGroup α) (ι := ι) x) * schattenEightThird A * schattenEightThird B := by
      ring

/-- The same actual Fourier map, algebraically transported to the sandwich carrier. -/
def representedTracialFourThirdsSandwichSymbolLinear
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsSandwichSpace (FreeGroup α) ι →ₗ[ℂ]
      representedTracialFourThirdsSandwichSpace (FreeGroup α) ι :=
  (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι)).symm.toLinearMap.comp
    ((representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha).toLinearMap.comp
      (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι)).toLinearMap)

theorem representedTracialFourThirdsSandwichSymbolLinear_bound
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialFourThirdsSandwichSpace (FreeGroup α) ι) :
    ‖representedTracialFourThirdsSandwichSymbolLinear (α := α) (ι := ι) N a ha x‖ ≤
      ‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖ * ‖x‖ :=
  representedTracialFourThirdsSymbol_sandwichNorm_bound N a ha
    (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι) x)

/-- The Fourier action is continuous for the genuine S8/3 sandwich norm. -/
def representedTracialFourThirdsSandwichSymbol
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsSandwichSpace (FreeGroup α) ι →L[ℂ]
      representedTracialFourThirdsSandwichSpace (FreeGroup α) ι :=
  (representedTracialFourThirdsSandwichSymbolLinear (α := α) (ι := ι) N a ha).mkContinuous
    ‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖
    (representedTracialFourThirdsSandwichSymbolLinear_bound (α := α) (ι := ι) N a ha)

/-- No extra constant is incurred by passing to the S8/3 sandwich norm. -/
theorem representedTracialFourThirdsSandwichSymbol_opNorm_le_fourThirds
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSandwichSymbol (α := α) (ι := ι) N a ha‖ ≤
      ‖representedTracialFourThirdsSymbol (α := α) (ι := ι) N a ha‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact representedTracialFourThirdsSandwichSymbolLinear_bound N a ha

theorem representedTracialFourThirdsSandwichSymbol_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSandwichSymbol (α := α) (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a :=
  (representedTracialFourThirdsSandwichSymbol_opNorm_le_fourThirds N a ha).trans
    (representedTracialFourThirdsSymbol_opNorm_le N a ha)

/-- Exact supremum for the concrete S8/3 sandwich norm family, including level zero. -/
def representedTracialFourThirdsSandwichAmplifiedNorm
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    ‖representedTracialFourThirdsSandwichSymbol (α := α) (ι := Fin k) N a ha‖))

theorem representedTracialFourThirdsSandwichAmplifiedNorm_le_fourThirds
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsSandwichAmplifiedNorm N a ha ≤ representedTracialFourThirdsAmplifiedNorm N a ha := by
  have hne : (Set.range (fun k : ℕ =>
      ‖representedTracialFourThirdsSandwichSymbol (α := α) (ι := Fin k) N a ha‖)).Nonempty :=
    ⟨_, ⟨0, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨k, rfl⟩
  exact (representedTracialFourThirdsSandwichSymbol_opNorm_le_fourThirds N a ha).trans
    (representedTracialFourThirdsSymbol_le_amplifiedNorm N a ha k)

/-- The local D025 constant also bounds the actual sandwich-norm supremum. -/
theorem representedTracialFourThirdsSandwichAmplifiedNorm_le_localSchur
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsSandwichAmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurFourThirdAmplifiedNorm N a :=
  (representedTracialFourThirdsSandwichAmplifiedNorm_le_fourThirds N a ha).trans
    (representedTracialFourThirdsAmplifiedNorm_le_localSchur N a ha)

end
end Parcet.GroupTrace
