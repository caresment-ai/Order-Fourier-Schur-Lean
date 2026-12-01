import Parcet.GroupTrace.TracialCalderonIdentification
import Parcet.GroupTrace.TracialL4SandwichComparison
import Parcet.Recovery.FiniteSchurCalderon
import Parcet.Recovery.CanonicalSchurMultiplier

/-!
# The actual Fourier multiplier on the independent Calderón matrix spaces

The isometry onto the entire quarter quotient transports the completed
Fourier action and retains its literal value on every bounded operator.
The cb norm below is defined as the supremum of actual operator norms on
these independently specified matrix spaces. Both the local and global
Schur terms act on their canonical matrix spaces.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedRing
  calderonDirectRangeNormedGroup calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexNormedAlgebra calderonDirectRangeComplexModule
  calderonDirectRangeComplexNormedSpace calderonDirectDualNormedGroup
  calderonDirectDualSeminormedGroup calderonDirectDualComplexNormedSpace
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

attribute [local instance] representedTracialCalderonNormedGroup
  representedTracialCalderonSeminormedGroup representedTracialCalderonAddCommGroup
  representedTracialCalderonAddCommMonoid representedTracialCalderonNorm
  representedTracialCalderonNormedSpace representedTracialCalderonModule
  representedTracialCalderonComplete

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The completed Fourier action on the full independent Calderón quotient. -/
noncomputable def canonicalFourierAmplification (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (n : ℕ) :
    representedTracialCalderonSpace (FreeGroup α) (Fin n) →L[ℂ]
      representedTracialCalderonSpace (FreeGroup α) (Fin n) :=
  isometricConjugate
    (E := representedTracialL4SandwichSpace (FreeGroup α) (Fin n))
    (F := representedTracialCalderonSpace (FreeGroup α) (Fin n))
    (representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n))
    (representedTracialL4SandwichSymbol (ι := Fin n) N a ha)

theorem canonicalFourierAmplification_apply (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (n : ℕ)
    (x : representedTracialCalderonSpace (FreeGroup α) (Fin n)) :
    canonicalFourierAmplification N a ha n x =
      representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n)
        (representedTracialL4SandwichSymbol N a ha
          ((representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n)).symm x)) := rfl

theorem canonicalFourierAmplification_intertwining (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (n : ℕ)
    (x : representedTracialL4SandwichSpace (FreeGroup α) (Fin n)) :
    canonicalFourierAmplification N a ha n (representedTracialCalderonEquiv x) =
      representedTracialCalderonEquiv (representedTracialL4SandwichSymbol N a ha x) :=
  isometricConjugate_apply_image
    (E := representedTracialL4SandwichSpace (FreeGroup α) (Fin n))
    (F := representedTracialCalderonSpace (FreeGroup α) (Fin n))
    (representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n))
    (representedTracialL4SandwichSymbol (ι := Fin n) N a ha) x

/-- No support condition is imposed on the bounded input operator. -/
theorem canonicalFourierAmplification_core (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (n : ℕ)
    (X : matrixActionRange (G := FreeGroup α) (ι := Fin n)) :
    canonicalFourierAmplification N a ha n
        (calderonCore (representedL1CbInclusion (G := FreeGroup α) (ι := Fin n)) (1 / 4 : ℂ) X) =
      calderonCore (representedL1CbInclusion (G := FreeGroup α) (ι := Fin n)) (1 / 4 : ℂ)
        (representedFreeSymbolOutput N a X) := by
  have hS := congrArg
    (representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := Fin n)).symm
    (representedTracialL4SymbolLocal_inclusion (ι := Fin n) N a ha X)
  exact (congrArg (canonicalFourierAmplification N a ha n)
    (representedTracialCalderonEquiv_inclusion (G := FreeGroup α) (ι := Fin n) X).symm).trans
      ((canonicalFourierAmplification_intertwining N a ha n
        ((representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := Fin n)).symm
          (representedTracialL4Inclusion (G := FreeGroup α) (ι := Fin n) X))).trans
        ((congrArg (representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n)) hS).trans
          (representedTracialCalderonEquiv_inclusion (G := FreeGroup α) (ι := Fin n)
            (representedFreeSymbolOutput N a X))))

theorem canonicalFourierAmplification_opNorm (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (n : ℕ) :
    ‖canonicalFourierAmplification N a ha n‖ =
      ‖representedTracialL4SandwichSymbol (ι := Fin n) N a ha‖ :=
  isometricConjugate_norm
    (E := representedTracialL4SandwichSpace (FreeGroup α) (Fin n))
    (F := representedTracialCalderonSpace (FreeGroup α) (Fin n))
    (representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n))
    (representedTracialL4SandwichSymbol (ι := Fin n) N a ha)

/-- The cb norm uses actual Fourier actions on the independently defined quotients. -/
noncomputable def canonicalFourierCbNorm (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  sSup (Set.range (fun n : ℕ => ‖canonicalFourierAmplification N a ha n‖))

theorem canonicalFourierCbNorm_eq_sandwich (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    canonicalFourierCbNorm N a ha = representedTracialL4SandwichAmplifiedNorm N a ha := by
  unfold canonicalFourierCbNorm representedTracialL4SandwichAmplifiedNorm
  simp only [canonicalFourierAmplification_opNorm]

theorem canonicalFourierAmplification_opNorm_le_localSchur (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (n : ℕ) :
    ‖canonicalFourierAmplification N a ha n‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) *
        ‖finiteSchurCalderonAmplification (fun g : FreeWordBall α N => g.val) a n‖ := by
  rw [canonicalFourierAmplification_opNorm, finiteSchurCalderonAmplification_opNorm_eq_sandwich]
  exact representedTracialL4SandwichSymbol_opNorm_le_localSandwich N a ha

theorem canonicalFourierCbNorm_le_localSchur (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    canonicalFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) *
        finiteSchurCalderonCbNorm (fun g : FreeWordBall α N => g.val) a := by
  rw [canonicalFourierCbNorm_eq_sandwich, finiteSchurCalderonCbNorm_eq_localSchurAmplifiedNorm]
  exact representedTracialL4SandwichAmplifiedNorm_le_localSchur N a ha

/-- Finite support supplies the boundedness data of the actual global Schur action. -/
noncomputable def freeBallCanonicalSchurCbNorm (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  canonicalSchurCbNorm a ⟨finiteSchurTestNorm a, finiteSchurTestNorm_freeBall_mem N a ha⟩

theorem freeBallCanonicalSchurCbNorm_eq (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallCanonicalSchurCbNorm N a ha = finiteSchurTestNorm a :=
  canonicalSchurCbNorm_eq_finiteSchurTestNorm a _

/-- The unconditional p=4 D025 estimate between the actual canonical cb norms. -/
theorem d025_canonical_four_comparison (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    canonicalFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallCanonicalSchurCbNorm N a ha := by
  exact (canonicalFourierCbNorm_le_localSchur N a ha).trans
    (mul_le_mul_of_nonneg_left (by
      rw [finiteSchurCalderonCbNorm_eq_localSchurAmplifiedNorm, freeBallCanonicalSchurCbNorm_eq]
      exact freeBallSchurAmplifiedNorm_le_global N a ha) (Real.sqrt_nonneg _))

end Parcet.GroupTrace
