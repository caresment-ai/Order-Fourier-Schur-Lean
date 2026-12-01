import Parcet.GroupTrace.TracialFourThirdsDuality
import Parcet.Recovery.SchurFourThirdNorm
import Parcet.Recovery.SchattenFourThirdFormula

/-!
# The concrete amplified D025 comparison at four and four-thirds

The norms here are actual operator norms on completed fractional trace
spaces and their suprema over all finite matrix sizes. The local Schur
norms are actual finite Schatten amplification norms at the same exponent.
This file does not identify those suprema with canonical operator-space
cb norms or construct infinite Schatten classes.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

variable {α : Type*} [Fintype α] [DecidableEq α]

def representedTracialFourThirdsAmplifiedNorm
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    ‖representedTracialFourThirdsSymbol (ι := Fin k) N a ha‖))

theorem representedTracialFourThirdsNormValues_bddAbove
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    BddAbove (Set.range (fun k : ℕ =>
      ‖representedTracialFourThirdsSymbol (ι := Fin k) N a ha‖)) := by
  refine ⟨Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact representedTracialFourThirdsSymbol_opNorm_le N a ha

theorem representedTracialFourThirdsSymbol_le_amplifiedNorm
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) (k : ℕ) :
    ‖representedTracialFourThirdsSymbol (ι := Fin k) N a ha‖ ≤
      representedTracialFourThirdsAmplifiedNorm N a ha :=
  le_csSup (representedTracialFourThirdsNormValues_bddAbove N a ha) ⟨k, rfl⟩

theorem representedTracialFourThirdsAmplifiedNorm_nonneg
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    0 ≤ representedTracialFourThirdsAmplifiedNorm N a ha :=
  (norm_nonneg _).trans (representedTracialFourThirdsSymbol_le_amplifiedNorm N a ha 0)

/-- Exact duality survives the supremum over every finite amplification. -/
theorem representedTracialFourThirdsAmplifiedNorm_eq_conjugate_L4
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsAmplifiedNorm N a ha =
      representedTracialL4AmplifiedNorm N (fun g => star (a g))
        (freeBallSymbol_conj_support N a ha) := by
  apply congrArg (fun f : ℕ → ℝ => sSup (Set.range f))
  funext k
  exact representedTracialFourThirdsSymbol_opNorm_eq_conjugate_L4 (ι := Fin k) N a ha

theorem representedTracialFourThirdsAmplifiedNorm_le_localSchur
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsAmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurFourThirdAmplifiedNorm N a := by
  rw [freeBallSchurFourThirdAmplifiedNorm_eq]
  apply csSup_le (⟨_, ⟨0, rfl⟩⟩ :
    (Set.range (fun k : ℕ =>
      ‖representedTracialFourThirdsSymbol (ι := Fin k) N a ha‖)).Nonempty)
  rintro _ ⟨k, rfl⟩
  exact representedTracialFourThirdsSymbol_opNorm_le N a ha

theorem representedTracialFourThirdsAmplifiedNorm_le_globalSchur
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsAmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * finiteSchurFourThirdTestNorm a :=
  (representedTracialFourThirdsAmplifiedNorm_le_localSchur N a ha).trans
    (mul_le_mul_of_nonneg_left (freeBallSchurFourThirdAmplifiedNorm_le_global N a ha)
      (Real.sqrt_nonneg _))

/-- Both concrete chains, with actual local and global finite-test norms at
their own exponent. No external Schur-bound or duality hypothesis remains. -/
theorem d025_concrete_amplified_comparison
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    (representedTracialL4AmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a) ∧
    (freeBallSchurAmplifiedNorm N a ≤ finiteSchurTestNorm a) ∧
    (representedTracialFourThirdsAmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurFourThirdAmplifiedNorm N a) ∧
    (freeBallSchurFourThirdAmplifiedNorm N a ≤ finiteSchurFourThirdTestNorm a) :=
  ⟨representedTracialL4AmplifiedNorm_le_localSchur N a ha,
    freeBallSchurAmplifiedNorm_le_global N a ha,
    representedTracialFourThirdsAmplifiedNorm_le_localSchur N a ha,
    freeBallSchurFourThirdAmplifiedNorm_le_global N a ha⟩

end Parcet.GroupTrace
