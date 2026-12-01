import Parcet.GroupTrace.TracialL4SandwichNorm

/-!
# The completed Fourier estimate in the concrete S8 sandwich norm

Transport the actual Fourier action to a distinct carrier with the proved
S8 sandwich norm. Naturality gives an operator-norm bound by the original
tracial L4 operator norm at every matrix level, hence the same explicit
D025 bound for the supremum of these sandwich operator norms.

The displayed supremum refers to this concrete norm family. It is not
renamed as a canonical completely bounded norm without the remaining
operator-space and factorization identification theorems.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

/-- A separate carrier for the S8 sandwich norm at one completed matrix level. -/
abbrev representedTracialL4SandwichSpace
    (G : Type uG) [Group G] [DecidableEq G]
    (ι : Type uι) [Fintype ι] [DecidableEq ι] :=
  WithLp 0 (representedTracialL4Completion (G := G) (ι := ι))

instance representedTracialL4SandwichSpaceNorm : Norm (representedTracialL4SandwichSpace G ι) where
  norm x := representedTracialL4SandwichNorm (G := G) (ι := ι)
    ((WithLp.equiv 0 (representedTracialL4Completion (G := G) (ι := ι))) x)

private def representedTracialL4SandwichSpaceCore :
    NormedSpace.Core ℂ (representedTracialL4SandwichSpace G ι) where
  norm_nonneg x := representedTracialL4SandwichNorm_nonneg (G := G) (ι := ι) _
  norm_smul c x := by
    change representedTracialL4SandwichNorm (G := G) (ι := ι)
      (c • (WithLp.equiv 0 (representedTracialL4Completion (G := G) (ι := ι))) x) =
      ‖c‖ * representedTracialL4SandwichNorm (G := G) (ι := ι)
        ((WithLp.equiv 0 (representedTracialL4Completion (G := G) (ι := ι))) x)
    exact representedTracialL4SandwichNorm_smul (G := G) (ι := ι) c _
  norm_triangle x y := representedTracialL4SandwichNorm_add_le (G := G) (ι := ι) _ _
  norm_eq_zero_iff x := representedTracialL4SandwichNorm_eq_zero_iff (G := G) (ι := ι) _

instance representedTracialL4SandwichSpaceNormedAddCommGroup :
    NormedAddCommGroup (representedTracialL4SandwichSpace G ι) :=
  NormedAddCommGroup.ofCore (representedTracialL4SandwichSpaceCore (G := G) (ι := ι))

instance representedTracialL4SandwichSpaceNormedSpace :
    NormedSpace ℂ (representedTracialL4SandwichSpace G ι) :=
  NormedSpace.ofCore (representedTracialL4SandwichSpaceCore (G := G) (ι := ι))

def representedTracialL4SandwichSpaceLinearEquiv :
    representedTracialL4SandwichSpace G ι ≃ₗ[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  WithLp.linearEquiv 0 ℂ (representedTracialL4Completion (G := G) (ι := ι))

theorem representedTracialL4SandwichSpace_norm (x : representedTracialL4SandwichSpace G ι) :
    ‖x‖ = representedTracialL4SandwichNorm (G := G) (ι := ι)
      (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι) x) := rfl

section FreeSymbol

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Fourier estimate in the S8 sandwich norm before inserting a Schur bound. -/
theorem representedTracialL4SymbolLocal_sandwichNorm_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι)
        (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x) ≤
      ‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖ *
        representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι) x := by
  apply representedTracialL4SandwichNorm_le (G := FreeGroup α) (ι := ι) _ _
    (mul_nonneg (norm_nonneg _) (representedTracialL4SandwichNorm_nonneg (G := FreeGroup α) (ι := ι) x))
  intro A B
  calc
    ‖representedTracialL4ScalarSandwich (G := FreeGroup α) A B
        (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x)‖ ≤
        ‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖ *
          ‖representedTracialL4ScalarSandwich (G := FreeGroup α) A B x‖ :=
      representedTracialL4SymbolLocal_scalarSandwich_norm_le N a ha A B x
    _ ≤ ‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖ *
        (representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι) x * schattenEight A * schattenEight B) :=
      mul_le_mul_of_nonneg_left (representedTracialL4SandwichNorm_bound (G := FreeGroup α) (ι := ι) x A B) (norm_nonneg _)
    _ = (‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖ *
        representedTracialL4SandwichNorm (G := FreeGroup α) (ι := ι) x) * schattenEight A * schattenEight B := by
      ring

/-- The same actual Fourier map, algebraically transported to the sandwich carrier. -/
def representedTracialL4SandwichSymbolLinear
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichSpace (FreeGroup α) ι →ₗ[ℂ]
      representedTracialL4SandwichSpace (FreeGroup α) ι :=
  (representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι)).symm.toLinearMap.comp
    ((representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha).toLinearMap.comp
      (representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι)).toLinearMap)

theorem representedTracialL4SandwichSymbolLinear_bound
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialL4SandwichSpace (FreeGroup α) ι) :
    ‖representedTracialL4SandwichSymbolLinear (α := α) (ι := ι) N a ha x‖ ≤
      ‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖ * ‖x‖ :=
  representedTracialL4SymbolLocal_sandwichNorm_bound N a ha
    (representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι) x)

/-- The Fourier action is continuous for the genuine S8 sandwich norm. -/
def representedTracialL4SandwichSymbol
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichSpace (FreeGroup α) ι →L[ℂ]
      representedTracialL4SandwichSpace (FreeGroup α) ι :=
  (representedTracialL4SandwichSymbolLinear (α := α) (ι := ι) N a ha).mkContinuous
    ‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖
    (representedTracialL4SandwichSymbolLinear_bound (α := α) (ι := ι) N a ha)

/-- No extra constant is incurred by passing to the S8 sandwich norm. -/
theorem representedTracialL4SandwichSymbol_opNorm_le_L4
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SandwichSymbol (α := α) (ι := ι) N a ha‖ ≤
      ‖representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact representedTracialL4SandwichSymbolLinear_bound N a ha

theorem representedTracialL4SandwichSymbol_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SandwichSymbol (α := α) (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a :=
  (representedTracialL4SandwichSymbol_opNorm_le_L4 N a ha).trans
    (representedTracialL4SymbolLocal_opNorm_le N a ha)

/-- Exact supremum for the concrete S8 sandwich norm family, including level zero. -/
def representedTracialL4SandwichAmplifiedNorm
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    ‖representedTracialL4SandwichSymbol (α := α) (ι := Fin k) N a ha‖))

theorem representedTracialL4SandwichAmplifiedNorm_le_L4
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichAmplifiedNorm N a ha ≤ representedTracialL4AmplifiedNorm N a ha := by
  have hne : (Set.range (fun k : ℕ =>
      ‖representedTracialL4SandwichSymbol (α := α) (ι := Fin k) N a ha‖)).Nonempty :=
    ⟨_, ⟨0, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨k, rfl⟩
  exact (representedTracialL4SandwichSymbol_opNorm_le_L4 N a ha).trans
    (representedTracialL4SymbolLocal_le_amplifiedNorm N a ha k)

/-- The local D025 constant also bounds the actual sandwich-norm supremum. -/
theorem representedTracialL4SandwichAmplifiedNorm_le_localSchur
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichAmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a :=
  (representedTracialL4SandwichAmplifiedNorm_le_L4 N a ha).trans
    (representedTracialL4AmplifiedNorm_le_localSchur N a ha)

end FreeSymbol

end Parcet.GroupTrace
