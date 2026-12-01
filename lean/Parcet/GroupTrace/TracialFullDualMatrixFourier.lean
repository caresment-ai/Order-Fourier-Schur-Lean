import Parcet.GroupTrace.TracialFullDualMatrixSpace
import Parcet.GroupTrace.TracialFullDualFourier
import Parcet.GroupTrace.TracialTraceDualFourier

/-!
# Fourier multipliers on the entire matrix dual

The scalar action is the Banach transpose of the inverse-symbol L4
multiplier, and its matrix action is literal entrywise application.
The full-dual density realization intertwines these maps at every
matrix level, with the transposition of density coordinates explicit.
Consequently their genuine operator-norm supremum is the previously
proved q sandwich supremum, with no trace-range restriction or loss.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The action on every scalar functional is literal precomposition by the
inverse-symbol L4 map, as required by the bilinear trace convention. -/
def representedFullDualFourier
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    NormedSpace.Dual ℂ (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)) →L[ℂ]
      NormedSpace.Dual ℂ (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)) :=
  banachTranspose (representedTracialL4SymbolLocal (ι := Fin 1) N (fun g => a g⁻¹)
    (freeBallSymbol_inverse_support N a ha))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem representedFullDualFourier_apply
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (f : NormedSpace.Dual ℂ (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)))
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)) :
    representedFullDualFourier N a ha f x =
      f (representedTracialL4SymbolLocal (ι := Fin 1) N (fun g => a g⁻¹)
        (freeBallSymbol_inverse_support N a ha) x) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualFourier_traceMap
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := Fin 1)) :
    representedFullDualFourier N a ha
        (representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := Fin 1) y) =
      representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := Fin 1)
        (representedTracialFourThirdsSymbol (ι := Fin 1) N a ha y) := by
  unfold representedFullDualFourier
  simpa only [inv_inv] using
    representedTracialFourThirdsTraceMap_symbol_transpose (ι := Fin 1) N (fun g => a g⁻¹)
      (freeBallSymbol_inverse_support N a ha) y

/-- The matrix action is defined entry by entry on arbitrary full-dual matrices. -/
def representedFullDualMatrixFourierEntries
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1))) →L[ℂ]
      Matrix ι ι (NormedSpace.Dual ℂ
        (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1))) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j =>
    (representedFullDualFourier N a ha).comp
      ((ContinuousLinearMap.proj j :
        (ι → NormedSpace.Dual ℂ
          (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1))) →L[ℂ]
          NormedSpace.Dual ℂ
            (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1))).comp
        (ContinuousLinearMap.proj i :
          Matrix ι ι (NormedSpace.Dual ℂ
            (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1))) →L[ℂ]
            (ι → NormedSpace.Dual ℂ
              (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)))))))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem representedFullDualMatrixFourierEntries_apply
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)))) (i j : ι) :
    representedFullDualMatrixFourierEntries N a ha Y i j =
      representedFullDualFourier N a ha (Y i j) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualMatrixFourierEntries_transpose
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := FreeGroup α) (ι := Fin 1)))) :
    representedFullDualMatrixFourierEntries N a ha Y.transpose =
      (representedFullDualMatrixFourierEntries N a ha Y).transpose := rfl

/-- The actual completed q map corresponds to the scalar transpose in every entry. -/
theorem representedFullDualMatrixFourierEntries_coordinates
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :
    representedFullDualMatrixFourierEntries N a ha
        (representedTracialFourThirdsFullDualCoordinates (G := FreeGroup α) (ι := ι) y) =
      representedTracialFourThirdsFullDualCoordinates (G := FreeGroup α) (ι := ι)
        (representedTracialFourThirdsSymbol N a ha y) := by
  ext i j
  simp only [representedFullDualMatrixFourierEntries_apply,
    representedTracialFourThirdsFullDualCoordinates_entry,
    representedTracialFourThirdsEntry_symbol, representedFullDualFourier_traceMap]

omit [Fintype ι] [DecidableEq ι] in
/-- The same literal action on the independently normed matrix-dual carrier. -/
def representedFullDualMatrixFourierLinear
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedFullDualMatrixSpace (FreeGroup α) n →ₗ[ℂ]
      representedFullDualMatrixSpace (FreeGroup α) n :=
  (representedFullDualMatrixSpaceLinearEquiv (G := FreeGroup α) (n := n)).symm.toLinearMap.comp
    ((representedFullDualMatrixFourierEntries (ι := Fin n) N a ha).toLinearMap.comp
      (representedFullDualMatrixSpaceLinearEquiv (G := FreeGroup α) (n := n)).toLinearMap)

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualMatrixFourierLinear_equiv
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsSandwichSpace (FreeGroup α) (Fin n)) :
    representedFullDualMatrixFourierLinear N a ha
        (representedTracialFourThirdsFullDualMatrixEquiv (G := FreeGroup α) (n := n) y) =
      representedTracialFourThirdsFullDualMatrixEquiv (G := FreeGroup α) (n := n)
        (representedTracialFourThirdsSandwichSymbol N a ha y) := by
  apply (representedFullDualMatrixSpaceLinearEquiv (G := FreeGroup α) (n := n)).injective
  change representedFullDualMatrixFourierEntries N a ha
      (representedTracialFourThirdsFullDualCoordinates (G := FreeGroup α) (ι := Fin n)
        (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := FreeGroup α) (ι := Fin n) y)).transpose =
    (representedTracialFourThirdsFullDualCoordinates (G := FreeGroup α) (ι := Fin n)
      (representedTracialFourThirdsSymbol N a ha
        (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := FreeGroup α) (ι := Fin n) y))).transpose
  rw [representedFullDualMatrixFourierEntries_transpose,
    representedFullDualMatrixFourierEntries_coordinates]

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualMatrixFourierLinear_bound
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : representedFullDualMatrixSpace (FreeGroup α) n) :
    ‖representedFullDualMatrixFourierLinear N a ha Y‖ ≤
      ‖representedTracialFourThirdsSandwichSymbol (ι := Fin n) N a ha‖ * ‖Y‖ := by
  obtain ⟨y, rfl⟩ :=
    (representedTracialFourThirdsFullDualMatrixEquiv (G := FreeGroup α) (n := n)).surjective Y
  rw [representedFullDualMatrixFourierLinear_equiv, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  exact (representedTracialFourThirdsSandwichSymbol (ι := Fin n) N a ha).le_opNorm y

omit [Fintype ι] [DecidableEq ι] in
/-- A genuine continuous operator for the literal full-dual matrix norm. -/
def representedFullDualMatrixFourier
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedFullDualMatrixSpace (FreeGroup α) n →L[ℂ]
      representedFullDualMatrixSpace (FreeGroup α) n :=
  (representedFullDualMatrixFourierLinear N a ha).mkContinuous
    ‖representedTracialFourThirdsSandwichSymbol (ι := Fin n) N a ha‖
    (representedFullDualMatrixFourierLinear_bound N a ha)

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualMatrixFourier_equiv
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsSandwichSpace (FreeGroup α) (Fin n)) :
    representedFullDualMatrixFourier N a ha
        (representedTracialFourThirdsFullDualMatrixEquiv (G := FreeGroup α) (n := n) y) =
      representedTracialFourThirdsFullDualMatrixEquiv (G := FreeGroup α) (n := n)
        (representedTracialFourThirdsSandwichSymbol N a ha y) :=
  representedFullDualMatrixFourierLinear_equiv N a ha y

omit [Fintype ι] [DecidableEq ι] in
/-- The entire matrix-dual operator has exactly the actual q sandwich operator norm. -/
theorem representedFullDualMatrixFourier_opNorm_eq
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedFullDualMatrixFourier (n := n) N a ha‖ =
      ‖representedTracialFourThirdsSandwichSymbol (ι := Fin n) N a ha‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact representedFullDualMatrixFourierLinear_bound N a ha
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have h := (representedFullDualMatrixFourier (n := n) N a ha).le_opNorm
      (representedTracialFourThirdsFullDualMatrixEquiv (G := FreeGroup α) (n := n) y)
    simpa only [representedFullDualMatrixFourier_equiv, LinearIsometryEquiv.norm_map] using h

omit [Fintype ι] [DecidableEq ι] in
/-- The genuine cb supremum for the full-dual matrix-norm family. -/
def representedFullDualFourierCbNorm
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖representedFullDualMatrixFourier (n := k) N a ha‖))

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualFourierCbValues_bddAbove
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    BddAbove (Set.range (fun k : ℕ => ‖representedFullDualMatrixFourier (n := k) N a ha‖)) := by
  refine ⟨Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (representedFullDualMatrixFourier_opNorm_eq (n := k) N a ha).trans_le
    (representedTracialFourThirdsSandwichSymbol_opNorm_le N a ha)

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualFourierCbNorm_eq_sandwich
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedFullDualFourierCbNorm N a ha =
      representedTracialFourThirdsSandwichAmplifiedNorm N a ha := by
  unfold representedFullDualFourierCbNorm representedTracialFourThirdsSandwichAmplifiedNorm
  simp only [representedFullDualMatrixFourier_opNorm_eq]

omit [Fintype ι] [DecidableEq ι] in
/-- D025 for the entire full-dual matrix family, at the actual local q Schur exponent. -/
theorem representedFullDualFourierCbNorm_le_localSchur
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedFullDualFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurFourThirdAmplifiedNorm N a := by
  rw [representedFullDualFourierCbNorm_eq_sandwich]
  exact representedTracialFourThirdsSandwichAmplifiedNorm_le_localSchur N a ha

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualFourierCbNorm_le_globalSchur
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedFullDualFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * finiteSchurFourThirdTestNorm a :=
  (representedFullDualFourierCbNorm_le_localSchur N a ha).trans
    (mul_le_mul_of_nonneg_left (freeBallSchurFourThirdAmplifiedNorm_le_global N a ha)
      (Real.sqrt_nonneg _))

end Parcet.GroupTrace
