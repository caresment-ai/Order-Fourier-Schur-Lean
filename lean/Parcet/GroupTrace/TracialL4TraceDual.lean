import Parcet.Analysis.BanachTranspose
import Parcet.GroupTrace.UniformFiniteSchur

/-!
# Trace functionals and the transpose of the completed multiplier

Each bounded represented operator defines an actual continuous functional
on the L4 completion. The Fourier multiplier's Banach transpose acts on
these functionals by the conjugated symbol. The exact transpose norm is
proved independently of any identification with a completed L^(4/3) space.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped BigOperators ComplexConjugate

section TraceFunctionals

variable {G ι : Type*} [Group G] [DecidableEq G]
  [Fintype ι] [DecidableEq ι]

/-- A bounded represented element paired against the completed L4 space.
Continuity initially follows through the already constructed L4-to-L2 map. -/
def representedTracialL4TraceFunctional
    (Y : matrixActionRange (G := G) (ι := ι)) :
    NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (innerSL ℂ (representedTracialL2Inclusion Y)).comp
    (representedTracialL4ToL2 (G := G) (ι := ι))

/-- This functional is the actual sesquilinear trace pairing on the core. -/
theorem representedTracialL4TraceFunctional_inclusion
    (Y X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4TraceFunctional Y (representedTracialL4Inclusion X) =
      representedTrace (star Y * X) := by
  unfold representedTracialL4TraceFunctional
  rw [ContinuousLinearMap.comp_apply, representedTracialL4ToL2_inclusion,
    innerSL_apply]
  exact representedCoefficientHilbert_inner Y X

/-- Functionals are determined by their values on bounded represented elements. -/
theorem representedTracialL4_dual_ext
    {f g : NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι))}
    (h : ∀ X : matrixActionRange (G := G) (ι := ι),
      f (representedTracialL4Inclusion X) = g (representedTracialL4Inclusion X)) : f = g := by
  apply DFunLike.coe_injective
  apply (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι)).equalizer
    f.continuous g.continuous
  funext Z
  exact h ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) Z)

theorem representedTracialL4TraceFunctional_zero :
    representedTracialL4TraceFunctional (0 : matrixActionRange (G := G) (ι := ι)) = 0 := by
  apply representedTracialL4_dual_ext
  intro X
  rw [representedTracialL4TraceFunctional_inclusion, star_zero, zero_mul,
    representedTrace_zero]
  rfl

theorem representedTracialL4TraceFunctional_add
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4TraceFunctional (Y + Z) =
      representedTracialL4TraceFunctional Y + representedTracialL4TraceFunctional Z := by
  apply representedTracialL4_dual_ext
  intro X
  rw [ContinuousLinearMap.add_apply, representedTracialL4TraceFunctional_inclusion,
    representedTracialL4TraceFunctional_inclusion, representedTracialL4TraceFunctional_inclusion,
    star_add, add_mul, representedTrace_add]

theorem representedTracialL4TraceFunctional_smul
    (c : ℂ) (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4TraceFunctional (c • Y) =
      star c • representedTracialL4TraceFunctional Y := by
  apply representedTracialL4_dual_ext
  intro X
  rw [ContinuousLinearMap.smul_apply, representedTracialL4TraceFunctional_inclusion,
    representedTracialL4TraceFunctional_inclusion, star_smul, smul_mul_assoc]
  exact map_smul (representedTraceLinear (G := G) (ι := ι)) (star c) (star Y * X)

/-- Trace faithfulness separates the representing bounded elements. -/
theorem representedTracialL4TraceFunctional_injective :
    Function.Injective (representedTracialL4TraceFunctional (G := G) (ι := ι)) := by
  intro Y Z h
  have heval : representedTrace (star Y * (Y - Z)) =
      representedTrace (star Z * (Y - Z)) := by
    have h' := congrArg
      (fun f : NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι)) =>
        f (representedTracialL4Inclusion (Y - Z))) h
    simpa only [representedTracialL4TraceFunctional_inclusion] using h'
  have hzero : representedTrace (star (Y - Z) * (Y - Z)) = 0 := by
    rw [star_sub, sub_mul]
    change (representedTraceLinear (G := G) (ι := ι))
      (star Y * (Y - Z) - star Z * (Y - Z)) = 0
    rw [map_sub]
    change representedTrace (star Y * (Y - Z)) - representedTrace (star Z * (Y - Z)) = 0
    rw [heval, sub_self]
  exact sub_eq_zero.mp (representedTrace_faithful (Y - Z) hzero)

end TraceFunctionals

section FourierTranspose

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι]

/-- The supported multiplier and its conjugate are adjoint for the actual
trace pairing; inputs are arbitrary bounded represented operators. -/
theorem representedFreeSymbolOutput_trace_adjoint
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y X : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTrace (star Y * representedFreeSymbolOutput N a X) =
      representedTrace (star (representedFreeSymbolOutput N (fun g => star (a g)) Y) * X) := by
  have hconj : ∀ g, N < g.toWord.length → star (a g) = 0 := by
    intro g hg
    rw [ha g hg, star_zero]
  rw [← representedCoefficientHilbert_inner, ← representedCoefficientHilbert_inner]
  simp only [representedCoefficientHilbert, PiLp.inner_apply,
    matrixCoefficientHilbert_apply, lp.inner_eq_tsum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply tsum_congr
  intro g
  change @inner ℂ _ _ (matrixFourierCoefficient (representedMatrix Y) g i j)
      (matrixFourierCoefficient (representedMatrix (representedFreeSymbolOutput N a X)) g i j) =
    @inner ℂ _ _
      (matrixFourierCoefficient
        (representedMatrix (representedFreeSymbolOutput N (fun g => star (a g)) Y)) g i j)
      (matrixFourierCoefficient (representedMatrix X) g i j)
  rw [representedFreeSymbolOutput_coefficient N a ha X,
    representedFreeSymbolOutput_coefficient N (fun g => star (a g)) hconj Y]
  simp only [Matrix.smul_apply, inner_smul_right, inner_smul_left, starRingEnd_apply, star_star]

/-- The completed multiplier's transpose has the same operator norm. -/
theorem representedTracialL4SymbolGlobalFinite_transpose_opNorm
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖banachTranspose (representedTracialL4SymbolGlobalFinite (ι := ι) N a ha)‖ =
      ‖representedTracialL4SymbolGlobalFinite (ι := ι) N a ha‖ :=
  banachTranspose_opNorm _

/-- The verified Fourier bound passes to the Banach transpose. -/
theorem representedTracialL4SymbolGlobalFinite_transpose_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖banachTranspose (representedTracialL4SymbolGlobalFinite (ι := ι) N a ha)‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * finiteSchurTestNorm a := by
  rw [representedTracialL4SymbolGlobalFinite_transpose_opNorm]
  exact representedTracialL4SymbolGlobalFinite_opNorm_le N a ha

/-- On bounded trace functionals the transpose is precisely the multiplier
with conjugated symbol, as required by sesquilinear trace duality. -/
theorem representedTracialL4SymbolGlobalFinite_transpose_traceFunctional
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    banachTranspose (representedTracialL4SymbolGlobalFinite (ι := ι) N a ha)
        (representedTracialL4TraceFunctional Y) =
      representedTracialL4TraceFunctional
        (representedFreeSymbolOutput N (fun g => star (a g)) Y) := by
  apply DFunLike.coe_injective
  apply (representedTracialL4CoreToCompletion_dense
    (G := FreeGroup α) (ι := ι)).equalizer
    (banachTranspose (representedTracialL4SymbolGlobalFinite (ι := ι) N a ha)
      (representedTracialL4TraceFunctional Y)).continuous
    (representedTracialL4TraceFunctional
      (representedFreeSymbolOutput N (fun g => star (a g)) Y)).continuous
  funext Z
  let X := (WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) Z
  change representedTracialL4TraceFunctional Y
      (representedTracialL4SymbolGlobalFinite N a ha (representedTracialL4Inclusion X)) =
    representedTracialL4TraceFunctional
      (representedFreeSymbolOutput N (fun g => star (a g)) Y) (representedTracialL4Inclusion X)
  rw [representedTracialL4SymbolGlobalFinite_inclusion,
    representedTracialL4TraceFunctional_inclusion,
    representedTracialL4TraceFunctional_inclusion]
  exact representedFreeSymbolOutput_trace_adjoint N a ha Y X

end FourierTranspose

end Parcet.GroupTrace
