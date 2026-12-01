import Parcet.GroupTrace.CompletedTraceAmplificationEntries
import Parcet.GroupTrace.TracialFourThirdsSandwichSymbol
import Parcet.GroupTrace.TracialFourThirdsBilinearTranspose
import Parcet.GroupTrace.TracialSandwichNormEquality

/-!
# Fourier transposition at every actual trace amplification

The inverse group symbol is the transpose for the bilinear trace pairing.
The literal opposite entry formula proves this identity at every matrix
level. The exact Banach transpose norm equality and the proved fourth
factorization control the q sandwich Fourier norm by the L4 sandwich
Fourier norm, with no dimension loss and no assumed surjectivity of
a Banach dual embedding.
-/

noncomputable section
namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance traceDualFourierTargetNormedAddCommGroup :
    NormedAddCommGroup
      (representedTracialL4SandwichSpace (FreeGroup α) κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance traceDualFourierTargetSeminormedAddCommGroup :
    SeminormedAddCommGroup
      (representedTracialL4SandwichSpace (FreeGroup α) κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  (traceDualFourierTargetNormedAddCommGroup (α := α) (ι := ι) (κ := κ)).toSeminormedAddCommGroup
local instance traceDualFourierTargetNormedSpace :
    NormedSpace ℂ
      (representedTracialL4SandwichSpace (FreeGroup α) κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance traceDualFourierCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore (FreeGroup α) ι)).toModule

theorem representedOppositeTraceDualAmplification_symbol_entry
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι))
    (z : representedTracialL4Completion (G := FreeGroup α) (ι := κ)) (u v : ι × κ) :
    representedOppositeTraceDualAmplification (G := FreeGroup α) (κ := κ)
        (representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
          (freeBallSymbol_inverse_support N a ha) y)
        ((representedTracialL4SandwichSpaceEquiv (G := FreeGroup α) (ι := κ)).symm z) u v =
      representedOppositeTraceDualAmplification (G := FreeGroup α) (κ := κ) y
        ((representedTracialL4SandwichSpaceEquiv (G := FreeGroup α) (ι := κ)).symm
          (representedTracialL4SymbolLocal (ι := κ) N a ha z)) u v := by
  let qy := representedTracialFourThirdsEntry (G := FreeGroup α) v.1 u.1 y
  let px := representedTracialL4Entry (G := FreeGroup α) u.2 v.2 z
  let Q := representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
    (freeBallSymbol_inverse_support N a ha)
  let q := representedTracialFourThirdsSymbol (ι := Fin 1) N (fun g => a g⁻¹)
    (freeBallSymbol_inverse_support N a ha)
  let T := representedTracialL4SymbolLocal (ι := κ) N a ha
  let t := representedTracialL4SymbolLocal (ι := Fin 1) N a ha
  let J := representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := Fin 1)
  have hq : representedTracialFourThirdsEntry (G := FreeGroup α) v.1 u.1 (Q y) = q qy :=
    representedTracialFourThirdsEntry_symbol N (fun g => a g⁻¹)
      (freeBallSymbol_inverse_support N a ha) y v.1 u.1
  have hp : representedTracialL4Entry (G := FreeGroup α) u.2 v.2 (T z) = t px :=
    representedTracialL4MatrixCoordinatesEquiv_symbol_entry N a ha z u.2 v.2
  calc
    _ = J (representedTracialFourThirdsEntry (G := FreeGroup α) v.1 u.1 (Q y)) px :=
      representedOppositeTraceDualAmplification_entry (G := FreeGroup α) (ι := ι) (κ := κ)
        (Q y) z u v
    _ = J (q qy) px := congrArg (fun w => J w px) hq
    _ = J qy (t px) := (representedTracialFourThirdsTraceMap_symbol_pairing N a ha qy px).symm
    _ = J qy (representedTracialL4Entry (G := FreeGroup α) u.2 v.2 (T z)) :=
      congrArg (fun w => J qy w) hp.symm
    _ = _ := (representedOppositeTraceDualAmplification_entry
      (G := FreeGroup α) (ι := ι) (κ := κ) y (T z) u v).symm

omit [Fintype κ] [DecidableEq κ] in
/-- The exact Banach transpose identity and the proved fourth factorization give
this matrix-level bound with no loss of constant. -/
theorem representedTracialFourThirdsSandwichSymbol_inverse_opNorm_le_L4Sandwich
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSandwichSymbol (ι := ι) N (fun g => a g⁻¹)
        (freeBallSymbol_inverse_support N a ha)‖ ≤
      ‖representedTracialL4SandwichSymbol (ι := ι) N a ha‖ := by
  calc
    _ ≤ ‖representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
        (freeBallSymbol_inverse_support N a ha)‖ :=
      representedTracialFourThirdsSandwichSymbol_opNorm_le_fourThirds N (fun g => a g⁻¹)
        (freeBallSymbol_inverse_support N a ha)
    _ = ‖representedTracialL4SymbolLocal (ι := ι) N a ha‖ :=
      representedTracialFourThirdsSymbol_inverse_opNorm_eq_L4 N a ha
    _ = _ := (representedTracialL4SandwichSymbol_opNorm_eq_L4 N a ha).symm

end Parcet.GroupTrace
