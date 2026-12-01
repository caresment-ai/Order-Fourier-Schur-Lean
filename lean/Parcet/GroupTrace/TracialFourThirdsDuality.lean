import Parcet.GroupTrace.TracialFourThirdsMoment
import Parcet.GroupTrace.TracialFourThirdsForwardNorm

/-!
# Exact Fourier multiplier norm duality at four and four-thirds

Both spaces are concrete completions of fractional trace norms. The reverse
inequality uses the cubic norming witness and the actual trace adjoint formula.
No assertion that every Banach functional is a trace functional is required.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

local instance tracialFourThirdsDualitySpectralOrder :
    PartialOrder (matrixActionRange (G := FreeGroup α) (ι := ι)) :=
  CStarAlgebra.spectralOrder _
local instance tracialFourThirdsDualityStarOrderedRing :
    StarOrderedRing (matrixActionRange (G := FreeGroup α) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing _

theorem representedFreeSymbolOutput_fourthRoot_le_conjugate_fourThirds
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (X : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialFourthRoot (representedFreeSymbolOutput N a X) ≤
      ‖representedTracialFourThirdsSymbol (ι := ι) N (fun g => star (a g))
        (freeBallSymbol_conj_support N a ha)‖ * representedTracialFourthRoot X := by
  let b : FreeGroup α → ℂ := fun g => star (a g)
  let hb := freeBallSymbol_conj_support N a ha
  let Q := representedTracialFourThirdsSymbol (ι := ι) N b hb
  apply fourth_root_bound_of_dual_pairing
    (representedTraceCLM (G := FreeGroup α) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := FreeGroup α) (ι := ι))
    (representedFreeSymbolOutput N a X) (‖Q‖ * representedTracialFourthRoot X)
    (mul_nonneg (norm_nonneg _) (representedTracialFourthRoot_nonneg X))
  intro G
  have hadj := representedFreeSymbolOutput_trace_adjoint N a ha (star G) X
  simp only [star_star] at hadj
  have hnorm := Q.le_opNorm (representedTracialFourThirdsInclusion (star G))
  change ‖representedTracialFourThirdsSymbol (ι := ι) N b hb
      (representedTracialFourThirdsInclusion (star G))‖ ≤ _ at hnorm
  rw [representedTracialFourThirdsSymbol_inclusion,
    representedTracialFourThirdsInclusion_norm,
    representedTracialFourThirdsInclusion_norm_moment] at hnorm
  have heval := (representedTracialL4TraceFunctional
    (representedFreeSymbolOutput N b (star G))).le_opNorm
      (representedTracialL4Inclusion X)
  rw [representedTracialL4TraceFunctional_inclusion,
    representedTracialL4Inclusion_norm] at heval
  change ‖representedTrace (representedFreeSymbolOutput N a X * G)‖ ≤ _
  rw [representedTrace_mul (representedFreeSymbolOutput N a X) G, hadj]
  calc
    _ ≤ ‖representedTracialL4TraceFunctional
        (representedFreeSymbolOutput N b (star G))‖ * representedTracialFourthRoot X := heval
    _ ≤ (‖Q‖ * representedTracialFourThirdsRoot (star G)) *
        representedTracialFourthRoot X :=
      mul_le_mul_of_nonneg_right hnorm (representedTracialFourthRoot_nonneg X)
    _ = _ := by
      simp only [representedTracialFourThirdsRoot, representedTracialFourThirdsMoment, star_star]
      ring

theorem representedTracialL4SymbolLocal_opNorm_le_conjugate_fourThirds
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SymbolLocal (ι := ι) N a ha‖ ≤
      ‖representedTracialFourThirdsSymbol (ι := ι) N (fun g => star (a g))
        (freeBallSymbol_conj_support N a ha)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  apply isClosed_property
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (isClosed_le (representedTracialL4SymbolLocal (ι := ι) N a ha).continuous.norm
      (continuous_const.mul continuous_norm))
  intro Z
  let X := (WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) Z
  change ‖representedTracialL4SymbolLocal (ι := ι) N a ha
      (representedTracialL4Inclusion X)‖ ≤ _
  rw [representedTracialL4SymbolLocal_inclusion, representedTracialL4Inclusion_norm]
  rw [(representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).norm_map]
  exact representedFreeSymbolOutput_fourthRoot_le_conjugate_fourThirds N a ha X

/-- Exact Banach operator norms, proved without a full-dual representation theorem. -/
theorem representedTracialFourThirdsSymbol_opNorm_eq_conjugate_L4
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSymbol (ι := ι) N a ha‖ =
      ‖representedTracialL4SymbolLocal (ι := ι) N (fun g => star (a g))
        (freeBallSymbol_conj_support N a ha)‖ := by
  apply le_antisymm (representedTracialFourThirdsSymbol_opNorm_le_conjugate_L4 N a ha)
  have h := representedTracialL4SymbolLocal_opNorm_le_conjugate_fourThirds
    (ι := ι) N (fun g => star (a g)) (freeBallSymbol_conj_support N a ha)
  have hconj : (fun g => star (star (a g))) = a := by
    funext g
    exact star_star (a g)
  simpa only [hconj] using h

end Parcet.GroupTrace
