import Parcet.GroupTrace.TracialFourThirdsCompletion

/-!
# The forward operator-norm inequality from trace duality

The completed trace-dual multiplier is bounded by the exact L4 norm of
the conjugated symbol, before any explicit Schur comparison is used.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem representedTracialFourThirdsSymbol_opNorm_le_conjugate_L4
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSymbol (ι := ι) N a ha‖ ≤
      ‖representedTracialL4SymbolLocal (ι := ι) N (fun g => star (a g))
        (freeBallSymbol_conj_support N a ha)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  apply isClosed_property
    (representedTracialFourThirdsCoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (isClosed_le (representedTracialFourThirdsSymbol (ι := ι) N a ha).continuous.norm
      (continuous_const.mul continuous_norm))
  intro X
  let Y := (WithLp.equiv (4 / 3) (matrixActionRange (G := FreeGroup α) (ι := ι))) X
  change ‖representedTracialFourThirdsSymbol (ι := ι) N a ha
      (representedTracialFourThirdsInclusion Y)‖ ≤
    ‖representedTracialL4SymbolLocal (ι := ι) N (fun g => star (a g))
      (freeBallSymbol_conj_support N a ha)‖ * ‖representedTracialFourThirdsInclusion Y‖
  rw [representedTracialFourThirdsSymbol_inclusion,
    representedTracialFourThirdsInclusion_norm, representedTracialFourThirdsInclusion_norm]
  have htrans := representedTracialL4SymbolLocal_transpose_traceFunctional N
    (fun g => star (a g)) (freeBallSymbol_conj_support N a ha) Y
  have hconj : (fun g => star (star (a g))) = a := by
    funext g
    exact star_star (a g)
  rw [hconj] at htrans
  rw [← htrans]
  have h := (banachTranspose (representedTracialL4SymbolLocal (ι := ι) N
    (fun g => star (a g)) (freeBallSymbol_conj_support N a ha))).le_opNorm
      (representedTracialL4TraceFunctional Y)
  rwa [banachTranspose_opNorm] at h

end Parcet.GroupTrace
