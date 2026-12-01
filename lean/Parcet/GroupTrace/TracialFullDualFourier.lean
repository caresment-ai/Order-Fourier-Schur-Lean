import Parcet.GroupTrace.TracialFourThirdsFullDual
import Parcet.GroupTrace.TracialFourThirdsBilinearTranspose

/-!
# Fourier transposition on the entire ordinary L4 dual

The full-dual representation transports the Banach transpose to the actual
four-thirds Fourier multiplier for every continuous functional. The bilinear
trace convention requires the inverse symbol `g ↦ a(g⁻¹)`; no conjugation or
matrix-opposite convention is silently replaced.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

private theorem fullDualEquiv_symm_transport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (Q : E →L[ℂ] E) (T : F →L[ℂ] F)
    (h : ∀ y, T (e y) = e (Q y)) (f : F) :
    e.symm (T f) = Q (e.symm f) := by
  apply e.injective
  rw [e.apply_symm_apply]
  simpa only [e.apply_symm_apply] using h (e.symm f)

private theorem fullDualEquiv_conjugates {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (Q : E →L[ℂ] E) (T : F →L[ℂ] F)
    (h : ∀ y, T (e y) = e (Q y)) :
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Q.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) = T := by
  apply ContinuousLinearMap.ext
  intro f
  change e (Q (e.symm f)) = T f
  simpa only [e.apply_symm_apply] using (h (e.symm f)).symm

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Transposition acts on every continuous functional, without a trace-range premise. -/
theorem representedTracialFourThirdsFullDualEquiv_symm_transpose
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (f : NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := FreeGroup α) (ι := ι))) :
    (representedTracialFourThirdsFullDualEquiv (G := FreeGroup α) (ι := ι)).symm
        (banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha) f) =
      representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
        (freeBallSymbol_inverse_support N a ha)
        ((representedTracialFourThirdsFullDualEquiv (G := FreeGroup α) (ι := ι)).symm f) := by
  exact fullDualEquiv_symm_transport
    (representedTracialFourThirdsFullDualEquiv (G := FreeGroup α) (ι := ι))
    (representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
      (freeBallSymbol_inverse_support N a ha))
    (banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha))
    (representedTracialFourThirdsTraceMap_symbol_transpose N a ha) f

/-- The full dual action is exactly conjugation by the proved isometric equivalence. -/
theorem representedTracialFourThirdsFullDualEquiv_conjugates_fourier_transpose
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ((representedTracialFourThirdsFullDualEquiv (G := FreeGroup α) (ι := ι)).toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
          (freeBallSymbol_inverse_support N a ha)).comp
        (representedTracialFourThirdsFullDualEquiv (G := FreeGroup α) (ι := ι)).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha) := by
  exact fullDualEquiv_conjugates
    (representedTracialFourThirdsFullDualEquiv (G := FreeGroup α) (ι := ι))
    (representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
      (freeBallSymbol_inverse_support N a ha))
    (banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha))
    (representedTracialFourThirdsTraceMap_symbol_transpose N a ha)

end Parcet.GroupTrace
