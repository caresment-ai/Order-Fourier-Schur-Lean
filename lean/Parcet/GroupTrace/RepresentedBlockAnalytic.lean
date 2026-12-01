import Parcet.GroupTrace.RepresentedBlockAbsoluteTrace
import Parcet.Analysis.BinaryCStarNaturality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi

/-!
# Functional calculus on actual represented block diagonals

The genuine C-star diagonal map intertwines the real functional calculus
and complex exponential. The regularized quarter-interpolation source
therefore stays block diagonal, including singular inputs and empty
matrix levels. The coefficient algebra remains the group von Neumann
algebra throughout.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

universe uG uι uκ

variable {G : Type uG} [Group G]

local instance representedBlockAnalyticOperatorRealSMul {n : Type*} [Fintype n] :
    SMul ℝ (MatrixOperator G n) := ContinuousLinearMap.instSMul

local instance representedBlockAnalyticOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (matrixActionRange (G := G) (ι := n)) := CStarAlgebra.spectralOrder _
local instance representedBlockAnalyticStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (matrixActionRange (G := G) (ι := n)) := CStarAlgebra.spectralOrderedRing _

variable {ι : Type uι} {κ : Type uκ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem representedBlockDiagonal_selfAdjoint
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ))
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (representedBlockDiagonal X Y) := by
  change star (representedBlockDiagonal X Y) = _
  rw [representedBlockDiagonal_star, hX.star_eq, hY.star_eq]

theorem representedBlockDiagonal_cfcLog
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ))
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXs : ∀ x ∈ spectrum ℝ X, 0 < x) (hYs : ∀ y ∈ spectrum ℝ Y, 0 < y) :
    CFC.log (representedBlockDiagonal X Y) =
      representedBlockDiagonal (CFC.log X) (CFC.log Y) :=
  binaryCStarMap_cfcLog (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ))
    (representedBlockDiagonalStarAlgHom_continuous (G := G) (ι := ι) (κ := κ))
    X Y hX hY hXs hYs

theorem representedBlockDiagonal_exp
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    NormedSpace.exp ℂ (representedBlockDiagonal X Y) =
      representedBlockDiagonal (NormedSpace.exp ℂ X) (NormedSpace.exp ℂ Y) :=
  binaryCStarMap_exp (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ))
    (representedBlockDiagonalStarAlgHom_continuous (G := G) (ι := ι) (κ := κ)) X Y

theorem representedBlockDiagonal_sourceFamily
    (F₁ L₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ L₂ : matrixActionRange (G := G) (ι := κ)) (z : ℂ) :
    sourceFamily (representedBlockDiagonal F₁ F₂) (representedBlockDiagonal L₁ L₂) z =
      representedBlockDiagonal (sourceFamily F₁ L₁ z) (sourceFamily F₂ L₂ z) :=
  binaryCStarMap_sourceFamily (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ))
    (representedBlockDiagonalStarAlgHom_continuous (G := G) (ι := ι) (κ := κ)) F₁ L₁ F₂ L₂ z

theorem representedBlockDiagonal_quarterSourceFamily
    (F₁ L₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ L₂ : matrixActionRange (G := G) (ι := κ)) (z : ℂ) :
    quarterSourceFamily (representedBlockDiagonal F₁ F₂) (representedBlockDiagonal L₁ L₂) z =
      representedBlockDiagonal (quarterSourceFamily F₁ L₁ z) (quarterSourceFamily F₂ L₂ z) :=
  representedBlockDiagonal_sourceFamily F₁ L₁ F₂ L₂ (2 * z)

theorem representedBlockDiagonal_regularizedGram
    (F₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ : matrixActionRange (G := G) (ι := κ)) (ε : ℝ) :
    regularizedGram (representedBlockDiagonal F₁ F₂) ε =
      representedBlockDiagonal (regularizedGram F₁ ε) (regularizedGram F₂ ε) :=
  binaryCStarMap_regularizedGram
    (representedBlockDiagonalStarAlgHom (G := G) (ι := ι) (κ := κ)) F₁ F₂ ε

omit [Fintype κ] [DecidableEq κ] in
theorem represented_regularizedGram_spectrum_pos
    (F : matrixActionRange (G := G) (ι := ι)) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) (hx : x ∈ spectrum ℝ (regularizedGram F ε)) : 0 < x := by
  have hx' : (x - ε) + ε ∈ spectrum ℝ
      (algebraMap ℝ (matrixActionRange (G := G) (ι := ι)) ε + star F * F) := by
    simpa only [sub_add_cancel] using hx
  have hy : x - ε ∈ spectrum ℝ (star F * F) := spectrum.add_mem_add_iff.mp hx'
  have hnonneg : 0 ≤ x - ε := spectrum_nonneg_of_nonneg (star_mul_self_nonneg F) hy
  linarith

theorem representedBlockDiagonal_regularizedGram_log
    (F₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ : matrixActionRange (G := G) (ι := κ)) {ε : ℝ} (hε : 0 < ε) :
    CFC.log (regularizedGram (representedBlockDiagonal F₁ F₂) ε) =
      representedBlockDiagonal (CFC.log (regularizedGram F₁ ε))
        (CFC.log (regularizedGram F₂ ε)) := by
  rw [representedBlockDiagonal_regularizedGram]
  exact representedBlockDiagonal_cfcLog _ _
    (regularizedGram_selfAdjoint F₁ ε) (regularizedGram_selfAdjoint F₂ ε)
    (represented_regularizedGram_spectrum_pos F₁ hε)
    (represented_regularizedGram_spectrum_pos F₂ hε)

/-- The regularized analytic source remains a literal represented block diagonal. -/
theorem representedBlockDiagonal_regularizedQuarterSource
    (F₁ : matrixActionRange (G := G) (ι := ι))
    (F₂ : matrixActionRange (G := G) (ι := κ)) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    quarterSourceFamily (representedBlockDiagonal F₁ F₂)
        (CFC.log (regularizedGram (representedBlockDiagonal F₁ F₂) ε)) z =
      representedBlockDiagonal
        (quarterSourceFamily F₁ (CFC.log (regularizedGram F₁ ε)) z)
        (quarterSourceFamily F₂ (CFC.log (regularizedGram F₂ ε)) z) := by
  rw [representedBlockDiagonal_regularizedGram_log F₁ F₂ hε,
    representedBlockDiagonal_quarterSourceFamily]

end Parcet.GroupTrace
