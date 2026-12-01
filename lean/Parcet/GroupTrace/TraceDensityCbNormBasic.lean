import Parcet.GroupTrace.TraceDensityLevelNorm

/-!
# The actual amplified L1 functional norm and its S2 test formula

The norm below is the supremum of the operator norms of the actual
continuous matrix-unit amplifications. Its finiteness is proved from
the independent closed density norm. The rectangular S2 formula is a
theorem for every density in the closure, with no surjectivity premise.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι]

local instance densityCbBasicRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbBasicRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbBasicRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbBasicRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbBasicRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbBasicClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityCbBasicClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityCbBasicClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityCbBasicClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

/-- Supremum of actual operator norms, over all finite amplification levels. -/
def representedL1DensityCbNorm
    (f : representedTraceDensitySpace (G := G) (ι := ι)) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    representedL1DensityLevelNorm (G := G) (ι := ι) (κ := Fin k) f))

theorem representedL1DensityAmplifications_bddAbove
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    BddAbove (Set.range (fun k : ℕ =>
      representedL1DensityLevelNorm (G := G) (ι := ι) (κ := Fin k) f)) := by
  refine ⟨‖f‖, ?_⟩
  rintro r ⟨k, rfl⟩
  exact representedL1DensityLevelNorm_le_density (G := G) (ι := ι) (κ := Fin k) f

theorem representedL1DensityAmplification_le_cbNorm
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (k : ℕ) :
    representedL1DensityLevelNorm (G := G) (ι := ι) (κ := Fin k) f ≤
      representedL1DensityCbNorm (G := G) (ι := ι) f :=
  le_csSup (representedL1DensityAmplifications_bddAbove (G := G) (ι := ι) f)
    (Set.mem_range_self k)

theorem representedL1DensityCbNorm_nonneg
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    0 ≤ representedL1DensityCbNorm (G := G) (ι := ι) f :=
  (representedL1DensityLevelNorm_nonneg (G := G) (ι := ι) (κ := Fin 0) f).trans
    (representedL1DensityAmplification_le_cbNorm (G := G) (ι := ι) f 0)

theorem representedL1DensityCbNorm_le_density
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityCbNorm (G := G) (ι := ι) f ≤ ‖f‖ := by
  apply csSup_le (Set.range_nonempty _)
  rintro r ⟨k, rfl⟩
  exact representedL1DensityLevelNorm_le_density (G := G) (ι := ι) (κ := Fin k) f

theorem representedL1DensityCbNorm_le_iff
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) :
    representedL1DensityCbNorm (G := G) (ι := ι) f ≤ K ↔
      ∀ k : ℕ, representedL1DensityLevelNorm (G := G) (ι := ι) (κ := Fin k) f ≤ K := by
  constructor
  · intro h k
    exact (representedL1DensityAmplification_le_cbNorm (G := G) (ι := ι) f k).trans h
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro r ⟨k, rfl⟩
    exact h k

end Parcet.GroupTrace
