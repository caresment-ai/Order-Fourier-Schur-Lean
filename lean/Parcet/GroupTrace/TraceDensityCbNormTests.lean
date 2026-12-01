import Parcet.GroupTrace.TraceDensityCbNormBasic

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

local instance densityCbTestsRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbTestsRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbTestsRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbTestsRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbTestsRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityCbTestsClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityCbTestsClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityCbTestsClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityCbTestsClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

theorem representedL1DensityCbNorm_le_iff_tests
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    representedL1DensityCbNorm (G := G) (ι := ι) f ≤ K ↔
      ∀ k : ℕ, ∀ (A : Matrix (Fin k) ι ℂ) (B : Matrix ι (Fin k) ℂ),
        ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤
          K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  exact (representedL1DensityCbNorm_le_iff (G := G) (ι := ι) f K).trans
    (forall_congr' (fun k : ℕ =>
      representedL1DensityAmplification_norm_le_iff_tests
        (G := G) (ι := ι) (κ := Fin k) f K hK))

theorem representedL1DensityCbNorm_le_iff_normalized_tests
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    representedL1DensityCbNorm (G := G) (ι := ι) f ≤ K ↔
      ∀ k : ℕ, ∀ (A : Matrix (Fin k) ι ℂ) (B : Matrix ι (Fin k) ℂ),
        Real.sqrt (frobeniusSq A) ≤ 1 → Real.sqrt (frobeniusSq B) ≤ 1 →
          ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤ K := by
  exact (representedL1DensityCbNorm_le_iff (G := G) (ι := ι) f K).trans
    (forall_congr' (fun k : ℕ =>
      representedL1DensityAmplification_norm_le_iff_normalized_tests
        (G := G) (ι := ι) (κ := Fin k) f K hK))

end Parcet.GroupTrace
