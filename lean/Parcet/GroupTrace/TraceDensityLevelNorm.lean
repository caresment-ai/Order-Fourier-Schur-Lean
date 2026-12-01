import Parcet.GroupTrace.TraceDensityMatrixEndpoint
import Parcet.GroupTrace.TraceDensityScalarHomogeneity
import Parcet.Analysis.MatrixHilbertSchmidtNormalization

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

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance densityLevelRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityLevelRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityLevelRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityLevelRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityLevelRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityLevelClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityLevelClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityLevelClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityLevelClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

theorem representedL1DensityAmplification_norm_le_iff_normalized_tests
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f‖ ≤ K ↔
      ∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
        Real.sqrt (frobeniusSq A) ≤ 1 → Real.sqrt (frobeniusSq B) ≤ 1 →
          ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤ K := by
  exact (representedL1DensityAmplification_norm_le_iff_tests
    (G := G) (ι := ι) (κ := κ) f K hK).trans
    (matrixHilbertSchmidt_tests_iff_normalized (ι := ι) (κ := κ)
    (E := representedTraceDensitySpace (G := G) (ι := κ))
    (fun (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) =>
      representedTraceDensityScalarSandwich (G := G) A B f)
    (fun c A B => representedTraceDensityScalarSandwich_smul_left (G := G) c A B f)
    (fun c A B => representedTraceDensityScalarSandwich_smul_right (G := G) c A B f) K hK)


/-- Actual operator norm at one amplification level, packaged as a real number. -/
def representedL1DensityLevelNorm
    (f : representedTraceDensitySpace (G := G) (ι := ι)) : ℝ :=
  ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f‖

theorem representedL1DensityLevelNorm_nonneg
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    0 ≤ representedL1DensityLevelNorm (G := G) (ι := ι) (κ := κ) f :=
  norm_nonneg (representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f)

theorem representedL1DensityLevelNorm_le_density
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityLevelNorm (G := G) (ι := ι) (κ := κ) f ≤ ‖f‖ :=
  representedL1DensityAmplification_opNorm_le (G := G) (ι := ι) (κ := κ) f

end Parcet.GroupTrace
