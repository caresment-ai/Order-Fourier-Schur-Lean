import Parcet.GroupTrace.TraceDensityCbNormTests
import Parcet.GroupTrace.TraceDensityScalarComposition
import Parcet.Analysis.FiniteCoordinateWeights

/-!
# The amplified norm separates closed densities and controls the ordinary dual norm

Finite coordinate weights have an exact left inverse. Applying the
rectangular endpoint and its inverse pullback gives an explicit finite
level bound, including the empty index type.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

local instance densitySeparationRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densitySeparationRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densitySeparationRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densitySeparationRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densitySeparationRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densitySeparationClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densitySeparationClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densitySeparationClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densitySeparationClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

theorem representedTraceDensity_norm_le_cbNorm
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    ‖f‖ ≤ (Fintype.card ι : ℝ) ^ 2 * representedL1DensityCbNorm (G := G) (ι := ι) f := by
  let e : ι ↪ Fin (Fintype.card ι) := (Fintype.equivFin ι).toEmbedding
  let A := finiteCoordinateWeight e
  let B := A.transpose
  have hBA : B * A = 1 := finiteCoordinateWeight_transpose_mul e
  have hAB : Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) = Fintype.card ι :=
    finiteCoordinateWeight_hilbertSchmidt_product e
  let g := representedTraceDensityScalarSandwich (G := G) A B f
  have hinv := representedTraceDensityScalarSandwich_left_inverse (G := G) A B hBA f
  have hback : ‖f‖ ≤ ‖g‖ * Real.sqrt (frobeniusSq B) * Real.sqrt (frobeniusSq A) :=
    (congrArg (fun z : representedTraceDensitySpace (G := G) (ι := ι) => ‖z‖) hinv).symm.le.trans
      (representedTraceDensityScalarSandwich_norm_le (G := G) B A g)
  have htest : ‖g‖ ≤ representedL1DensityCbNorm (G := G) (ι := ι) f *
      Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
    (representedL1DensityCbNorm_le_iff_tests (G := G) (ι := ι) f _
      (representedL1DensityCbNorm_nonneg (G := G) (ι := ι) f)).mp
        le_rfl (Fintype.card ι) A B
  calc
    ‖f‖ ≤ ‖g‖ * Real.sqrt (frobeniusSq B) * Real.sqrt (frobeniusSq A) := hback
    _ ≤ (representedL1DensityCbNorm (G := G) (ι := ι) f *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) *
          Real.sqrt (frobeniusSq B) * Real.sqrt (frobeniusSq A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htest (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = representedL1DensityCbNorm (G := G) (ι := ι) f *
        (Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) ^ 2 := by ring
    _ = representedL1DensityCbNorm (G := G) (ι := ι) f * (Fintype.card ι : ℝ) ^ 2 :=
      congrArg (fun r : ℝ => representedL1DensityCbNorm (G := G) (ι := ι) f * r ^ 2) hAB
    _ = _ := by ring

theorem representedL1DensityCbNorm_zero :
    representedL1DensityCbNorm (G := G) (ι := ι)
      (0 : representedTraceDensitySpace (G := G) (ι := ι)) = 0 := by
  apply le_antisymm
  · simpa only [norm_zero] using representedL1DensityCbNorm_le_density (G := G) (ι := ι)
      (0 : representedTraceDensitySpace (G := G) (ι := ι))
  · exact representedL1DensityCbNorm_nonneg (G := G) (ι := ι) 0

theorem representedL1DensityCbNorm_eq_zero_iff
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityCbNorm (G := G) (ι := ι) f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hb := representedTraceDensity_norm_le_cbNorm (G := G) (ι := ι) f
    have hz := (congrArg (fun r : ℝ => (Fintype.card ι : ℝ) ^ 2 * r) h).trans (mul_zero _)
    exact norm_eq_zero.mp (le_antisymm (hb.trans_eq hz) (norm_nonneg f))
  · rintro rfl
    exact representedL1DensityCbNorm_zero (G := G) (ι := ι)

end Parcet.GroupTrace
