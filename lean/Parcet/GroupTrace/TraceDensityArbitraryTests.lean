import Parcet.GroupTrace.TraceDensityCbNormTests
import Parcet.GroupTrace.TraceDensityScalarComposition
import Parcet.Analysis.FiniteCoordinateWeights

/-!
# From Fin-indexed cb suprema to all actual finite rectangular tests

Coordinate weights implement equivalences with Fin(card κ). Their two
Gram identities give an isometry on the completed trace-density norm.
Composition and exact Hilbert-Schmidt invariance then transfer the Fin
supremum to arbitrary finite target indices, including the empty case.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G i j k : Type*} [Group G]
variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]

local instance densityFiniteBridgeRangeCStar {idx : Type*} [Fintype idx] [DecidableEq idx] :
    CStarAlgebra (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeRangeNormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeRangeSeminormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeRangeModule {idx : Type*} [Fintype idx] [DecidableEq idx] :
    Module ℂ (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeRangeNormedSpace {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeClosedNormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeClosedSeminormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeClosedModule {idx : Type*} [Fintype idx] [DecidableEq idx] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

local instance densityFiniteBridgeClosedNormedSpace {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

omit [Fintype k] [DecidableEq k] in
/-- An isometric rectangular scalar weight acts contractively on the closed density norm. -/
theorem representedTraceDensityScalarSandwich_norm_le_of_isometry
    (A : Matrix j i ℂ) (hA : A.conjTranspose * A = 1)
    (f : representedTraceDensitySpace (G := G) (ι := i)) :
    ‖representedTraceDensityScalarSandwich (G := G) A A.conjTranspose f‖ ≤ ‖f‖ := by
  change ‖(representedTraceDensityScalarSandwich (G := G) A A.conjTranspose f :
    matrixActionRange (G := G) (ι := j) →L[ℂ] ℂ)‖ ≤
    ‖(f : matrixActionRange (G := G) (ι := i) →L[ℂ] ℂ)‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  rw [representedTraceDensityScalarSandwich_apply]
  have hc := representedScalarSandwich_isometry_compression_norm (G := G) A A.conjTranspose
    hA (by simpa only [Matrix.conjTranspose_conjTranspose] using hA) X
  exact ((f : matrixActionRange (G := G) (ι := i) →L[ℂ] ℂ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hc (norm_nonneg _))

omit [Fintype k] [DecidableEq k] in
/-- Two inverse Gram identities give an actual density isometry. -/
theorem representedTraceDensityScalarSandwich_norm_eq_of_two_grams
    (A : Matrix j i ℂ) (hA : A.conjTranspose * A = 1)
    (hB : A * A.conjTranspose = 1)
    (f : representedTraceDensitySpace (G := G) (ι := i)) :
    ‖representedTraceDensityScalarSandwich (G := G) A A.conjTranspose f‖ = ‖f‖ := by
  apply le_antisymm (representedTraceDensityScalarSandwich_norm_le_of_isometry (G := G) A hA f)
  have hb := representedTraceDensityScalarSandwich_norm_le_of_isometry (G := G) A.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hB)
    (representedTraceDensityScalarSandwich (G := G) A A.conjTranspose f)
  have he := (congrArg
    (fun R : Matrix j i ℂ => representedTraceDensityScalarSandwich (G := G) A.conjTranspose R
      (representedTraceDensityScalarSandwich (G := G) A A.conjTranspose f))
    (Matrix.conjTranspose_conjTranspose A)).trans
      (representedTraceDensityScalarSandwich_left_inverse (G := G) A A.conjTranspose hA f)
  exact (congrArg (fun v : representedTraceDensitySpace (G := G) (ι := i) => ‖v‖) he).symm.le.trans hb

omit [Fintype k] [DecidableEq k] in
/-- Coordinate transport preserves the true closed density norm, with no dimension factor. -/
theorem representedTraceDensityScalarSandwich_coordinate_norm
    (e : i ≃ j) (f : representedTraceDensitySpace (G := G) (ι := i)) :
    ‖representedTraceDensityScalarSandwich (G := G)
        (finiteCoordinateWeight e.toEmbedding) (finiteCoordinateWeight e.toEmbedding).transpose f‖ =
      ‖f‖ := by
  have hA : (finiteCoordinateWeight e.toEmbedding).conjTranspose *
      finiteCoordinateWeight e.toEmbedding = 1 := by
    rw [finiteCoordinateWeight_conjTranspose, finiteCoordinateWeight_transpose_mul]
  have hB : finiteCoordinateWeight e.toEmbedding *
      (finiteCoordinateWeight e.toEmbedding).conjTranspose = 1 := by
    rw [finiteCoordinateWeight_conjTranspose, finiteCoordinateWeight_mul_transpose]
  simpa only [finiteCoordinateWeight_conjTranspose] using
    representedTraceDensityScalarSandwich_norm_eq_of_two_grams (G := G)
      (finiteCoordinateWeight e.toEmbedding) hA hB f

omit [Fintype k] [DecidableEq k] in
/-- The Fin-indexed cb norm controls every literal finite rectangular sandwich test. -/
theorem representedL1DensityScalarSandwich_le_cbNorm
    (f : representedTraceDensitySpace (G := G) (ι := i))
    (A : Matrix j i ℂ) (B : Matrix i j ℂ) :
    ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤
      representedL1DensityCbNorm (G := G) (ι := i) f *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  let e := Fintype.equivFin j
  let E := finiteCoordinateWeight e.toEmbedding
  have h := (representedL1DensityCbNorm_le_iff_tests (G := G) (ι := i) f
    (representedL1DensityCbNorm (G := G) (ι := i) f)
    (representedL1DensityCbNorm_nonneg (G := G) (ι := i) f)).mp le_rfl
      (Fintype.card j) (E * A) (B * E.transpose)
  have hc := representedTraceDensityScalarSandwich_comp (G := G) E E.transpose A B f
  have hn := representedTraceDensityScalarSandwich_coordinate_norm (G := G) e
    (representedTraceDensityScalarSandwich (G := G) A B f)
  have hnorm := hn.symm.trans (congrArg
    (fun v : representedTraceDensitySpace (G := G) (ι := Fin (Fintype.card j)) => ‖v‖) hc)
  have hcost := congrArg₂
    (fun r s : ℝ => representedL1DensityCbNorm (G := G) (ι := i) f * Real.sqrt r * Real.sqrt s)
    (finiteCoordinateWeight_mul_frobeniusSq e A)
    (finiteCoordinateWeight_right_mul_frobeniusSq e B)
  exact hnorm.le.trans (h.trans_eq hcost)

omit [Fintype k] [DecidableEq k] in
/-- The actual amplification at every finite index type is bounded by the same cb supremum. -/
theorem representedL1DensityAmplification_le_cbNorm_arbitrary
    (f : representedTraceDensitySpace (G := G) (ι := i)) :
    ‖representedL1DensityAmplification (G := G) (ι := i) (κ := j) f‖ ≤
      representedL1DensityCbNorm (G := G) (ι := i) f :=
  (representedL1DensityAmplification_norm_le_iff_tests (G := G) (ι := i) (κ := j) f _
    (representedL1DensityCbNorm_nonneg (G := G) (ι := i) f)).mpr
      (representedL1DensityScalarSandwich_le_cbNorm (G := G) f)

end Parcet.GroupTrace
