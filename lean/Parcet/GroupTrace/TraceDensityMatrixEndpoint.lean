import Parcet.GroupTrace.TraceDensityMatrixAmplification

/-!
# The matrix L1 endpoint on the completed density spaces

The test norm is the ordinary continuous-dual norm on each matrix-level
closed density space. The amplification is the actual continuous map
defined by matrix-unit evaluation, with the opposite indices explicit on
bounded densities.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped BigOperators Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance densityMatrixEndpointGroupDecidable : DecidableEq G := Classical.decEq G

local instance densityEndpointRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityEndpointRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityEndpointRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityEndpointRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityEndpointRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityEndpointClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityEndpointClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityEndpointClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityEndpointClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

theorem representedTrace_matrixUnit_pairing
    (Y : matrixActionRange (G := G) (ι := ι)) (i j : ι)
    (Z : matrixActionRange (G := G) (ι := Fin 1)) :
    representedTrace (G := G) (ι := ι) (Y * representedScalarMatrixUnit (G := G) i j Z) =
      canonicalTrace (representedMatrix Y j i * representedMatrix Z 0 0) := by
  simp only [representedTrace, representedMatrix_mul, matrixTrace, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, representedScalarMatrixUnit_matrix]
  simp [mul_ite, ite_and]

/-- On bounded densities the completed amplification is exactly the original
entry formula `τ(Y[j,i] X[r,s])`. -/
theorem representedL1DensityAmplification_inclusion
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    representedL1DensityAmplification (G := G) (ι := ι) (κ := κ)
        (representedTraceDensityInclusion (G := G) (ι := ι) Y) X =
      representedL1EntryAmplification (G := G) Y X := by
  apply Matrix.ext
  intro u v
  rw [representedL1DensityAmplification_apply, representedTraceDensityInclusion_apply,
    representedTrace_matrixUnit_pairing, representedScalarEntry_matrix,
    representedL1EntryAmplification_apply]

theorem representedL1DensityAmplification_scalar_pairing
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) *
      representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f X u v * V v.1 v.2) =
      (representedTraceDensityScalarSandwich (G := G) V.transpose
          (fun i r => star (U i r)) f : matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) X :=
  representedL1DensityAmplificationLinear_scalar_pairing (G := G) (ι := ι) (κ := κ) f X U V

theorem representedL1DensitySandwich_eval_le_amplification
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖(representedTraceDensityScalarSandwich (G := G) A B f :
        matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) X‖ ≤
      ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f X‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  have h := matrix_coefficient_opNorm_bound (representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f X)
    (fun i r => star (B i r)) A.transpose
  rw [representedL1DensityAmplification_scalar_pairing (G := G) (ι := ι) (κ := κ)
    f X (fun i r => star (B i r)) A.transpose] at h
  simp only [star_star, Matrix.transpose_transpose, frobeniusSq_entrywiseStar,
    frobeniusSq_transpose] at h
  nlinarith [h]

theorem representedL1DensityAmplification_bound_of_tests
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
      ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B))
    (X : matrixActionRange (G := G) (ι := κ)) :
    ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f X‖ ≤ K * ‖X‖ := by
  apply matrix_opNorm_le_of_coefficient_bound _ _ (mul_nonneg hK (norm_nonneg X))
  intro U V
  rw [representedL1DensityAmplification_scalar_pairing]
  calc
    _ ≤ ‖representedTraceDensityScalarSandwich (G := G) V.transpose
          (fun i r => star (U i r)) f‖ * ‖X‖ :=
      representedTraceDensitySpace_eval_bound (G := G) (ι := κ) _ X
    _ ≤ (K * Real.sqrt (frobeniusSq V.transpose) *
        Real.sqrt (frobeniusSq (fun i r => star (U i r) : Matrix ι κ ℂ))) * ‖X‖ :=
      mul_le_mul_of_nonneg_right (h V.transpose (fun i r => star (U i r))) (norm_nonneg X)
    _ = _ := by rw [frobeniusSq_transpose, frobeniusSq_entrywiseStar]; ring

theorem representedL1DensitySandwich_bound_of_amplification
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f‖ ≤ K)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤
      K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  change ‖(representedTraceDensityScalarSandwich (G := G) A B f :
    matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ)‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  intro X
  have hX := (representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f).le_opNorm X
  calc
    _ ≤ ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f X‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
      representedL1DensitySandwich_eval_le_amplification (G := G) (ι := ι) (κ := κ) f X A B
    _ ≤ (K * ‖X‖) * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hX.trans (mul_le_mul_of_nonneg_right h (norm_nonneg X)))
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Exact operator-norm characterization for every closed density. -/
theorem representedL1DensityAmplification_norm_le_iff_tests
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f‖ ≤ K ↔
      ∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
        ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤
          K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  constructor
  · exact representedL1DensitySandwich_bound_of_amplification (G := G) (ι := ι) (κ := κ) f K hK
  · intro h
    exact ContinuousLinearMap.opNorm_le_bound _ hK
      (representedL1DensityAmplification_bound_of_tests (G := G) (ι := ι) (κ := κ) f K hK h)

end Parcet.GroupTrace
