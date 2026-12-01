import Parcet.Recovery.SchattenFourSpace
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-!
# Finite Schatten-eight geometry

The square root of the Schatten-four norm of the row Gram is the
concrete Schatten-eight norm. Its triangle inequality follows from a
proved mixed-product estimate in Schatten four. This supplies scalar
weights needed in matrix-norm sandwich formulas, without asserting a
canonical operator-space identification.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem fourthMoment_rowGram_conjTranspose (X : Matrix ι κ ℂ) :
    fourthMoment (rowGram X.conjTranspose) = fourthMoment (rowGram X) := by
  simp only [fourthMoment_eq_trace, rowGram_conjTranspose]
  simp only [rowGram, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  symm
  simpa only [Matrix.mul_assoc] using congrArg Complex.re
    (Matrix.trace_mul_comm X
      (X.conjTranspose * X * X.conjTranspose * X * X.conjTranspose * X * X.conjTranspose))

theorem schattenFour_rowGram_conjTranspose (X : Matrix ι κ ℂ) :
    schattenFour (rowGram X.conjTranspose) = schattenFour (rowGram X) := by
  simp only [schattenFour, fourthMoment_rowGram_conjTranspose]

private theorem fourthMoment_mixed_trace (X : Matrix ι κ ℂ) (Y : Matrix μ κ ℂ) :
    fourthMoment (X * Y.conjTranspose) =
      (Matrix.trace (((X.conjTranspose * X) * (Y.conjTranspose * Y)) *
        ((X.conjTranspose * X) * (Y.conjTranspose * Y)))).re := by
  rw [fourthMoment_eq_trace]
  simp only [rowGram, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using congrArg Complex.re
    (Matrix.trace_mul_comm
      (X * Y.conjTranspose * Y * X.conjTranspose * X * Y.conjTranspose * Y)
      X.conjTranspose)

private theorem trace_square_re_le_frobeniusSq (Z : Matrix κ κ ℂ) :
    (Matrix.trace (Z * Z)).re ≤ frobeniusSq Z := by
  have h := trace_mul_conjTranspose_re_le Z Z.conjTranspose
  rw [Matrix.conjTranspose_conjTranspose, frobeniusSq_conjTranspose,
    Real.mul_self_sqrt (frobeniusSq_nonneg Z)] at h
  exact h

theorem fourthMoment_mixed_le_gram (X : Matrix ι κ ℂ) (Y : Matrix μ κ ℂ) :
    fourthMoment (X * Y.conjTranspose) ≤
      Real.sqrt (fourthMoment (rowGram X)) * Real.sqrt (fourthMoment (rowGram Y)) := by
  rw [fourthMoment_mixed_trace]
  have hm := frobeniusSq_mul_conjTranspose_le_fourthMoment
    (X.conjTranspose * X) (Y.conjTranspose * Y)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hm
  have h := (trace_square_re_le_frobeniusSq
    ((X.conjTranspose * X) * (Y.conjTranspose * Y))).trans hm
  have hX : X.conjTranspose * X = rowGram X.conjTranspose := by simp [rowGram]
  have hY : Y.conjTranspose * Y = rowGram Y.conjTranspose := by simp [rowGram]
  simpa only [hX, hY, fourthMoment_rowGram_conjTranspose] using h

/-- The actual eighth trace root, expressed via the already constructed S4 norm. -/
def schattenEight (X : Matrix ι κ ℂ) : ℝ := Real.sqrt (schattenFour (rowGram X))

theorem schattenEight_nonneg (X : Matrix ι κ ℂ) : 0 ≤ schattenEight X :=
  Real.sqrt_nonneg _

theorem schattenEight_sq (X : Matrix ι κ ℂ) :
    schattenEight X ^ 2 = schattenFour (rowGram X) :=
  Real.sq_sqrt (schattenFour_nonneg _)

theorem schattenEight_pow_eight (X : Matrix ι κ ℂ) :
    schattenEight X ^ 8 = fourthMoment (rowGram X) := by
  calc
    schattenEight X ^ 8 = (schattenEight X ^ 2) ^ 4 := by ring
    _ = fourthMoment (rowGram X) := by rw [schattenEight_sq, schattenFour_pow_four]

/-- Hölder multiplication S8 × S8 → S4 for rectangular matrices. -/
theorem schattenFour_mul_conjTranspose_le_eight (X : Matrix ι κ ℂ)
    (Y : Matrix μ κ ℂ) :
    schattenFour (X * Y.conjTranspose) ≤ schattenEight X * schattenEight Y := by
  have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (fourthMoment_mixed_le_gram X Y))
  simpa only [schattenFour, schattenEight, Real.sqrt_mul (Real.sqrt_nonneg _)] using h

@[simp] theorem schattenEight_conjTranspose (X : Matrix ι κ ℂ) :
    schattenEight X.conjTranspose = schattenEight X := by
  simp only [schattenEight, schattenFour_rowGram_conjTranspose]

theorem schattenFour_mul_le_eight (X : Matrix ι κ ℂ) (Y : Matrix κ μ ℂ) :
    schattenFour (X * Y) ≤ schattenEight X * schattenEight Y := by
  simpa only [Matrix.conjTranspose_conjTranspose, schattenEight_conjTranspose] using
    schattenFour_mul_conjTranspose_le_eight X Y.conjTranspose

@[simp] theorem schattenEight_eq_zero_iff (X : Matrix ι κ ℂ) :
    schattenEight X = 0 ↔ X = 0 := by
  rw [schattenEight, Real.sqrt_eq_zero (schattenFour_nonneg _), schattenFour_eq_zero_iff]
  constructor
  · intro h
    apply (fourthMoment_eq_zero_iff X).mp
    simp [fourthMoment, h]
  · intro h
    simp [h, rowGram]

@[simp] theorem schattenEight_zero : schattenEight (0 : Matrix ι κ ℂ) = 0 :=
  (schattenEight_eq_zero_iff _).mpr rfl

@[simp] theorem schattenEight_smul (c : ℂ) (X : Matrix ι κ ℂ) :
    schattenEight (c • X) = ‖c‖ * schattenEight X := by
  simp only [schattenEight, rowGram_smul, schattenFour_smul, norm_mul, norm_star]
  rw [Real.sqrt_mul (mul_self_nonneg ‖c‖), Real.sqrt_mul_self (norm_nonneg c)]

/-- Minkowski for the concrete Schatten-eight norm. -/
theorem schattenEight_add_le (X Y : Matrix ι κ ℂ) :
    schattenEight (X + Y) ≤ schattenEight X + schattenEight Y := by
  have hgram : rowGram (X + Y) =
      ((rowGram X + X * Y.conjTranspose) + Y * X.conjTranspose) + rowGram Y := by
    simp only [rowGram, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hsq : schattenEight (X + Y) ^ 2 ≤ (schattenEight X + schattenEight Y) ^ 2 := by
    rw [schattenEight_sq, hgram]
    calc
      schattenFour (((rowGram X + X * Y.conjTranspose) + Y * X.conjTranspose) + rowGram Y) ≤
          (schattenFour (rowGram X) + schattenFour (X * Y.conjTranspose) +
            schattenFour (Y * X.conjTranspose)) + schattenFour (rowGram Y) := by
        exact (schattenFour_add_le _ _).trans (add_le_add_right
          ((schattenFour_add_le _ _).trans (add_le_add_right (schattenFour_add_le _ _) _)) _)
      _ ≤ (schattenEight X ^ 2 + schattenEight X * schattenEight Y +
          schattenEight Y * schattenEight X) + schattenEight Y ^ 2 := by
        rw [← schattenEight_sq, ← schattenEight_sq]
        gcongr
        · exact schattenFour_mul_conjTranspose_le_eight X Y
        · exact schattenFour_mul_conjTranspose_le_eight Y X
      _ = (schattenEight X + schattenEight Y) ^ 2 := by ring
  exact (sq_le_sq₀ (schattenEight_nonneg _) (add_nonneg
    (schattenEight_nonneg _) (schattenEight_nonneg _))).mp hsq

/-- A distinct carrier with the concrete Schatten-eight norm. -/
abbrev SchattenEightSpace (ι : Type*) (κ : Type*) := WithLp 8 (Matrix ι κ ℂ)

instance schattenEightSpaceNorm : Norm (SchattenEightSpace ι κ) where
  norm X := schattenEight ((WithLp.equiv 8 (Matrix ι κ ℂ)) X)

private def schattenEightSpaceCore : NormedSpace.Core ℂ (SchattenEightSpace ι κ) where
  norm_nonneg X := schattenEight_nonneg _
  norm_smul c X := by
    change schattenEight (c • ((WithLp.equiv 8 (Matrix ι κ ℂ)) X)) = _
    exact schattenEight_smul c _
  norm_triangle X Y := by
    change schattenEight (((WithLp.equiv 8 (Matrix ι κ ℂ)) X) +
      ((WithLp.equiv 8 (Matrix ι κ ℂ)) Y)) ≤ _
    exact schattenEight_add_le _ _
  norm_eq_zero_iff X := by
    change schattenEight ((WithLp.equiv 8 (Matrix ι κ ℂ)) X) = 0 ↔
      ((WithLp.equiv 8 (Matrix ι κ ℂ)) X) = 0
    exact schattenEight_eq_zero_iff _

instance schattenEightSpaceNormedAddCommGroup : NormedAddCommGroup (SchattenEightSpace ι κ) :=
  NormedAddCommGroup.ofCore (schattenEightSpaceCore (ι := ι) (κ := κ))

instance schattenEightSpaceNormedSpace : NormedSpace ℂ (SchattenEightSpace ι κ) :=
  NormedSpace.ofCore (schattenEightSpaceCore (ι := ι) (κ := κ))

theorem schattenEightSpace_norm (X : SchattenEightSpace ι κ) :
    ‖X‖ = schattenEight ((WithLp.equiv 8 (Matrix ι κ ℂ)) X) := rfl

def schattenEightSpaceLinearEquiv : SchattenEightSpace ι κ ≃ₗ[ℂ] Matrix ι κ ℂ where
  toEquiv := WithLp.equiv 8 (Matrix ι κ ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem schattenEightSpace_ofMatrix_norm (X : Matrix ι κ ℂ) :
    ‖(schattenEightSpaceLinearEquiv (ι := ι) (κ := κ)).symm X‖ = schattenEight X := rfl

instance schattenEightSpaceFiniteDimensional : FiniteDimensional ℂ (SchattenEightSpace ι κ) :=
  FiniteDimensional.of_injective
    (schattenEightSpaceLinearEquiv (ι := ι) (κ := κ)).toLinearMap
    (schattenEightSpaceLinearEquiv (ι := ι) (κ := κ)).injective

theorem schattenEightSpace_complete : CompleteSpace (SchattenEightSpace ι κ) :=
  FiniteDimensional.complete ℂ (SchattenEightSpace ι κ)

/-- Algebraic multiplication on the distinct S8/S4 carriers. -/
def schattenEightMulLinear :
    SchattenEightSpace ι κ →ₗ[ℂ] SchattenEightSpace κ μ →ₗ[ℂ] SchattenFourSpace ι μ :=
  LinearMap.mk₂ ℂ
    (fun X Y => schattenFourSpaceLinearEquiv.symm
      (schattenEightSpaceLinearEquiv X * schattenEightSpaceLinearEquiv Y))
    (fun X₁ X₂ Y => by
      apply schattenFourSpaceLinearEquiv.injective
      exact Matrix.add_mul _ _ _)
    (fun c X Y => by
      apply schattenFourSpaceLinearEquiv.injective
      change (c • schattenEightSpaceLinearEquiv X) * schattenEightSpaceLinearEquiv Y =
        c • (schattenEightSpaceLinearEquiv X * schattenEightSpaceLinearEquiv Y)
      exact Matrix.smul_mul _ _ _)
    (fun X Y₁ Y₂ => by
      apply schattenFourSpaceLinearEquiv.injective
      exact Matrix.mul_add _ _ _)
    (fun c X Y => by
      apply schattenFourSpaceLinearEquiv.injective
      change schattenEightSpaceLinearEquiv X * (c • schattenEightSpaceLinearEquiv Y) =
        c • (schattenEightSpaceLinearEquiv X * schattenEightSpaceLinearEquiv Y)
      exact Matrix.mul_smul _ _ _)

theorem schattenEightMulLinear_bound (X : SchattenEightSpace ι κ)
    (Y : SchattenEightSpace κ μ) :
    ‖schattenEightMulLinear X Y‖ ≤ 1 * ‖X‖ * ‖Y‖ := by
  change schattenFour (schattenEightSpaceLinearEquiv X * schattenEightSpaceLinearEquiv Y) ≤ _
  simpa only [one_mul, schattenEightSpace_norm] using
    schattenFour_mul_le_eight (schattenEightSpaceLinearEquiv X) (schattenEightSpaceLinearEquiv Y)

/-- Continuous bilinear Hölder multiplication, with operator norm at most one. -/
def schattenEightMul :
    SchattenEightSpace ι κ →L[ℂ] SchattenEightSpace κ μ →L[ℂ] SchattenFourSpace ι μ :=
  schattenEightMulLinear.mkContinuous₂ 1 schattenEightMulLinear_bound

theorem schattenEightMul_opNorm_le :
    ‖schattenEightMul (ι := ι) (κ := κ) (μ := μ)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

@[simp] theorem schattenEightMul_apply (X : SchattenEightSpace ι κ)
    (Y : SchattenEightSpace κ μ) :
    schattenFourSpaceLinearEquiv (schattenEightMul X Y) =
      schattenEightSpaceLinearEquiv X * schattenEightSpaceLinearEquiv Y := rfl

end Parcet.Recovery
