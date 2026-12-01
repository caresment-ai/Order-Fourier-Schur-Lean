import Parcet.Recovery.BlockAbsoluteTrace

/-!
# Unitary invariance of the actual matrix absolute trace

The argument uses CFC square-root uniqueness, positivity of conjugation,
and the literal cyclic matrix trace. The matrix whose absolute trace is
taken is arbitrary. In particular no positivity or invertibility of it
is required when removing the imaginary boundary phases.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance absoluteTraceUnitarySpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance absoluteTraceUnitaryStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Square-root naturality under an actual unitary conjugation.
Only the coisometry identity used in the proof is required. -/
theorem matrix_cfcSqrt_coisometry_conjugation (U X : Matrix n n ℂ)
    (hU : U * U.conjTranspose = 1) (hX : 0 ≤ X) :
    CFC.sqrt (U.conjTranspose * X * U) =
      U.conjTranspose * CFC.sqrt X * U := by
  apply CFC.sqrt_unique
  · calc
      (U.conjTranspose * CFC.sqrt X * U) * (U.conjTranspose * CFC.sqrt X * U) =
          U.conjTranspose * CFC.sqrt X * (U * U.conjTranspose) * CFC.sqrt X * U := by
        simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (CFC.sqrt X * CFC.sqrt X) * U := by
        rw [hU]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U.conjTranspose * X * U := by rw [CFC.sqrt_mul_sqrt_self X hX]
  · exact conjugate_nonneg CFC.sqrt_nonneg U

theorem finiteMatrixAbsoluteTrace_mul_left_isometry (U Z : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) :
    finiteMatrixAbsoluteTrace (U * Z) = finiteMatrixAbsoluteTrace Z := by
  have hGram : (U * Z).conjTranspose * (U * Z) = Z.conjTranspose * Z := by
    rw [Matrix.conjTranspose_mul]
    calc
      Z.conjTranspose * U.conjTranspose * (U * Z) =
          Z.conjTranspose * (U.conjTranspose * U) * Z := by simp only [Matrix.mul_assoc]
      _ = Z.conjTranspose * Z := by rw [hU, Matrix.mul_one]
  unfold finiteMatrixAbsoluteTrace
  rw [hGram]

theorem finiteMatrixAbsoluteTrace_mul_right_coisometry (Z U : Matrix n n ℂ)
    (hU : U * U.conjTranspose = 1) :
    finiteMatrixAbsoluteTrace (Z * U) = finiteMatrixAbsoluteTrace Z := by
  have hGram : (Z * U).conjTranspose * (Z * U) =
      U.conjTranspose * (Z.conjTranspose * Z) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  unfold finiteMatrixAbsoluteTrace
  rw [hGram, matrix_cfcSqrt_coisometry_conjugation U (Z.conjTranspose * Z)
    hU (star_mul_self_nonneg Z)]
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- Left and right unitary phases leave the absolute trace unchanged. -/
theorem finiteMatrixAbsoluteTrace_isometry_sandwich (U Z V : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) (hV : V * V.conjTranspose = 1) :
    finiteMatrixAbsoluteTrace (U * Z * V) = finiteMatrixAbsoluteTrace Z := by
  rw [finiteMatrixAbsoluteTrace_mul_right_coisometry (U * Z) V hV,
    finiteMatrixAbsoluteTrace_mul_left_isometry U Z hU]

/-- Independent imaginary phases in each diagonal block are also harmless. -/
theorem finiteMatrixAbsoluteTrace_fromBlocks_isometry_sandwich
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (U₁ Z₁ V₁ : Matrix i i ℂ) (U₂ Z₂ V₂ : Matrix j j ℂ)
    (hU₁ : U₁.conjTranspose * U₁ = 1) (hV₁ : V₁ * V₁.conjTranspose = 1)
    (hU₂ : U₂.conjTranspose * U₂ = 1) (hV₂ : V₂ * V₂.conjTranspose = 1) :
    finiteMatrixAbsoluteTrace (Matrix.fromBlocks (U₁ * Z₁ * V₁) 0 0 (U₂ * Z₂ * V₂)) =
      finiteMatrixAbsoluteTrace (Matrix.fromBlocks Z₁ 0 0 Z₂) := by
  rw [finiteMatrixAbsoluteTrace_fromBlocks, finiteMatrixAbsoluteTrace_fromBlocks,
    finiteMatrixAbsoluteTrace_isometry_sandwich U₁ Z₁ V₁ hU₁ hV₁,
    finiteMatrixAbsoluteTrace_isometry_sandwich U₂ Z₂ V₂ hU₂ hV₂]

end Parcet.Recovery
