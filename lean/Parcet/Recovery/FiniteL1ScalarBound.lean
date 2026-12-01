import Parcet.Recovery.FiniteL1MatrixEndpoint

/-! # A dimension-fixed bound for all finite L1 amplification tests -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators Matrix.L2OpNorm

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem scalarBlockLift_frobeniusSq (L : Matrix κ ι ℂ) :
    frobeniusSq (scalarBlockLift (A := A) L) = (Fintype.card A : ℝ) * frobeniusSq L := by
  simp [frobeniusSq, Fintype.sum_prod_type, scalarBlockLift_apply, apply_ite,
    nsmul_eq_mul]

omit [DecidableEq κ] in
theorem scalarBlockLift_opNorm_le_hilbertSchmidt (L : Matrix κ ι ℂ) :
    ‖scalarBlockLift (A := A) L‖ ≤
      Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (frobeniusSq L) := by
  have h := matrix_opNorm_le_sqrt_frobeniusSq (scalarBlockLift (A := A) L)
  rwa [scalarBlockLift_frobeniusSq, Real.sqrt_mul (Nat.cast_nonneg _)] at h

/-- Pullback along the genuine scalar block action gives a uniform, finite bound.
Its constant depends only on the fixed base A, never on the tested level κ. -/
theorem finiteL1ScalarSandwich_uniform_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) :
    ‖finiteTraceDensityFunctional (scalarBlockSandwich L R Y)‖ ≤
      ((Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖) *
        Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) := by
  have hK : 0 ≤ ((Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖) *
      Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound
    (finiteTraceDensityFunctional (scalarBlockSandwich L R Y)) hK ?_
  intro X
  rw [finiteTraceDensityFunctional_apply, scalarBlockSandwich_trace_transpose]
  have hn : ‖scalarBlockSandwich R L X‖ ≤
      (Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (frobeniusSq R)) * ‖X‖ *
        (Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (frobeniusSq L)) := by
    rw [scalarBlockSandwich_eq_lift_mul]
    calc
      _ ≤ (‖scalarBlockLift (A := A) R‖ * ‖X‖) * ‖scalarBlockLift (A := A) L‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg (scalarBlockLift (A := A) L)))
      _ ≤ _ := by
        apply mul_le_mul
          (mul_le_mul_of_nonneg_right (scalarBlockLift_opNorm_le_hilbertSchmidt R) (norm_nonneg X))
          (scalarBlockLift_opNorm_le_hilbertSchmidt L)
          (norm_nonneg (scalarBlockLift (A := A) L))
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg X)
  calc
    _ ≤ ‖finiteTraceDensityFunctional Y‖ * ‖scalarBlockSandwich R L X‖ :=
      (finiteTraceDensityFunctional Y).le_opNorm _
    _ ≤ ‖finiteTraceDensityFunctional Y‖ *
        ((Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (frobeniusSq R)) * ‖X‖ *
          (Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (frobeniusSq L))) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg (finiteTraceDensityFunctional Y))
    _ = (Real.sqrt (Fintype.card A : ℝ)) ^ 2 * ‖finiteTraceDensityFunctional Y‖ *
        Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖X‖ := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Every actual finite amplification has a common finite operator-norm bound. -/
theorem finiteL1Amplification_uniform_bound (Y : Matrix (A × ι) (A × ι) ℂ) :
    ‖finiteL1Amplification (κ := κ) Y‖ ≤
      (Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖ :=
  (finiteL1Amplification_norm_le_iff_tests Y
    ((Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg (finiteTraceDensityFunctional Y)))).mpr
      (finiteL1ScalarSandwich_uniform_bound Y)

end Parcet.Recovery
