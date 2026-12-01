import Parcet.Recovery.FiniteL1MatrixEndpoint
import Parcet.Recovery.ScalarPartialTraceAnalytic
import Parcet.Analysis.MatrixTraceCongruence

/-! # Finite rectangular trace tests from the actual two quadratic marginals -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

local instance finiteRectangularTraceOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance finiteRectangularTraceStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

theorem matrix_rectangular_trace_bound {n m : Type*} [Fintype n] [Fintype m]
    (P : Matrix n m ℂ) (Q : Matrix m n ℂ) :
    ‖Matrix.trace (P * Q)‖ ≤ Real.sqrt (frobeniusSq P) * Real.sqrt (frobeniusSq Q) := by
  have hP : (∑ p : n × m, ‖P p.1 p.2‖ ^ 2) = frobeniusSq P := by
    simp only [Fintype.sum_prod_type, Complex.sq_norm, frobeniusSq]
  have hQ : (∑ p : n × m, ‖Q p.2 p.1‖ ^ 2) = frobeniusSq Q := by
    simp only [Fintype.sum_prod_type, Complex.sq_norm, frobeniusSq]
    exact Finset.sum_comm
  calc
    _ = ‖∑ p : n × m, P p.1 p.2 * Q p.2 p.1‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ ∑ p : n × m, ‖P p.1 p.2‖ * ‖Q p.2 p.1‖ := by
      simpa only [norm_mul] using
        norm_sum_le Finset.univ (fun p : n × m => P p.1 p.2 * Q p.2 p.1)
    _ ≤ _ := by
      simpa only [hP, hQ] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun p : n × m => ‖P p.1 p.2‖) (fun p : n × m => ‖Q p.2 p.1‖)

theorem matrix_rectangular_two_factor_trace_bound {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    (P : Matrix n m ℂ) (Q : Matrix m n ℂ) (Y : Matrix n n ℂ) :
    ‖Matrix.trace (P * Q * Y)‖ ≤
      (Real.sqrt (frobeniusSq P) * Real.sqrt (frobeniusSq Q)) * ‖Y‖ := by
  rw [Matrix.mul_assoc]
  calc
    _ ≤ Real.sqrt (frobeniusSq P) * Real.sqrt (frobeniusSq (Q * Y)) :=
      matrix_rectangular_trace_bound P (Q * Y)
    _ ≤ Real.sqrt (frobeniusSq P) * Real.sqrt (frobeniusSq Q * ‖Y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (frobeniusSq_mul_le_opNorm_right Q Y)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (frobeniusSq_nonneg Q), Real.sqrt_sq (norm_nonneg Y), mul_assoc]

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem finiteTraceFunctional_rectangular_two_factor_bound
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (P Q : Matrix (A × ι) (A × ι) ℂ) :
    ‖finiteTraceDensityFunctional (scalarBlockSandwich L R (P * Q))‖ ≤
      Real.sqrt (Matrix.trace (L * scalarPartialTrace (P * star P) * L.conjTranspose)).re *
        Real.sqrt (Matrix.trace (R.conjTranspose * scalarPartialTrace (star Q * Q) * R)).re := by
  have hp : frobeniusSq (scalarBlockLift (A := A) L * P) =
      (Matrix.trace (L * scalarPartialTrace (P * star P) * L.conjTranspose)).re := by
    rw [frobeniusSq_eq_trace, Matrix.conjTranspose_mul, scalarBlockLift_conjTranspose]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P.conjTranspose, ← Matrix.mul_assoc,
      ← scalarPartialTrace_trace, scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul]
    simp only [Matrix.mul_assoc]
  have hq : frobeniusSq (Q * scalarBlockLift (A := A) R) =
      (Matrix.trace (R.conjTranspose * scalarPartialTrace (star Q * Q) * R)).re := by
    rw [← frobeniusSq_conjTranspose (Q * scalarBlockLift (A := A) R), frobeniusSq_eq_trace,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, scalarBlockLift_conjTranspose]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.conjTranspose Q, ← Matrix.mul_assoc,
      ← scalarPartialTrace_trace, scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul]
    simp only [Matrix.mul_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  intro Y
  rw [finiteTraceDensityFunctional_apply, scalarBlockSandwich_eq_lift_mul]
  have h := matrix_rectangular_two_factor_trace_bound
    (scalarBlockLift (A := A) L * P) (Q * scalarBlockLift (A := A) R) Y
  rw [hp, hq] at h
  simpa only [Matrix.mul_assoc] using h

theorem finiteTraceFunctional_rectangular_bound_of_marginals
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (P Q : Matrix (A × ι) (A × ι) ℂ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : scalarPartialTrace (P * star P) ≤ (p : ℂ) • 1)
    (hQ : scalarPartialTrace (star Q * Q) ≤ (q : ℂ) • 1) :
    ‖finiteTraceDensityFunctional (scalarBlockSandwich L R (P * Q))‖ ≤
      (Real.sqrt p * Real.sqrt q) * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) := by
  have hPt := matrix_trace_congruence_le_scalar (scalarPartialTrace (P * star P)) L p hP
  have hQt := matrix_trace_congruence_le_scalar (scalarPartialTrace (star Q * Q)) R.conjTranspose q hQ
  rw [frobeniusSq_conjTranspose, Matrix.conjTranspose_conjTranspose] at hQt
  calc
    _ ≤ _ := finiteTraceFunctional_rectangular_two_factor_bound L R P Q
    _ ≤ Real.sqrt (p * frobeniusSq L) * Real.sqrt (q * frobeniusSq R) :=
      mul_le_mul (Real.sqrt_le_sqrt hPt) (Real.sqrt_le_sqrt hQt)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hp, Real.sqrt_mul hq]; ring

end Parcet.Recovery
