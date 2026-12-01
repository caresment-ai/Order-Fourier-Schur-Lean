import Parcet.Recovery.ScalarPartialTraceAnalytic
import Parcet.GroupTrace.RepresentedCutMap
import Parcet.Analysis.PositiveOrderTrace

/-!
# Rectangular Hilbert--Schmidt tests of scalar operator order

A scalar matrix bounded above by `p` times the identity has every
rectangular trace congruence bounded by `p` times the exact squared
Hilbert--Schmidt norm. Empty row and column sets are included.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

local instance matrixTraceCongruenceOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance matrixTraceCongruenceStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

theorem selfAdjoint_le_complex_norm_smul_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {X : A} (hX : IsSelfAdjoint X) :
    X ≤ (‖X‖ : ℂ) • 1 := by
  have h := hX.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one,
    ← IsScalarTower.algebraMap_smul ℂ ‖X‖ (1 : A)] at h
  exact h

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem matrix_trace_congruence_le_scalar (L : Matrix n n ℂ) (A : Matrix m n ℂ)
    (p : ℝ) (hL : L ≤ (p : ℂ) • 1) :
    (Matrix.trace (A * L * A.conjTranspose)).re ≤ p * frobeniusSq A := by
  have hp := (matrix_posSemidef_of_spectral_nonneg (sub_nonneg.mpr hL)).mul_mul_conjTranspose_same A
  have horder : A * L * A.conjTranspose ≤ (p : ℂ) • (A * A.conjTranspose) := by
    apply sub_nonneg.mp
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one] using positiveMatrix_nonneg hp
  have ht := trace_re_monotone_of_starOrder
    (finiteMatrixTraceCLM (σ := m)).toLinearMap finiteMatrixTraceCLM_positive horder
  change (Matrix.trace (A * L * A.conjTranspose)).re ≤
    (Matrix.trace ((p : ℂ) • (A * A.conjTranspose))).re at ht
  simpa only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← frobeniusSq_eq_trace] using ht

theorem matrix_trace_congruence_le_norm (L : Matrix n n ℂ) (hL : IsSelfAdjoint L)
    (A : Matrix m n ℂ) :
    (Matrix.trace (A * L * A.conjTranspose)).re ≤ ‖L‖ * frobeniusSq A :=
  matrix_trace_congruence_le_scalar L A ‖L‖ (selfAdjoint_le_complex_norm_smul_one hL)

end Parcet.Analysis
