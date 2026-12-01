import Parcet.Recovery.SchattenFourThirdAdjoint
import Parcet.Recovery.SchattenEight
import Parcet.Analysis.NonnegativeRealCfcPowers
import Parcet.Analysis.PositiveMatrixLogPowers

/-!
# The concrete Schatten-eight-thirds weight and its Holder estimate

The weight is the square root of the already proved S4/3 norm of the
column Gram. The CFC formula below identifies it with the true 8/3 trace
root, and the multiplication estimate S8/3 times S8 into S2 follows from
the genuine S4/3--S4 trace duality. No matrix dual norm is assumed here.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped ComplexOrder

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- The true eight-thirds weight, defined from the proved four-thirds Gram norm. -/
def schattenEightThird [DecidableEq κ] (X : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (schattenFourThird (X.conjTranspose * X))

theorem schattenEightThird_nonneg [DecidableEq κ] (X : Matrix ι κ ℂ) :
    0 ≤ schattenEightThird X := Real.sqrt_nonneg _

theorem schattenEightThird_sq [DecidableEq κ] (X : Matrix ι κ ℂ) :
    schattenEightThird X ^ 2 = schattenFourThird (X.conjTranspose * X) :=
  Real.sq_sqrt (schattenFourThird_nonneg _)

@[simp] theorem schattenEightThird_eq_zero_iff [DecidableEq κ] (X : Matrix ι κ ℂ) :
    schattenEightThird X = 0 ↔ X = 0 := by
  rw [schattenEightThird, Real.sqrt_eq_zero (schattenFourThird_nonneg _),
    schattenFourThird_eq_zero_iff, Matrix.conjTranspose_mul_self_eq_zero]

@[simp] theorem schattenEightThird_zero [DecidableEq κ] :
    schattenEightThird (0 : Matrix ι κ ℂ) = 0 :=
  (schattenEightThird_eq_zero_iff _).mpr rfl

@[simp] theorem schattenEightThird_smul [DecidableEq κ]
    (c : ℂ) (X : Matrix ι κ ℂ) :
    schattenEightThird (c • X) = ‖c‖ * schattenEightThird X := by
  simp only [schattenEightThird, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, schattenFourThird_smul,
    norm_mul, norm_star]
  rw [Real.sqrt_mul (mul_self_nonneg ‖c‖), Real.sqrt_mul_self (norm_nonneg c)]

/-- The trace Holder estimate used in the scalar-weight multiplication. -/
theorem matrix_trace_mul_le_fourThird_four [DecidableEq κ]
    (P Q : Matrix κ κ ℂ) :
    ‖Matrix.trace (P * Q)‖ ≤ schattenFourThird P * schattenFour Q := by
  have h := (schattenFourTraceFunctional P.conjTranspose).le_opNorm
    ((schattenFourSpaceLinearEquiv (ι := κ) (κ := κ)).symm Q)
  change ‖Matrix.trace (Q * P.conjTranspose.conjTranspose)‖ ≤
    ‖schattenFourTraceFunctional P.conjTranspose‖ * schattenFour Q at h
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm Q P,
    schattenFourTraceFunctional_norm, schattenFourThird_conjTranspose] using h

/-- Squared Hilbert--Schmidt Holder, for rectangular matrices. -/
theorem frobeniusSq_mul_le_eightThird_eight [DecidableEq κ]
    (X : Matrix ι κ ℂ) (Y : Matrix κ μ ℂ) :
    frobeniusSq (X * Y) ≤ schattenEightThird X ^ 2 * schattenEight Y ^ 2 := by
  have he : frobeniusSq (X * Y) =
      (Matrix.trace ((X.conjTranspose * X) * (Y * Y.conjTranspose))).re := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      frobeniusSq_mul_conjTranspose X Y.conjTranspose
  rw [he, schattenEightThird_sq, schattenEight_sq]
  exact (Complex.re_le_norm _).trans
    (matrix_trace_mul_le_fourThird_four (X.conjTranspose * X) (Y * Y.conjTranspose))

/-- Actual scalar Holder multiplication S8/3 times S8 into S2. -/
theorem sqrt_frobeniusSq_mul_le_eightThird_eight [DecidableEq κ]
    (X : Matrix ι κ ℂ) (Y : Matrix κ μ ℂ) :
    Real.sqrt (frobeniusSq (X * Y)) ≤ schattenEightThird X * schattenEight Y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (schattenEightThird_nonneg X) (schattenEight_nonneg Y), ?_⟩
  simpa only [mul_pow] using frobeniusSq_mul_le_eightThird_eight X Y

section FunctionalCalculus

open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

local instance eightThirdBasicSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance eightThirdBasicStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable [DecidableEq κ]

/-- On a positive matrix the four-thirds moment has power 4/3. -/
theorem schattenFourThirdMoment_nonneg_matrix (P : Matrix κ κ ℂ) (hP : 0 ≤ P) :
    schattenFourThirdMoment P =
      (Matrix.trace (cfc (fun x : ℝ => x ^ (4 / 3 : ℝ)) P)).re := by
  rw [schattenFourThirdMoment_eq_cfc,
    (show P.conjTranspose = P from (IsSelfAdjoint.of_nonneg hP).star_eq), ← pow_two,
    nonnegative_cfc_rpow_nat_pow P hP (by norm_num : 0 ≤ (2 / 3 : ℝ)) 2]
  norm_num

/-- The fractional column-Gram moment of the actual eight-thirds norm. -/
def schattenEightThirdMoment (X : Matrix ι κ ℂ) : ℝ :=
  (Matrix.trace (cfc (fun x : ℝ => x ^ (4 / 3 : ℝ))
    (X.conjTranspose * X))).re

theorem schattenEightThirdMoment_eq (X : Matrix ι κ ℂ) :
    schattenEightThirdMoment X = schattenFourThirdMoment (X.conjTranspose * X) := by
  symm
  exact schattenFourThirdMoment_nonneg_matrix _
    (positiveMatrix_nonneg (Matrix.posSemidef_conjTranspose_mul_self X))

theorem schattenEightThirdMoment_nonneg (X : Matrix ι κ ℂ) :
    0 ≤ schattenEightThirdMoment X := by
  rw [schattenEightThirdMoment_eq]
  exact schattenFourThirdMoment_nonneg _

/-- Exact fractional trace formula; singular matrices and empty indices are included. -/
theorem schattenEightThird_eq_cfc_rpow (X : Matrix ι κ ℂ) :
    schattenEightThird X = schattenEightThirdMoment X ^ (3 / 8 : ℝ) := by
  rw [schattenEightThird, schattenFourThird_eq_rpow,
    ← schattenEightThirdMoment_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (schattenEightThirdMoment_nonneg X)]
  norm_num

end FunctionalCalculus
end Parcet.Recovery
