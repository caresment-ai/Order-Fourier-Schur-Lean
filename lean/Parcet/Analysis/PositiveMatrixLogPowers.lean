import Parcet.Analysis.HolomorphicSource
import Parcet.GroupTrace.ConcreteCutInterpolation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Logarithmic powers of actual positive definite complex matrices

These identities use the Euclidean operator norm and the same finite
matrix C-star algebra as the tracial interpolation modules. Positive
definiteness gives nonnegative spectrum and invertibility, hence strictly
positive real spectrum. The CFC logarithm exponentiates to the matrix.

Negative powers are proved by uniqueness of a two-sided inverse using
the actual matrix inverse. No division-ring exponential identity is used.
All finite index types, including the empty type, are admitted.
-/

noncomputable section

namespace Parcet.Analysis

open Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance positiveMatrixLogPowersSpectralOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance positiveMatrixLogPowersStarOrderedRing : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- Algebraic positive semidefiniteness gives positivity in the actual C-star order. -/
theorem positiveMatrix_nonneg {a : Matrix ι ι ℂ} (ha : a.PosSemidef) : 0 ≤ a := by
  have h := star_mul_self_nonneg ha.sqrt
  simpa only [Matrix.star_eq_conjTranspose, ha.posSemidef_sqrt.isHermitian.eq,
    ha.sqrt_mul_self] using h

omit [DecidableEq ι] in
/-- The Hermitian condition is exactly self-adjointness on this matrix carrier. -/
theorem positiveMatrix_selfAdjoint {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    IsSelfAdjoint a := ha.isHermitian.eq

/-- Every real spectral value of a positive definite matrix is strictly positive. -/
theorem positiveMatrix_real_spectrum_pos {a : Matrix ι ι ℂ} (ha : a.PosDef)
    (x : ℝ) (hx : x ∈ spectrum ℝ a) : 0 < x := by
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (positiveMatrix_nonneg ha.posSemidef) hx
  have hz : (0 : ℝ) ∉ spectrum ℝ a := (spectrum.zero_not_mem_iff ℝ).mpr ha.isUnit
  have hne : x ≠ 0 := by
    intro h
    exact hz (h ▸ hx)
  exact lt_of_le_of_ne hx0 (Ne.symm hne)

/-- The real CFC logarithm is self-adjoint on the actual finite matrix algebra. -/
theorem finiteMatrixLog_selfAdjoint (a : Matrix ι ι ℂ) : IsSelfAdjoint (CFC.log a) :=
  IsSelfAdjoint.log (a := a)

/-- Positivity and invertibility discharge the logarithmic spectral domain. -/
theorem positiveMatrix_exp_log {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    NormedSpace.exp ℂ (CFC.log a) = a :=
  complex_exp_cfc_log a (positiveMatrix_selfAdjoint ha) (positiveMatrix_real_spectrum_pos ha)

/-- Positive integral logarithmic powers agree with actual matrix powers. -/
theorem positiveMatrix_exp_nat_log {a : Matrix ι ι ℂ} (ha : a.PosDef) (n : ℕ) :
    NormedSpace.exp ℂ ((n : ℂ) • CFC.log a) = a ^ n := by
  rw [Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, positiveMatrix_exp_log ha]

/-- The explicit negative exponential is the actual nonsingular matrix inverse. -/
theorem positiveMatrix_exp_neg_nat_log {a : Matrix ι ι ℂ} (ha : a.PosDef) (n : ℕ) :
    NormedSpace.exp ℂ ((-(n : ℂ)) • CFC.log a) = (a ^ n)⁻¹ := by
  have he : NormedSpace.exp ℂ ((n : ℂ) • CFC.log a) = a ^ n :=
    positiveMatrix_exp_nat_log ha n
  have hleft : NormedSpace.exp ℂ (-((n : ℂ) • CFC.log a)) * a ^ n = 1 := by
    rw [← he, ← NormedSpace.exp_add_of_commute
      (Commute.refl ((n : ℂ) • CFC.log a)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  have hright : a ^ n * (a ^ n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (a ^ n)
      ((Matrix.isUnit_iff_isUnit_det (a ^ n)).mp (ha.isUnit.pow n))
  rw [neg_smul]
  exact left_inv_eq_right_inv hleft hright

/-- The quarter-center inverse logarithmic weight is the actual matrix inverse. -/
theorem positiveMatrix_exp_neg_log {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    NormedSpace.exp ℂ (-CFC.log a) = a⁻¹ := by
  simpa only [Nat.cast_one, neg_one_smul, pow_one] using positiveMatrix_exp_neg_nat_log ha 1

/-- The positive trace-boundary weight is the fourth matrix power. -/
theorem positiveMatrix_exp_four_log {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    NormedSpace.exp ℂ ((4 : ℂ) • CFC.log a) = a ^ (4 : ℕ) :=
  positiveMatrix_exp_nat_log ha 4

/-- The negative trace-boundary weight is the inverse of the fourth matrix power. -/
theorem positiveMatrix_exp_neg_four_log {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    NormedSpace.exp ℂ ((-4 : ℂ) • CFC.log a) = (a ^ (4 : ℕ))⁻¹ :=
  positiveMatrix_exp_neg_nat_log ha 4

end Parcet.Analysis
