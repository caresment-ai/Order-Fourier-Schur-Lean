import Parcet.Analysis.PositiveMatrixBoundaryGrams
import Parcet.Analysis.QuarterMomentClosure
import Parcet.Recovery.PinchedSchattenWeights

/-!
# Exact Hilbert--Schmidt costs of the analytic scalar weights

The right-boundary exponential weights have Hilbert--Schmidt norm
equal to the fourth power of their actual S8 norm. Taking the fourth
root of the product gives exactly the two S8 sandwich costs.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

theorem positiveMatrix_scaledExp_frobeniusSq
    {a : Matrix ι ι ℂ} (ha : a.PosDef) (z : ℂ) (hz : z.re = 1) :
    frobeniusSq (scaledExpFamily (CFC.log a) 4 z) = schattenEight a ^ 8 := by
  rw [frobeniusSq_eq_trace]
  change (Matrix.trace (scaledExpFamily (CFC.log a) 4 z *
    star (scaledExpFamily (CFC.log a) 4 z))).re = _
  rw [positiveMatrix_scaledExp_rowGram ha z hz]
  exact (schattenEight_pow_eight_of_isHermitian a ha.isHermitian).symm

theorem positiveMatrix_scaledExp_hilbertSchmidt
    {a : Matrix ι ι ℂ} (ha : a.PosDef) (z : ℂ) (hz : z.re = 1) :
    Real.sqrt (frobeniusSq (scaledExpFamily (CFC.log a) 4 z)) = schattenEight a ^ 4 := by
  rw [positiveMatrix_scaledExp_frobeniusSq ha z hz,
    show (8 : ℕ) = 4 * 2 from rfl, pow_mul, Real.sqrt_sq (pow_nonneg (schattenEight_nonneg a) 4)]

omit [Fintype ι] [DecidableEq ι] in
theorem fourth_power_product_quarter_rpow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 4 * b ^ 4) ^ (1 / 4 : ℝ) = a * b := by
  rw [quarter_rpow_eq_fourth_root _ (mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 4))]
  have he : a ^ 4 * b ^ 4 = ((a * b) ^ 2) ^ 2 := by ring
  rw [he, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (mul_nonneg ha hb)]

end Parcet.Analysis
