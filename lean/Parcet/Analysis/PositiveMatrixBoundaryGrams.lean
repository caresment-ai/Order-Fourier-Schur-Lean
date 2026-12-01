import Parcet.Analysis.PositiveMatrixLogPowers
import Parcet.Analysis.ScaledExpGram

/-!
# Positive scalar weights at the trace boundary

The eighth moments of the scalar exponential weights are exact on the
whole vertical boundary, including its imaginary phases.
-/

noncomputable section

namespace Parcet.Analysis

open Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem positiveMatrix_scaledExp_rowGram {a : Matrix ι ι ℂ} (ha : a.PosDef)
    (z : ℂ) (hz : z.re = 1) :
    scaledExpFamily (CFC.log a) 4 z * star (scaledExpFamily (CFC.log a) 4 z) = a ^ 8 := by
  have h := scaledExpFamily_rowGram (CFC.log a) (finiteMatrixLog_selfAdjoint a) 4 z
  norm_num [hz] at h
  exact h.trans (positiveMatrix_exp_nat_log ha 8)

theorem positiveMatrix_scaledExp_colGram {a : Matrix ι ι ℂ} (ha : a.PosDef)
    (z : ℂ) (hz : z.re = 1) :
    star (scaledExpFamily (CFC.log a) 4 z) * scaledExpFamily (CFC.log a) 4 z = a ^ 8 := by
  have h := scaledExpFamily_colGram (CFC.log a) (finiteMatrixLog_selfAdjoint a) 4 z
  norm_num [hz] at h
  exact h.trans (positiveMatrix_exp_nat_log ha 8)

theorem positiveMatrix_scaledExp_cancel_eighth_rowGram
    {a : Matrix ι ι ℂ} (ha : a.PosDef) (z : ℂ) (hz : z.re = 1) :
    scaledExpFamily (CFC.log a) (-4) z * a ^ 8 *
        star (scaledExpFamily (CFC.log a) (-4) z) = 1 := by
  rw [← positiveMatrix_exp_nat_log ha 8]
  exact scaledExpFamily_cancel_eighth_rowGram _ (finiteMatrixLog_selfAdjoint a) z hz

theorem positiveMatrix_scaledExp_cancel_eighth_colGram
    {a : Matrix ι ι ℂ} (ha : a.PosDef) (z : ℂ) (hz : z.re = 1) :
    star (scaledExpFamily (CFC.log a) (-4) z) * a ^ 8 *
        scaledExpFamily (CFC.log a) (-4) z = 1 := by
  rw [← positiveMatrix_exp_nat_log ha 8]
  exact scaledExpFamily_cancel_eighth_colGram _ (finiteMatrixLog_selfAdjoint a) z hz

theorem positiveMatrix_relative_scaledExp_rowGram
    {a M : Matrix ι ι ℂ} (ha : a.PosDef) (hM : M.PosDef) (z : ℂ) (hz : z.re = 1) :
    (scaledExpFamily (CFC.log a) 4 z * scaledExpFamily (CFC.log M) (-4) z) * M ^ 8 *
      star (scaledExpFamily (CFC.log a) 4 z * scaledExpFamily (CFC.log M) (-4) z) =
        a ^ 8 := by
  calc
    _ = scaledExpFamily (CFC.log a) 4 z *
        (scaledExpFamily (CFC.log M) (-4) z * M ^ 8 *
          star (scaledExpFamily (CFC.log M) (-4) z)) *
        star (scaledExpFamily (CFC.log a) 4 z) := by simp only [star_mul, mul_assoc]
    _ = a ^ 8 := by
      rw [positiveMatrix_scaledExp_cancel_eighth_rowGram hM z hz, mul_one,
        positiveMatrix_scaledExp_rowGram ha z hz]

theorem positiveMatrix_relative_scaledExp_colGram
    {M b : Matrix ι ι ℂ} (hM : M.PosDef) (hb : b.PosDef) (z : ℂ) (hz : z.re = 1) :
    star (scaledExpFamily (CFC.log M) (-4) z * scaledExpFamily (CFC.log b) 4 z) * M ^ 8 *
      (scaledExpFamily (CFC.log M) (-4) z * scaledExpFamily (CFC.log b) 4 z) =
        b ^ 8 := by
  calc
    _ = star (scaledExpFamily (CFC.log b) 4 z) *
        (star (scaledExpFamily (CFC.log M) (-4) z) * M ^ 8 *
          scaledExpFamily (CFC.log M) (-4) z) * scaledExpFamily (CFC.log b) 4 z := by
      simp only [star_mul, mul_assoc]
    _ = b ^ 8 := by
      rw [positiveMatrix_scaledExp_cancel_eighth_colGram hM z hz, mul_one,
        positiveMatrix_scaledExp_colGram hb z hz]

end Parcet.Analysis
