import Parcet.Recovery.FiniteInverseQuarterMoments

noncomputable section

namespace Parcet.Recovery
open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

local instance inverseQuarterZeroRangeCStar :
    CStarAlgebra (Matrix (A × ι) (A × ι) ℂ) := inferInstance
local instance inverseQuarterZeroRangeOrder :
    PartialOrder (Matrix (A × ι) (A × ι) ℂ) := CStarAlgebra.spectralOrder _
local instance inverseQuarterZeroRangeStarOrder :
    StarOrderedRing (Matrix (A × ι) (A × ι) ℂ) := CStarAlgebra.spectralOrderedRing _
local instance inverseQuarterZeroScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance inverseQuarterZeroScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

theorem finitePartialTrace_selfAdjoint_square_nonneg
    (U : Matrix (A × ι) (A × ι) ℂ) (hU : IsSelfAdjoint U) :
    0 ≤ scalarPartialTrace (A := A) (U ^ 2) :=
  scalarPartialTrace_spectral_nonneg hU.sq_nonneg

theorem finiteInverseRowMoment_zero_nonneg (a : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    0 ≤ finiteInverseRowMoment a U 0 := by
  rw [finiteInverseRowMoment_zero]
  have hU : IsSelfAdjoint (U * star U) := by
    simp only [IsSelfAdjoint, star_mul, star_star]
  have h := conjugate_nonneg
    (finitePartialTrace_selfAdjoint_square_nonneg (U * star U) hU)
    (star (scaledExpFamily (CFC.log a) (-4) 1))
  simpa only [star_star] using h

theorem finiteInverseColMoment_zero_nonneg (b : Matrix ι ι ℂ)
    (U : Matrix (A × ι) (A × ι) ℂ) :
    0 ≤ finiteInverseColMoment b U 0 := by
  rw [finiteInverseColMoment_zero]
  have hU : IsSelfAdjoint (star U * U) := by
    simp only [IsSelfAdjoint, star_mul, star_star]
  exact conjugate_nonneg
    (finitePartialTrace_selfAdjoint_square_nonneg (star U * U) hU)
    (scaledExpFamily (CFC.log b) (-4) 1)

theorem finiteInverseRowMoment_zero_norm_le {a : Matrix ι ι ℂ} (ha : a.PosDef)
    (U : Matrix (A × ι) (A × ι) ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hU : scalarPartialTrace (A := A) ((U * star U) ^ 2) ≤ (lam : ℂ) • a ^ 8) :
    ‖finiteInverseRowMoment a U 0‖ ≤ lam := by
  apply norm_le_of_nonneg_le_complex_scalar _ hlam (finiteInverseRowMoment_zero_nonneg a U)
  rw [finiteInverseRowMoment_zero]
  have h := conjugate_le_conjugate hU (star (scaledExpFamily (CFC.log a) (-4) 1))
  simpa only [star_star, mul_smul_comm, smul_mul_assoc,
    positiveMatrix_scaledExp_cancel_eighth_rowGram ha 1 (by simp)] using h

theorem finiteInverseColMoment_zero_norm_le {b : Matrix ι ι ℂ} (hb : b.PosDef)
    (U : Matrix (A × ι) (A × ι) ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hU : scalarPartialTrace (A := A) ((star U * U) ^ 2) ≤ (lam : ℂ) • b ^ 8) :
    ‖finiteInverseColMoment b U 0‖ ≤ lam := by
  apply norm_le_of_nonneg_le_complex_scalar _ hlam (finiteInverseColMoment_zero_nonneg b U)
  rw [finiteInverseColMoment_zero]
  have h := conjugate_le_conjugate hU (scaledExpFamily (CFC.log b) (-4) 1)
  simpa only [mul_smul_comm, smul_mul_assoc,
    positiveMatrix_scaledExp_cancel_eighth_colGram hb 1 (by simp)] using h

theorem finiteInverseQuarterCost_zero_le {a b : Matrix ι ι ℂ}
    (ha : a.PosDef) (hb : b.PosDef) (U : Matrix (A × ι) (A × ι) ℂ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hUrow : scalarPartialTrace (A := A) ((U * star U) ^ 2) ≤ (lam : ℂ) • a ^ 8)
    (hUcol : scalarPartialTrace (A := A) ((star U * U) ^ 2) ≤ (lam : ℂ) • b ^ 8) :
    finiteInverseQuarterCost a b U 0 ≤ lam := by
  simp only [finiteInverseQuarterCost, add_zero]
  calc
    _ ≤ Real.sqrt lam * Real.sqrt lam :=
      mul_le_mul
        (Real.sqrt_le_sqrt (finiteInverseRowMoment_zero_norm_le ha U hlam hUrow))
        (Real.sqrt_le_sqrt (finiteInverseColMoment_zero_norm_le hb U hlam hUcol))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = lam := Real.mul_self_sqrt hlam

end Parcet.Recovery
