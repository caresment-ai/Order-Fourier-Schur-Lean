import Parcet.GroupTrace.TracialInverseQuarterMoments

/-!
# The zero-regularization inverse-family cost from actual marginal order

Positive fixed scalar weights cancel their eighth powers exactly. The
actual positive row and column marginal matrices therefore have norms
at most the scalar optimizer value. This is an operator-order argument,
including the zero finite matrix algebra.
-/

noncomputable section

namespace Parcet.Analysis

 theorem norm_le_of_nonneg_le_complex_scalar {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (X : A) {r : ℝ} (hr : 0 ≤ r)
    (hX : 0 ≤ X) (h : X ≤ (r : ℂ) • 1) : ‖X‖ ≤ r := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap X hr hX).mpr
  rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul ℂ r (1 : A)]
  exact h

end Parcet.Analysis

namespace Parcet.GroupTrace
open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

local instance inverseQuarterZeroRangeCStar :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance inverseQuarterZeroRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance inverseQuarterZeroRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _
local instance inverseQuarterZeroScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance inverseQuarterZeroScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

theorem representedPartialTrace_selfAdjoint_square_nonneg
    (U : matrixActionRange (G := G) (ι := ι)) (hU : IsSelfAdjoint U) :
    0 ≤ representedScalarPartialTrace (G := G) (ι := ι) (U ^ 2) :=
  positiveMatrix_nonneg (representedScalarPartialTrace_posSemidef_of_nonneg (U ^ 2) (hU.sq_nonneg))

theorem representedInverseRowMoment_zero_nonneg (a : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ representedInverseRowMoment a U 0 := by
  rw [representedInverseRowMoment_zero]
  have hU : IsSelfAdjoint (U * star U) := by
    simp only [IsSelfAdjoint, star_mul, star_star]
  have h := conjugate_nonneg
    (representedPartialTrace_selfAdjoint_square_nonneg (U * star U) hU)
    (star (scaledExpFamily (CFC.log a) (-4) 1))
  simpa only [star_star] using h

theorem representedInverseColMoment_zero_nonneg (b : Matrix ι ι ℂ)
    (U : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ representedInverseColMoment b U 0 := by
  rw [representedInverseColMoment_zero]
  have hU : IsSelfAdjoint (star U * U) := by
    simp only [IsSelfAdjoint, star_mul, star_star]
  exact conjugate_nonneg
    (representedPartialTrace_selfAdjoint_square_nonneg (star U * U) hU)
    (scaledExpFamily (CFC.log b) (-4) 1)

theorem representedInverseRowMoment_zero_norm_le {a : Matrix ι ι ℂ} (ha : a.PosDef)
    (U : matrixActionRange (G := G) (ι := ι)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hU : representedScalarPartialTrace (G := G) (ι := ι) ((U * star U) ^ 2) ≤ (lam : ℂ) • a ^ 8) :
    ‖representedInverseRowMoment a U 0‖ ≤ lam := by
  apply norm_le_of_nonneg_le_complex_scalar _ hlam (representedInverseRowMoment_zero_nonneg a U)
  rw [representedInverseRowMoment_zero]
  have h := conjugate_le_conjugate hU (star (scaledExpFamily (CFC.log a) (-4) 1))
  simpa only [star_star, mul_smul_comm, smul_mul_assoc,
    positiveMatrix_scaledExp_cancel_eighth_rowGram ha 1 (by simp)] using h

theorem representedInverseColMoment_zero_norm_le {b : Matrix ι ι ℂ} (hb : b.PosDef)
    (U : matrixActionRange (G := G) (ι := ι)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hU : representedScalarPartialTrace (G := G) (ι := ι) ((star U * U) ^ 2) ≤ (lam : ℂ) • b ^ 8) :
    ‖representedInverseColMoment b U 0‖ ≤ lam := by
  apply norm_le_of_nonneg_le_complex_scalar _ hlam (representedInverseColMoment_zero_nonneg b U)
  rw [representedInverseColMoment_zero]
  have h := conjugate_le_conjugate hU (scaledExpFamily (CFC.log b) (-4) 1)
  simpa only [mul_smul_comm, smul_mul_assoc,
    positiveMatrix_scaledExp_cancel_eighth_colGram hb 1 (by simp)] using h

theorem representedInverseQuarterCost_zero_le {a b : Matrix ι ι ℂ}
    (ha : a.PosDef) (hb : b.PosDef) (U : matrixActionRange (G := G) (ι := ι))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hUrow : representedScalarPartialTrace (G := G) (ι := ι) ((U * star U) ^ 2) ≤ (lam : ℂ) • a ^ 8)
    (hUcol : representedScalarPartialTrace (G := G) (ι := ι) ((star U * U) ^ 2) ≤ (lam : ℂ) • b ^ 8) :
    representedInverseQuarterCost a b U 0 ≤ lam := by
  simp only [representedInverseQuarterCost, add_zero]
  calc
    _ ≤ Real.sqrt lam * Real.sqrt lam :=
      mul_le_mul
        (Real.sqrt_le_sqrt (representedInverseRowMoment_zero_norm_le ha U hlam hUrow))
        (Real.sqrt_le_sqrt (representedInverseColMoment_zero_norm_le hb U hlam hUcol))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = lam := Real.mul_self_sqrt hlam

end Parcet.GroupTrace
