import Parcet.GroupTrace.TracialFourthRegularizedStationarity

/-!
# Actual row and column margins from scalar stationary gradients

For X = a Y b with Hermitian scalar weights a²=C and b²=D, the
partial trace of the fourth row moment is exactly a K_C a, and the
column moment is b K_D b. Congruence of the stationary inequalities
therefore yields the eighth-power margins required by interpolation.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance fourthGradientMarginsRangeCStarAlgebra :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientMarginsRangeSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientMarginsRangeNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientMarginsRangeMonoid :
    Monoid (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientMarginsRangeStarMul :
    StarMul (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientMarginsScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance fourthGradientMarginsScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

omit [DecidableEq G] in
/-- The actual scalar sandwich has the expected adjoint for Hermitian scalar weights. -/
theorem representedFourthSandwich_star
    (Y : matrixActionRange (G := G) (ι := ι)) (a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) :
    star (representedScalarSandwich a b Y) = representedScalarSandwich b a (star Y) := by
  simp only [representedScalarSandwich_eq_mul, star_mul, ← representedScalarMatrix_star,
    ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq, mul_assoc]

omit [DecidableEq G] in
private theorem representedFourthSandwich_row_operator_eq
    (Y : matrixActionRange (G := G) (ι := ι)) (C D a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D) :
    (representedScalarSandwich a b Y * star (representedScalarSandwich a b Y)) ^ 2 =
      representedScalarMatrix (G := G) a *
        ((Y * representedScalarMatrix (G := G) D * star Y) * representedScalarMatrix (G := G) C *
          (Y * representedScalarMatrix (G := G) D * star Y)) * representedScalarMatrix (G := G) a := by
  rw [← ha2, ← hb2]
  simp only [representedScalarSandwich_eq_mul, representedScalarMatrix_mul, pow_two,
    star_mul, ← representedScalarMatrix_star, ha.isSelfAdjoint.star_eq,
    hb.isSelfAdjoint.star_eq, mul_assoc]

omit [DecidableEq G] in
/-- The fourth row margin is exactly the congruence of the actual left gradient. -/
theorem representedFourthSandwich_row_margin_eq
    (Y : matrixActionRange (G := G) (ι := ι)) (C D a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D) :
    representedScalarPartialTrace
        ((representedScalarSandwich a b Y * star (representedScalarSandwich a b Y)) ^ 2) =
      a * representedFourthLeftGradient Y C D * a := by
  rw [representedFourthSandwich_row_operator_eq Y C D a b ha hb ha2 hb2]
  exact representedScalarPartialTrace_scalar_mul_scalar a a
    ((Y * representedScalarMatrix (G := G) D * star Y) * representedScalarMatrix (G := G) C *
      (Y * representedScalarMatrix (G := G) D * star Y))

omit [DecidableEq G] in
/-- The fourth column margin is the adjoint-swapped actual right gradient. -/
theorem representedFourthSandwich_column_margin_eq
    (Y : matrixActionRange (G := G) (ι := ι)) (C D a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D) :
    representedScalarPartialTrace
        ((star (representedScalarSandwich a b Y) * representedScalarSandwich a b Y) ^ 2) =
      b * representedFourthRightGradient Y C D * b := by
  have he := representedFourthSandwich_row_margin_eq (star Y) D C b a hb ha hb2 ha2
  rw [← representedFourthSandwich_star Y a b ha hb] at he
  simpa only [star_star, representedFourthRightGradient] using he

private theorem fourth_sqrt_congruence_eighth
    (a C : Matrix ι ι ℂ) (ha2 : a * a = C) : a * C ^ 3 * a = a ^ 8 := by
  rw [← ha2]
  simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc]

omit [DecidableEq G] in
/-- Gradient bounds imply both literal eighth-power partial-trace margins. -/
theorem representedFourthSandwich_margins_le
    (Y : matrixActionRange (G := G) (ι := ι)) (C D a b : Matrix ι ι ℂ) (lam : ℝ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D)
    (hL : representedFourthLeftGradient Y C D ≤ lam • C ^ 3)
    (hR : representedFourthRightGradient Y C D ≤ lam • D ^ 3) :
    (representedScalarPartialTrace
        ((representedScalarSandwich a b Y * star (representedScalarSandwich a b Y)) ^ 2) ≤
      lam • a ^ 8) ∧
    (representedScalarPartialTrace
        ((star (representedScalarSandwich a b Y) * representedScalarSandwich a b Y) ^ 2) ≤
      lam • b ^ 8) := by
  constructor
  · rw [representedFourthSandwich_row_margin_eq Y C D a b ha hb ha2 hb2]
    calc
      a * representedFourthLeftGradient Y C D * a ≤ a * (lam • C ^ 3) * a :=
        ha.isSelfAdjoint.conjugate_le_conjugate hL
      _ = lam • a ^ 8 := by
        rw [mul_smul_comm, smul_mul_assoc, fourth_sqrt_congruence_eighth a C ha2]
  · rw [representedFourthSandwich_column_margin_eq Y C D a b ha hb ha2 hb2]
    calc
      b * representedFourthRightGradient Y C D * b ≤ b * (lam • D ^ 3) * b :=
        hb.isSelfAdjoint.conjugate_le_conjugate hR
      _ = lam • b ^ 8 := by
        rw [mul_smul_comm, smul_mul_assoc, fourth_sqrt_congruence_eighth b D hb2]

end Parcet.GroupTrace
