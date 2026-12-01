import Parcet.Recovery.FiniteFourthRegularizedStationarity

/-!
# Actual row and column margins from scalar stationary gradients

For X = a Y b with Hermitian scalar weights a²=C and b²=D, the
partial trace of the fourth row moment is exactly a K_C a, and the
column moment is b K_D b. Congruence of the stationary inequalities
therefore yields the eighth-power margins required by interpolation.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

attribute [local instance] finiteFourthObjectiveOrder finiteFourthObjectiveStarOrder
  finiteFourthObjectiveSemigroup finiteFourthObjectiveNonUnitalSemiring
  finiteFourthObjectiveMonoid finiteFourthObjectiveStarMul

/-- The actual scalar sandwich has the expected adjoint for Hermitian scalar weights. -/
theorem finiteFourthSandwich_star
    (Y : Matrix (A × ι) (A × ι) ℂ) (a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) :
    star (scalarBlockSandwich (A := A) a b Y) = scalarBlockSandwich (A := A) b a (star Y) := by
  simp only [scalarBlockSandwich_eq_lift_mul, star_mul, Matrix.star_eq_conjTranspose, scalarBlockLift_conjTranspose,
    ha.eq, hb.eq, Matrix.mul_assoc]

private theorem finiteFourthSandwich_row_operator_eq
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D) :
    (scalarBlockSandwich (A := A) a b Y * star (scalarBlockSandwich (A := A) a b Y)) ^ 2 =
      scalarBlockLift (A := A) a *
        ((Y * scalarBlockLift (A := A) D * star Y) * scalarBlockLift (A := A) C *
          (Y * scalarBlockLift (A := A) D * star Y)) * scalarBlockLift (A := A) a := by
  rw [← ha2, ← hb2]
  simp only [scalarBlockSandwich_eq_lift_mul, scalarBlockLift_mul, pow_two,
    star_mul, Matrix.star_eq_conjTranspose, scalarBlockLift_conjTranspose, ha.eq,
    hb.eq, Matrix.mul_assoc]

/-- The fourth row margin is exactly the congruence of the actual left gradient. -/
theorem finiteFourthSandwich_row_margin_eq
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D) :
    scalarPartialTrace
        ((scalarBlockSandwich (A := A) a b Y * star (scalarBlockSandwich (A := A) a b Y)) ^ 2) =
      a * finiteFourthLeftGradient Y C D * a := by
  rw [finiteFourthSandwich_row_operator_eq Y C D a b ha hb ha2 hb2]
  rw [scalarPartialTrace_mul_lift, scalarPartialTrace_lift_mul]
  rfl

/-- The fourth column margin is the adjoint-swapped actual right gradient. -/
theorem finiteFourthSandwich_column_margin_eq
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D a b : Matrix ι ι ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D) :
    scalarPartialTrace
        ((star (scalarBlockSandwich (A := A) a b Y) * scalarBlockSandwich (A := A) a b Y) ^ 2) =
      b * finiteFourthRightGradient Y C D * b := by
  have he := finiteFourthSandwich_row_margin_eq (star Y) D C b a hb ha hb2 ha2
  rw [← finiteFourthSandwich_star Y a b ha hb] at he
  simpa only [star_star, finiteFourthRightGradient] using he

private theorem finite_fourth_sqrt_congruence_eighth
    (a C : Matrix ι ι ℂ) (ha2 : a * a = C) : a * C ^ 3 * a = a ^ 8 := by
  rw [← ha2]
  simp only [pow_succ, pow_zero, mul_one, one_mul, Matrix.mul_assoc]

/-- Gradient bounds imply both literal eighth-power partial-trace margins. -/
theorem finiteFourthSandwich_margins_le
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D a b : Matrix ι ι ℂ) (lam : ℝ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (ha2 : a * a = C) (hb2 : b * b = D)
    (hL : finiteFourthLeftGradient Y C D ≤ lam • C ^ 3)
    (hR : finiteFourthRightGradient Y C D ≤ lam • D ^ 3) :
    (scalarPartialTrace
        ((scalarBlockSandwich (A := A) a b Y * star (scalarBlockSandwich (A := A) a b Y)) ^ 2) ≤
      lam • a ^ 8) ∧
    (scalarPartialTrace
        ((star (scalarBlockSandwich (A := A) a b Y) * scalarBlockSandwich (A := A) a b Y) ^ 2) ≤
      lam • b ^ 8) := by
  constructor
  · rw [finiteFourthSandwich_row_margin_eq Y C D a b ha hb ha2 hb2]
    calc
      a * finiteFourthLeftGradient Y C D * a ≤ a * (lam • C ^ 3) * a :=
        ha.isSelfAdjoint.conjugate_le_conjugate hL
      _ = lam • a ^ 8 := by
        rw [mul_smul_comm, smul_mul_assoc, finite_fourth_sqrt_congruence_eighth a C ha2]
  · rw [finiteFourthSandwich_column_margin_eq Y C D a b ha hb ha2 hb2]
    calc
      b * finiteFourthRightGradient Y C D * b ≤ b * (lam • D ^ 3) * b :=
        hb.isSelfAdjoint.conjugate_le_conjugate hR
      _ = lam • b ^ 8 := by
        rw [mul_smul_comm, smul_mul_assoc, finite_fourth_sqrt_congruence_eighth b D hb2]

end Parcet.Recovery
