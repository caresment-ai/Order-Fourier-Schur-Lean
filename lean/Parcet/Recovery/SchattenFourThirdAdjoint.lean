import Parcet.Recovery.SchattenFourThirdCompression

/-!
# Adjoint invariance and the column-Gram formula at four-thirds

Trace duality and the actual S4 adjoint isometry prove the finite S4/3
adjoint isometry. Consequently the fractional norm has both the row-Gram
and the usual column-Gram CFC formulas, including singular and empty cases.
-/

noncomputable section
namespace Parcet.Recovery

variable {A : Type*} [Fintype A]

theorem schattenFourTraceFunctional_conjTranspose_norm_le (Y : Matrix A A ℂ) :
    ‖schattenFourTraceFunctional Y.conjTranspose‖ ≤ ‖schattenFourTraceFunctional Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  let F := schattenFourSpaceLinearEquiv X
  let Z := (schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm F.conjTranspose
  have he : ‖schattenFourTraceFunctional Y.conjTranspose X‖ =
      ‖schattenFourTraceFunctional Y Z‖ := by
    change ‖Matrix.trace (F * Y.conjTranspose.conjTranspose)‖ =
      ‖Matrix.trace (F.conjTranspose * Y.conjTranspose)‖
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.conjTranspose_mul,
      Matrix.trace_conjTranspose, norm_star, Matrix.trace_mul_comm]
  rw [he]
  have h := (schattenFourTraceFunctional Y).le_opNorm Z
  change ‖schattenFourTraceFunctional Y Z‖ ≤
    ‖schattenFourTraceFunctional Y‖ * schattenFour F.conjTranspose at h
  rw [schattenFour_conjTranspose] at h
  exact h

theorem schattenFourTraceFunctional_conjTranspose_norm (Y : Matrix A A ℂ) :
    ‖schattenFourTraceFunctional Y.conjTranspose‖ = ‖schattenFourTraceFunctional Y‖ := by
  apply le_antisymm (schattenFourTraceFunctional_conjTranspose_norm_le Y)
  simpa only [Matrix.conjTranspose_conjTranspose] using
    schattenFourTraceFunctional_conjTranspose_norm_le Y.conjTranspose

section FractionalFormula

variable [DecidableEq A]

@[simp] theorem schattenFourThird_conjTranspose (Y : Matrix A A ℂ) :
    schattenFourThird Y.conjTranspose = schattenFourThird Y := by
  rw [← schattenFourTraceFunctional_norm, ← schattenFourTraceFunctional_norm]
  exact schattenFourTraceFunctional_conjTranspose_norm Y

open Parcet.GroupTrace
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance fourThirdAdjointSpectralOrder : PartialOrder (Matrix A A ℂ) :=
  CStarAlgebra.spectralOrder _
local instance fourThirdAdjointStarOrderedRing : StarOrderedRing (Matrix A A ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- The exact usual column-Gram formula for every finite matrix. -/
theorem schattenFourThird_eq_column_rpow (Y : Matrix A A ℂ) :
    schattenFourThird Y =
      (Matrix.trace (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ))
        (Y.conjTranspose * Y))).re ^ (3 / 4 : ℝ) := by
  rw [← schattenFourThird_conjTranspose Y, schattenFourThird_eq_rpow,
    schattenFourThirdMoment_eq_cfc, Matrix.conjTranspose_conjTranspose]

theorem schattenFourThirdSpace_norm_column_cfc (X : SchattenFourThirdSpace A) :
    ‖X‖ = (Matrix.trace (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ))
      ((schattenFourThirdSpaceLinearEquiv X).conjTranspose *
        schattenFourThirdSpaceLinearEquiv X))).re ^ (3 / 4 : ℝ) := by
  rw [schattenFourThirdSpace_norm_formula, schattenFourThird_eq_column_rpow]

end FractionalFormula
end Parcet.Recovery
