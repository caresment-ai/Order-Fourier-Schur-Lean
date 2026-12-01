import Parcet.Analysis.PositiveSquareRoot
import Parcet.Analysis.MatrixTraceCongruence
import Parcet.Recovery.SchattenSandwichPositiveTests

/-!
# Regularized finite state weights for matrix dual norming

Adding a positive scalar identity gives an actual invertible positive
square root. Its inverse normalizes the two state quadratic forms with
constant one. The reconstruction cost tends to one for trace-one states,
without using a singular inverse or a representation theorem for states.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance ruanWeightOrder {j : Type*} [Fintype j] [DecidableEq j] :
    PartialOrder (Matrix j j ℂ) := CStarAlgebra.spectralOrder _
local instance ruanWeightStarOrder {j : Type*} [Fintype j] [DecidableEq j] :
    StarOrderedRing (Matrix j j ℂ) := CStarAlgebra.spectralOrderedRing _

omit [Fintype κ] [DecidableEq κ] in
theorem finiteRuan_inverse_congruence_le_one (P H : Matrix ι ι ℂ)
    (hH : H.PosDef) (hPH : P ≤ H * H) : H⁻¹ * P * H⁻¹ ≤ 1 := by
  have hi := conjugate_le_conjugate hPH H⁻¹
  have hleft : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  have hright : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  change H⁻¹.conjTranspose * P * H⁻¹ ≤ H⁻¹.conjTranspose * (H * H) * H⁻¹ at hi
  rw [hH.inv.isHermitian.eq, ← Matrix.mul_assoc, hleft, Matrix.one_mul, hright] at hi
  exact hi

/-- The normalized left state quadratic form is bounded by the exact Hilbert--Schmidt square. -/
theorem finiteRuan_left_trace_inverse_bound (P H : Matrix ι ι ℂ)
    (hH : H.PosDef) (hPH : P ≤ H * H) (B : Matrix ι κ ℂ) :
    (Matrix.trace (P * ((H⁻¹ * B) * (H⁻¹ * B).conjTranspose))).re ≤ frobeniusSq B := by
  have h := matrix_trace_congruence_le_scalar (H⁻¹ * P * H⁻¹) B.conjTranspose 1
    (by simpa only [Complex.ofReal_one, one_smul] using finiteRuan_inverse_congruence_le_one P H hH hPH)
  simp only [Matrix.conjTranspose_conjTranspose, one_mul, frobeniusSq_conjTranspose] at h
  have heq : Matrix.trace (P * ((H⁻¹ * B) * (H⁻¹ * B).conjTranspose)) =
      Matrix.trace (B.conjTranspose * (H⁻¹ * P * H⁻¹) * B) := by
    rw [Matrix.conjTranspose_mul, hH.inv.isHermitian.eq]
    calc
      _ = Matrix.trace ((P * H⁻¹ * B) * (B.conjTranspose * H⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B.conjTranspose * H⁻¹) * (P * H⁻¹ * B)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [heq]
  exact h

/-- The right state quadratic form has the same exact normalization. -/
theorem finiteRuan_right_trace_inverse_bound (P H : Matrix ι ι ℂ)
    (hH : H.PosDef) (hPH : P ≤ H * H) (B : Matrix κ ι ℂ) :
    (Matrix.trace (P * ((B * H⁻¹).conjTranspose * (B * H⁻¹)))).re ≤ frobeniusSq B := by
  have h := finiteRuan_left_trace_inverse_bound P H hH hPH B.conjTranspose
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.inv.isHermitian.eq, frobeniusSq_conjTranspose, Matrix.mul_assoc] using h

omit [Fintype κ] [DecidableEq κ] in
/-- Positive roots exist for every regularized state, even when the state is singular. -/
theorem finiteRuan_exists_regularized_root (P : Matrix ι ι ℂ) (hP : P.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Matrix ι ι ℂ, H.PosDef ∧ H * H = P + (ε : ℂ) • 1 ∧ P ≤ H * H := by
  have hp := matrix_posDef_add_real_smul_one P hP ε hε
  let H := hp.posSemidef.sqrt
  have hH : H.PosDef := posSemidef_sqrt_posDef hp.posSemidef hp
  have hHH : H * H = P + (ε : ℂ) • 1 := hp.posSemidef.sqrt_mul_self
  refine ⟨H, hH, hHH, ?_⟩
  rw [hHH]
  exact le_add_of_nonneg_right (positiveMatrix_nonneg (matrix_posDef_real_smul_one ε hε).posSemidef)

omit [Fintype κ] [DecidableEq κ] in
theorem finiteRuan_regularized_root_frobenius (P H : Matrix ι ι ℂ)
    (hH : H.PosDef) (htr : (Matrix.trace P).re = 1) (ε : ℝ)
    (hHH : H * H = P + (ε : ℂ) • 1) :
    frobeniusSq H = 1 + ε * (Fintype.card ι : ℝ) := by
  rw [frobeniusSq_eq_trace, hH.isHermitian.eq, hHH, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one]
  simp [htr]

end Parcet.Recovery
