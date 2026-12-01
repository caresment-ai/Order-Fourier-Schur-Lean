import Parcet.Analysis.TracialPolynomialDerivative
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Actual positive tangent paths for fourth-sphere optimization

For positive definite C and a Hermitian direction H, the path Z(t)* C Z(t),
where Z(t)=I+(t/2) C⁻¹H, is positive for every real t and has derivative H
at zero. This avoids any unproved openness assertion for a positive cone
inside the full complex matrix space.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

/-- The real continuous trace on the actual finite matrix algebra. -/
def fourthTangentRealTraceCLM : Matrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((finiteMatrixTraceCLM (σ := ι)).restrictScalars ℝ)

omit [DecidableEq ι] in
@[simp] theorem fourthTangentRealTraceCLM_apply (C : Matrix ι ι ℂ) :
    fourthTangentRealTraceCLM C = (Matrix.trace C).re := rfl

omit [DecidableEq ι] in
theorem fourthTangentRealTraceCLM_cyclic (C D : Matrix ι ι ℂ) :
    fourthTangentRealTraceCLM (C * D) = fourthTangentRealTraceCLM (D * C) := by
  exact congrArg Complex.re (Matrix.trace_mul_comm C D)

/-- A concrete congruence factor whose first variation gives an arbitrary Hermitian direction. -/
def positiveFourthTangentFactor (C H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  1 + (t / 2) • (C⁻¹ * H)

/-- The unnormalized path stays positive for all real t. -/
def positiveFourthTangentRaw (C H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  star (positiveFourthTangentFactor C H t) * C * positiveFourthTangentFactor C H t

@[simp] theorem positiveFourthTangentFactor_zero (C H : Matrix ι ι ℂ) :
    positiveFourthTangentFactor C H 0 = 1 := by
  simp only [positiveFourthTangentFactor, zero_div, zero_smul, add_zero]

@[simp] theorem positiveFourthTangentRaw_zero (C H : Matrix ι ι ℂ) :
    positiveFourthTangentRaw C H 0 = C := by
  simp only [positiveFourthTangentRaw, positiveFourthTangentFactor_zero, star_one,
    one_mul, mul_one]

theorem positiveFourthTangentRaw_posSemidef
    (C H : Matrix ι ι ℂ) (hC : C.PosSemidef) (t : ℝ) :
    (positiveFourthTangentRaw C H t).PosSemidef := by
  simpa only [positiveFourthTangentRaw, Matrix.star_eq_conjTranspose] using
    hC.conjTranspose_mul_mul_same (positiveFourthTangentFactor C H t)

theorem positiveFourthTangentFactor_hasDerivAt (C H : Matrix ι ι ℂ) :
    HasDerivAt (positiveFourthTangentFactor C H) ((1 / 2 : ℝ) • (C⁻¹ * H)) 0 := by
  simpa only [positiveFourthTangentFactor] using
    (((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const (C⁻¹ * H)).const_add (1 : Matrix ι ι ℂ)

/-- The congruence path realizes every Hermitian direction exactly. -/
theorem positiveFourthTangentRaw_hasDerivAt
    (C H : Matrix ι ι ℂ) (hC : C.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (positiveFourthTangentRaw C H) H 0 := by
  let Q : Matrix ι ι ℂ := (1 / 2 : ℝ) • (C⁻¹ * H)
  have hf : HasDerivAt (positiveFourthTangentFactor C H) Q 0 :=
    positiveFourthTangentFactor_hasDerivAt C H
  have hinv : star (C⁻¹) = C⁻¹ := hC.inv.isHermitian.eq
  have hHs : star H = H := hH.eq
  have hd : star Q * C + C * Q = H := by
    dsimp only [Q]
    simp only [star_smul, star_trivial, star_mul, hHs, hinv,
      smul_mul_assoc, mul_smul_comm]
    rw [Matrix.nonsing_inv_mul_cancel_right C H ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit),
      Matrix.mul_nonsing_inv_cancel_left C H ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit),
      ← add_smul]
    norm_num
  have hfs : HasDerivAt (fun t => star (positiveFourthTangentFactor C H t)) (star Q) 0 :=
    by simpa using hf.hasFDerivAt.star.hasDerivAt
  have hr := (hfs.mul_const C).mul hf
  simpa only [positiveFourthTangentRaw, positiveFourthTangentFactor_zero, star_one,
    one_mul, mul_one, hd] using hr

/-- The unnormalized fourth trace has the exact noncommutative directional derivative. -/
theorem positiveFourthTangentRaw_trace_hasDerivAt
    (C H : Matrix ι ι ℂ) (hC : C.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (fun t => (Matrix.trace ((positiveFourthTangentRaw C H t) ^ 4)).re)
      (4 * (Matrix.trace (C ^ 3 * H)).re) 0 := by
  simpa only [fourthTangentRealTraceCLM_apply, positiveFourthTangentRaw_zero] using
    trace_fourth_hasDerivAt (fourthTangentRealTraceCLM (ι := ι))
      fourthTangentRealTraceCLM_cyclic (positiveFourthTangentRaw_hasDerivAt C H hC hH)

end Parcet.Analysis
