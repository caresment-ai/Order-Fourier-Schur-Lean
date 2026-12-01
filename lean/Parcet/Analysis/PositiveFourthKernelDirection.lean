import Parcet.Analysis.PositiveFourthSphere

/-!
# A rank-one direction at a singular positive matrix

A positive matrix which is not positive definite has a unit kernel
vector. Its actual rank-one projection is positive, has trace one, and
annihilates the matrix on both sides. The fourth power of the resulting
perturbation is therefore an exact polynomial, with no spectral limits.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace
open scoped Matrix Matrix.L2OpNorm ComplexOrder InnerProductSpace

variable {ι : Type*} [Fintype ι]

def unitVectorProjection (u : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (fun i => u i) (fun j => star (u j))

omit [Fintype ι] in
@[simp] theorem unitVectorProjection_apply (u : EuclideanSpace ℂ ι) (i j : ι) :
    unitVectorProjection u i j = u i * star (u j) := rfl

theorem unitVectorProjection_posSemidef (u : EuclideanSpace ℂ ι) :
    (unitVectorProjection u).PosSemidef := by
  let U : Matrix ι Unit ℂ := fun i _ => u i
  have h : unitVectorProjection u = U * U.conjTranspose := by
    apply Matrix.ext
    intro i j
    simp only [unitVectorProjection_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_unique, U]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose U

theorem unitVectorProjection_trace (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
    Matrix.trace (unitVectorProjection u) = 1 := by
  have h : (∑ i, star (u i) * u i) = (1 : ℂ) := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply', hu, RCLike.ofReal_one, one_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
  simpa only [Matrix.trace, Matrix.diag_apply, unitVectorProjection_apply, mul_comm] using h

theorem unitVectorProjection_mul_self (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
    unitVectorProjection u * unitVectorProjection u = unitVectorProjection u := by
  have h : (∑ i, star (u i) * u i) = (1 : ℂ) := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply', hu, RCLike.ofReal_one, one_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, unitVectorProjection_apply]
  calc
    _ = u i * (∑ k, star (u k) * u k) * star (u j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [h, mul_one]

theorem matrix_mul_unitVectorProjection_eq_zero
    (C : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι)
    (hu : C *ᵥ (fun i => u i) = 0) : C * unitVectorProjection u = 0 := by
  apply Matrix.ext
  intro i j
  calc
    _ = (C *ᵥ (fun k => u k)) i * star (u j) := by
      simp only [Matrix.mul_apply, unitVectorProjection_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hu]; simp only [Pi.zero_apply, zero_mul, Matrix.zero_apply]

theorem exists_unit_kernel_vector_of_not_posDef
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hn : ¬C.PosDef) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ C *ᵥ (fun i => u i) = 0 := by
  have hex : ∃ x : ι → ℂ, x ≠ 0 ∧ C *ᵥ x = 0 := by
    by_contra h
    push_neg at h
    apply hn
    refine ⟨hC.isHermitian, fun x hx => ?_⟩
    apply lt_of_le_of_ne (hC.2 x)
    intro hz
    exact h x hx ((hC.dotProduct_mulVec_zero_iff x).mp hz.symm)
  obtain ⟨x, hx, hk⟩ := hex
  let v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm x
  have hv : v ≠ 0 := by
    intro h
    apply hx
    exact congrArg (EuclideanSpace.equiv ι ℂ) h
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : EuclideanSpace ℂ ι := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  refine ⟨u, ?_, ?_⟩
  · change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hnv]
  · change C *ᵥ (((‖v‖⁻¹ : ℝ) : ℂ) • x) = 0
    rw [Matrix.mulVec_smul, hk, smul_zero]

/-- Every singular positive matrix has a positive trace-one projection
orthogonal to it on both sides. -/
theorem exists_positive_kernel_projection
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hn : ¬C.PosDef) :
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ P * P = P ∧ Matrix.trace P = 1 ∧
      C * P = 0 ∧ P * C = 0 := by
  obtain ⟨u, hu, hk⟩ := exists_unit_kernel_vector_of_not_posDef hC hn
  let P := unitVectorProjection u
  have hP : P.PosSemidef := unitVectorProjection_posSemidef u
  have hCP : C * P = 0 := matrix_mul_unitVectorProjection_eq_zero C u hk
  have hPC : P * C = 0 := by
    have h := congrArg Matrix.conjTranspose hCP
    simpa only [Matrix.conjTranspose_mul, hC.isHermitian.eq, hP.isHermitian.eq,
      Matrix.conjTranspose_zero] using h
  exact ⟨P, hP, unitVectorProjection_mul_self u hu,
    unitVectorProjection_trace u hu, hCP, hPC⟩

variable [DecidableEq ι]

/-- Orthogonality removes every mixed term in every positive power. -/
theorem kernelProjection_add_pow (C P : Matrix ι ι ℂ)
    (hCP : C * P = 0) (hPC : P * C = 0) (hP : P * P = P) (z : ℂ) (n : ℕ) :
    (C + z • P) ^ (n + 1) = C ^ (n + 1) + z ^ (n + 1) • P := by
  have hpow (k : ℕ) : C ^ (k + 1) * P = 0 := by
    rw [pow_succ, mul_assoc, hCP, mul_zero]
  induction n with
  | zero => simp only [zero_add, pow_one]
  | succ n ih =>
      rw [pow_succ, ih]
      simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, hpow,
        hPC, hP, smul_zero, zero_add, add_zero, smul_smul, ← pow_succ, ← pow_succ']

theorem kernelProjection_trace_fourth (C P : Matrix ι ι ℂ)
    (hCP : C * P = 0) (hPC : P * C = 0) (hP : P * P = P)
    (htr : Matrix.trace P = 1) (t : ℝ) :
    (Matrix.trace ((C + (t : ℂ) • P) ^ 4)).re = (Matrix.trace (C ^ 4)).re + t ^ 4 := by
  rw [kernelProjection_add_pow C P hCP hPC hP (t : ℂ) 3,
    Matrix.trace_add, Matrix.trace_smul, htr, smul_eq_mul, mul_one, Complex.add_re]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

end Parcet.Analysis
