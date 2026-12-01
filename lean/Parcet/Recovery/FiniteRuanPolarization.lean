import Parcet.Recovery.FiniteRuanStateTests
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# From additive matrix state domination to multiplicative domination

Real rescaling gives a nonnegative quadratic polynomial. Its discriminant
bounds the real part, a complex phase gives the absolute value, and
homogeneity removes the unit-ball restriction. Singular state weights and
zero matrices are included.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] [Fintype ι] in
theorem scalarBlockSandwich_smul_matrix (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
    (c : ℂ) (X : Matrix (A × κ) (A × κ) ℂ) :
    scalarBlockSandwich a b (c • X) = c • scalarBlockSandwich a b X := by
  ext u v
  simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype A] [Fintype ι] in
@[simp] theorem scalarBlockSandwich_zero_matrix (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ) :
    scalarBlockSandwich a b (0 : Matrix (A × κ) (A × κ) ℂ) = 0 := by
  ext u v
  simp [scalarBlockSandwich]

private theorem real_le_sqrt_mul_sqrt_of_quadratic (s t z : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ∀ r : ℝ, 2 * r * z ≤ r * r * s + t) :
    z ≤ Real.sqrt s * Real.sqrt t := by
  have hd := discrim_le_zero (a := s) (b := -(2 * z)) (c := t) (fun r => by
    have hr := h r
    nlinarith)
  dsimp only [discrim] at hd
  have hsq : (Real.sqrt s * Real.sqrt t) ^ 2 = s * t := by
    rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt ht]
  have hp := mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg t)
  nlinarith

theorem finiteRuan_additive_real_bound
    (F : Matrix (A × ι) (A × ι) ℂ →ₗ[ℂ] ℂ) (P Q : Matrix ι ι ℂ)
    (hdom : ∀ (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
      (X : Matrix (A × κ) (A × κ) ℂ), schattenFourSandwichNorm X ≤ 1 →
      2 * (F (scalarBlockSandwich a b X)).re ≤
        (Matrix.trace (P * (a * a.conjTranspose))).re +
          (Matrix.trace (Q * (b.conjTranspose * b))).re)
    (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
    (X : Matrix (A × κ) (A × κ) ℂ) (hX : schattenFourSandwichNorm X ≤ 1) :
    (F (scalarBlockSandwich a b X)).re ≤
      Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
        Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re := by
  have hP : 0 ≤ (Matrix.trace (P * (a * a.conjTranspose))).re := by
    simpa only [scalarBlockSandwich_zero_matrix, map_zero, Complex.zero_re, mul_zero,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero,
      add_zero] using hdom a 0 0 (by simp)
  have hQ : 0 ≤ (Matrix.trace (Q * (b.conjTranspose * b))).re := by
    simpa only [scalarBlockSandwich_zero_matrix, map_zero, Complex.zero_re, mul_zero,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero,
      zero_add] using hdom 0 b 0 (by simp)
  apply real_le_sqrt_mul_sqrt_of_quadratic _ _ _ hP hQ
  intro r
  have hr := hdom ((r : ℂ) • a) b X hX
  have hw : scalarBlockSandwich ((r : ℂ) • a) b X =
      (r : ℂ) • scalarBlockSandwich a b X := by
    simpa only [one_smul, mul_one] using scalarBlockSandwich_smul_weights (r : ℂ) 1 a b X
  have hg : ((r : ℂ) • a) * ((r : ℂ) • a).conjTranspose =
      ((r : ℂ) * (r : ℂ)) • (a * a.conjTranspose) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hw, hg] at hr
  simpa only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, Complex.mul_im, add_zero, mul_assoc] using hr

theorem finiteRuan_additive_norm_bound
    (F : Matrix (A × ι) (A × ι) ℂ →ₗ[ℂ] ℂ) (P Q : Matrix ι ι ℂ)
    (hdom : ∀ (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
      (X : Matrix (A × κ) (A × κ) ℂ), schattenFourSandwichNorm X ≤ 1 →
      2 * (F (scalarBlockSandwich a b X)).re ≤
        (Matrix.trace (P * (a * a.conjTranspose))).re +
          (Matrix.trace (Q * (b.conjTranspose * b))).re)
    (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
    (X : Matrix (A × κ) (A × κ) ℂ) (hX : schattenFourSandwichNorm X ≤ 1) :
    ‖F (scalarBlockSandwich a b X)‖ ≤
      Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
        Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re := by
  let z := F (scalarBlockSandwich a b X)
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let c : ℂ := (‖z‖ : ℂ) / z
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  have hcx : schattenFourSandwichNorm (c • X) ≤ 1 := by
    simpa only [schattenFourSandwichNorm_smul, hc, one_mul] using hX
  have hh := finiteRuan_additive_real_bound F P Q hdom a b (c • X) hcx
  rw [scalarBlockSandwich_smul_matrix, map_smul, smul_eq_mul] at hh
  change (c * z).re ≤ _ at hh
  simpa only [c, div_mul_cancel₀ _ hz, Complex.ofReal_re] using hh

theorem finiteRuan_multiplicative_of_additive
    (F : Matrix (A × ι) (A × ι) ℂ →ₗ[ℂ] ℂ) (P Q : Matrix ι ι ℂ)
    (hdom : ∀ (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
      (X : Matrix (A × κ) (A × κ) ℂ), schattenFourSandwichNorm X ≤ 1 →
      2 * (F (scalarBlockSandwich a b X)).re ≤
        (Matrix.trace (P * (a * a.conjTranspose))).re +
          (Matrix.trace (Q * (b.conjTranspose * b))).re)
    (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
    (X : Matrix (A × κ) (A × κ) ℂ) :
    ‖F (scalarBlockSandwich a b X)‖ ≤
      Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
        schattenFourSandwichNorm X *
          Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re := by
  by_cases hzero : schattenFourSandwichNorm X = 0
  · have hX := (schattenFourSandwichNorm_eq_zero_iff X).mp hzero
    simp [hX]
  have hpos : 0 < schattenFourSandwichNorm X :=
    lt_of_le_of_ne (schattenFourSandwichNorm_nonneg X) (Ne.symm hzero)
  let c : ℂ := ((schattenFourSandwichNorm X)⁻¹ : ℝ)
  have hc : ‖c‖ = (schattenFourSandwichNorm X)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hunit : schattenFourSandwichNorm (c • X) ≤ 1 := by
    rw [schattenFourSandwichNorm_smul, hc, inv_mul_cancel₀ hzero]
  have hh := finiteRuan_additive_norm_bound F P Q hdom a b (c • X) hunit
  rw [scalarBlockSandwich_smul_matrix, map_smul, norm_smul, hc] at hh
  have hscaled := mul_le_mul_of_nonneg_left hh hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hzero, one_mul] at hscaled
  convert hscaled using 1
  ring

end Parcet.Recovery
