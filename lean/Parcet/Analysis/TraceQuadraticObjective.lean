import Parcet.Analysis.DualNormingWitness

/-!
# Positive quadratic trace objectives

The polynomial Re τ((CP)²) is nonnegative and order monotone on the
positive cone, separately quadratic under real scalar multiplication,
and continuous for a continuous trace. Every assertion uses actual
positivity and cyclicity of the trace; no interpolation norm is assumed.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Real trace of the square of a product, as an actual polynomial. -/
def traceSquareProduct (τ : A →ₗ[ℂ] ℂ) (C P : A) : ℝ :=
  (τ ((C * P) ^ 2)).re

theorem trace_positive_product_re_nonneg
    (τ : A →ₗ[ℂ] ℂ) (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (C P : A) (hC : 0 ≤ C) (hP : 0 ≤ P) : 0 ≤ (τ (C * P)).re := by
  let R := CFC.sqrt P
  have hR : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := P))).star_eq
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP
  have hconj : 0 ≤ R * C * R := by
    simpa only [hR] using conjugate_nonneg hC R
  have hn : 0 ≤ (τ (R * C * R)).re := by
    simpa only [map_zero, Complex.zero_re] using
      trace_re_monotone_of_starOrder τ hpos hconj
  have he : τ (R * C * R) = τ (C * P) := by
    calc
      _ = τ (R * (R * C)) := htr (R * C) R
      _ = τ (P * C) := by rw [← mul_assoc, hRR]
      _ = _ := htr P C
  rwa [he] at hn

theorem traceSquareProduct_nonneg
    (τ : A →ₗ[ℂ] ℂ) (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (C P : A) (hC : 0 ≤ C) (hP : 0 ≤ P) : 0 ≤ traceSquareProduct τ C P := by
  have hCPC : 0 ≤ C * P * C := by
    simpa only [hC.star_eq] using conjugate_nonneg' hP C
  simpa only [traceSquareProduct, pow_two, mul_assoc] using
    trace_positive_product_re_nonneg τ hpos htr (C * P * C) P hCPC hP

omit [PartialOrder A] [StarOrderedRing A] in
theorem traceSquareProduct_swap
    (τ : A →ₗ[ℂ] ℂ) (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X)) (C P : A) :
    traceSquareProduct τ C P = traceSquareProduct τ P C := by
  simpa only [traceSquareProduct, pow_two, mul_assoc] using
    congrArg Complex.re (htr C (P * C * P))

omit [PartialOrder A] [StarOrderedRing A] in
theorem traceSquareProduct_add_left
    (τ : A →ₗ[ℂ] ℂ) (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X)) (C P H : A) :
    traceSquareProduct τ (C + H) P = traceSquareProduct τ C P +
      2 * (τ (H * P * C * P)).re + traceSquareProduct τ H P := by
  have he : ((C + H) * P) ^ 2 = (C * P) ^ 2 +
      (C * P * H * P + H * P * C * P) + (H * P) ^ 2 := by noncomm_ring
  have hc : τ (C * P * H * P) = τ (H * P * C * P) := by
    simpa only [mul_assoc] using htr (C * P) (H * P)
  simp only [traceSquareProduct, he, map_add, Complex.add_re, hc]
  ring

theorem traceSquareProduct_mono_add_left
    (τ : A →ₗ[ℂ] ℂ) (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (C P H : A) (hC : 0 ≤ C) (hP : 0 ≤ P) (hH : 0 ≤ H) :
    traceSquareProduct τ C P ≤ traceSquareProduct τ (C + H) P := by
  have hPCP : 0 ≤ P * C * P := by
    simpa only [hP.star_eq] using conjugate_nonneg hC P
  have hc : 0 ≤ (τ (H * P * C * P)).re := by
    simpa only [mul_assoc] using
      trace_positive_product_re_nonneg τ hpos htr H (P * C * P) hH hPCP
  have hh := traceSquareProduct_nonneg τ hpos htr H P hH hP
  rw [traceSquareProduct_add_left τ htr]
  linarith

omit [PartialOrder A] [StarOrderedRing A] in
theorem traceSquareProduct_real_smul_left (τ : A →ₗ[ℂ] ℂ) (r : ℝ) (C P : A) :
    traceSquareProduct τ ((r : ℂ) • C) P = r ^ 2 * traceSquareProduct τ C P := by
  simp only [traceSquareProduct, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

omit [PartialOrder A] [StarOrderedRing A] in
theorem traceSquareProduct_real_smul_right (τ : A →ₗ[ℂ] ℂ) (r : ℝ) (C P : A) :
    traceSquareProduct τ C ((r : ℂ) • P) = r ^ 2 * traceSquareProduct τ C P := by
  simp only [traceSquareProduct, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

omit [PartialOrder A] [StarOrderedRing A] in
theorem continuous_traceSquareProduct (τ : A →L[ℂ] ℂ) :
    Continuous (fun p : A × A => traceSquareProduct τ.toLinearMap p.1 p.2) :=
  Complex.continuous_re.comp (τ.continuous.comp ((continuous_fst.mul continuous_snd).pow 2))

end Parcet.Analysis
