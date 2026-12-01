import Parcet.GroupTrace.TracialL4Completion

/-!
# Quadratic smoothness of the actual tracial L4 completion

The Gram expansion and the parallelogram law in the concrete coefficient
Hilbert space give a fourth-power smoothness inequality on the represented
algebra. The 4-4-2 Holder estimate controls the mixed Gram terms. Density
then extends this polynomial inequality to the completed L4 norm before
any unit-ball hypotheses are imposed. The resulting quadratic estimate
has a constant independent of the matrix index or the group.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

private theorem smoothness_gram_add {R : Type*} [Ring R] [StarRing R] (A B : R) :
    (A + B) * star (A + B) =
      (A * star A + B * star B) + (A * star B + B * star A) := by
  simp only [star_add, add_mul, mul_add]
  abel

private theorem smoothness_gram_sub {R : Type*} [Ring R] [StarRing R] (A B : R) :
    (A - B) * star (A - B) =
      (A * star A + B * star B) - (A * star B + B * star A) := by
  simp only [star_sub, sub_mul, mul_sub]
  abel

private theorem smoothness_of_gram {R E : Type*} [Ring R] [StarRing R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Φ : R →+ E) (q : R → ℝ)
    (hq : ∀ A, q A ^ 2 = ‖Φ (A * star A)‖)
    (hcross : ∀ A B, ‖Φ (A * star B)‖ ≤ q A * q B) (A B : R) :
    q (A + B) ^ 4 + q (A - B) ^ 4 ≤
      2 * q A ^ 4 + 12 * q A ^ 2 * q B ^ 2 + 2 * q B ^ 4 := by
  have hq4 (C : R) : q C ^ 4 = ‖Φ (C * star C)‖ ^ 2 := by
    calc
      _ = (q C ^ 2) ^ 2 := by ring
      _ = _ := by rw [hq]
  let U := Φ (A * star A + B * star B)
  let V := Φ (A * star B + B * star A)
  have hid : q (A + B) ^ 4 + q (A - B) ^ 4 =
      2 * (‖U‖ ^ 2 + ‖V‖ ^ 2) := by
    rw [hq4, hq4, smoothness_gram_add, smoothness_gram_sub, map_add, map_sub]
    simpa only [pow_two] using parallelogram_law_with_norm ℂ U V
  have hU : ‖U‖ ≤ q A ^ 2 + q B ^ 2 := by
    dsimp only [U]
    rw [map_add, hq, hq]
    exact norm_add_le _ _
  have hV : ‖V‖ ≤ 2 * q A * q B := by
    calc
      ‖V‖ ≤ ‖Φ (A * star B)‖ + ‖Φ (B * star A)‖ := by
        dsimp only [V]
        rw [map_add]
        exact norm_add_le _ _
      _ ≤ q A * q B + q B * q A := add_le_add (hcross A B) (hcross B A)
      _ = _ := by ring
  have hU2 := pow_le_pow_left₀ (norm_nonneg U) hU 2
  have hV2 := pow_le_pow_left₀ (norm_nonneg V) hV 2
  calc
    _ = 2 * (‖U‖ ^ 2 + ‖V‖ ^ 2) := hid
    _ ≤ 2 * ((q A ^ 2 + q B ^ 2) ^ 2 + (2 * q A * q B) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hU2 hV2) (by norm_num)
    _ = _ := by ring

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

/-- Fourth-power smoothness on the bounded represented algebra, with the
actual unnormalized trace and concrete noncommutative Gram products. -/
theorem representedTracialFourthRoot_smoothness_pow_four
    (A B : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot (A + B) ^ 4 +
        representedTracialFourthRoot (A - B) ^ 4 ≤
      2 * representedTracialFourthRoot A ^ 4 +
        12 * representedTracialFourthRoot A ^ 2 * representedTracialFourthRoot B ^ 2 +
        2 * representedTracialFourthRoot B ^ 4 :=
  smoothness_of_gram
    (representedCoefficientHilbertLinear (G := G) (ι := ι)).toAddMonoidHom
    representedTracialFourthRoot representedFourthRoot_sq_eq_gram
    representedCrossGram_bound A B

/-- The same unconditional polynomial inequality for the L4 normed core. -/
theorem representedTracialL4Core_smoothness_pow_four
    (X Y : representedTracialL4Core G ι) :
    ‖X + Y‖ ^ 4 + ‖X - Y‖ ^ 4 ≤
      2 * ‖X‖ ^ 4 + 12 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 + 2 * ‖Y‖ ^ 4 :=
  representedTracialFourthRoot_smoothness_pow_four
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) Y)

/-- Density extends the unconditional fourth-power inequality to both
completed variables; no bounded-core representation of them is assumed. -/
theorem representedTracialL4Completion_smoothness_pow_four
    (x y : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤
      2 * ‖x‖ ^ 4 + 12 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + 2 * ‖y‖ ^ 4 := by
  apply isClosed_property (representedTracialL4Core_dense (G := G) (ι := ι))
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ x
  intro X
  apply isClosed_property (representedTracialL4Core_dense (G := G) (ι := ι))
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ y
  intro Y
  simpa only [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe] using
    representedTracialL4Core_smoothness_pow_four X Y

private theorem smoothness_real_add_pow_four_le (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (a + b)) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

/-- Dimension-free quadratic smoothness of the actual completed tracial L4
space. This also includes the empty matrix index and the zero parameter. -/
theorem representedTracialL4Completion_quadratic_smoothness
    (x y : representedTracialL4Completion (G := G) (ι := ι))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖x + (t : ℂ) • y‖ + ‖x - (t : ℂ) • y‖ ≤ 2 + 4 * t ^ 2 := by
  have hty : ‖(t : ℂ) • y‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy ht
  have hp := representedTracialL4Completion_smoothness_pow_four x ((t : ℂ) • y)
  have hbound : ‖x + (t : ℂ) • y‖ ^ 4 + ‖x - (t : ℂ) • y‖ ^ 4 ≤
      2 + 12 * t ^ 2 + 2 * t ^ 4 := by
    calc
      _ ≤ 2 * ‖x‖ ^ 4 + 12 * ‖x‖ ^ 2 * ‖(t : ℂ) • y‖ ^ 2 +
          2 * ‖(t : ℂ) • y‖ ^ 4 := hp
      _ ≤ 2 * (1 : ℝ) ^ 4 + 12 * 1 ^ 2 * t ^ 2 + 2 * t ^ 4 := by
        gcongr
      _ = _ := by ring
  have hsum := smoothness_real_add_pow_four_le
    ‖x + (t : ℂ) • y‖ ‖x - (t : ℂ) • y‖
  apply (pow_le_pow_iff_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by positivity : 0 ≤ 2 + 4 * t ^ 2) (by norm_num : 4 ≠ 0)).mp
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg (t ^ 4)]

end Parcet.GroupTrace
