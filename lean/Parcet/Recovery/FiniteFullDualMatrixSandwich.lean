import Parcet.Analysis.WeightedBilinearTestNorm
import Parcet.Recovery.FiniteFullDualMatrixLowerBound
import Parcet.Recovery.CanonicalSchurFiniteCorners
import Parcet.Recovery.SchattenEightThirdOperatorComparison

/-!
# The literal finite S8/3--S4/3 sandwich norm

The norm is an actual supremum of the proved fractional Schatten norm
with scalar weights of eight-thirds norm at most one. All norm axioms,
weighted-test bounds and comparison constants are proved here. The
upper comparison has constant one, and the reverse constant depends
only on the matrix level, never on the base matrix algebra.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis
open scoped BigOperators Matrix.L2OpNorm

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

/-- The q scalar ideal estimate follows from actual S4 duality and the
contractivity of scalar amplification as a C-star algebra homomorphism. -/
theorem finiteFourThird_scalarBlockSandwich_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    schattenFourThird (scalarBlockSandwich L R Y) ≤
      ‖L‖ * schattenFourThird Y * ‖R‖ := by
  apply finiteFourThirds_norm_le_of_pairing_bound _ _
    (mul_nonneg (mul_nonneg (norm_nonneg L) (schattenFourThird_nonneg Y)) (norm_nonneg R))
  intro Z
  rw [scalarBlockSandwich_trace_transpose]
  have hZ : schattenFour (scalarBlockSandwich R L Z) ≤
      ‖R‖ * schattenFour Z * ‖L‖ := by
    rw [scalarBlockSandwich_eq_lift_mul]
    exact (schattenFour_mul_mul_le_opNorm _ _ _).trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_right (scalarBlockLift_opNorm_le (A := A) R)
          (schattenFour_nonneg Z))
        (scalarBlockLift_opNorm_le (A := A) L)
        (norm_nonneg (scalarBlockLift (A := A) L))
        (mul_nonneg (norm_nonneg R) (schattenFour_nonneg Z)))
  calc
    _ ≤ schattenFourThird Y * schattenFour (scalarBlockSandwich R L Z) :=
      matrix_trace_mul_le_fourThird_four _ _
    _ ≤ schattenFourThird Y * (‖R‖ * schattenFour Z * ‖L‖) :=
      mul_le_mul_of_nonneg_left hZ (schattenFourThird_nonneg Y)
    _ = _ := by ring

/-- Scalar sandwiching, linear in the finite q density. -/
def finiteFourThirdScalarSandwichLinear (L R : Matrix ι ι ℂ) :
    Matrix (A × ι) (A × ι) ℂ →ₗ[ℂ] SchattenFourThirdSpace (A × ι) where
  toFun Y := schattenFourThirdSpaceLinearEquiv.symm (scalarBlockSandwich L R Y)
  map_add' Y Z := by
    apply schattenFourThirdSpaceLinearEquiv.injective
    change scalarBlockSandwich L R (Y + Z) = scalarBlockSandwich L R Y + scalarBlockSandwich L R Z
    ext u v
    simp [scalarBlockSandwich, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Y := by
    apply schattenFourThirdSpaceLinearEquiv.injective
    change scalarBlockSandwich L R (c • Y) = c • scalarBlockSandwich L R Y
    ext u v
    simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- A literal test in the actual finite fractional Schatten space. -/
def finiteFourThirdSandwichTest (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    SchattenFourThirdSpace (A × ι) := finiteFourThirdScalarSandwichLinear L R Y

@[simp] theorem finiteFourThirdSandwichTest_norm
    (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    ‖finiteFourThirdSandwichTest Y L R‖ = schattenFourThird (scalarBlockSandwich L R Y) :=
  schattenFourThirdSpace_norm_formula _

omit [DecidableEq A] [DecidableEq ι] in
theorem finiteFourThirdSandwichTest_smul_left
    (c : ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    finiteFourThirdSandwichTest Y (c • L) R = c • finiteFourThirdSandwichTest Y L R := by
  apply schattenFourThirdSpaceLinearEquiv.injective
  change scalarBlockSandwich (c • L) R Y = c • scalarBlockSandwich L R Y
  ext u v
  simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq A] [DecidableEq ι] in
theorem finiteFourThirdSandwichTest_smul_right
    (c : ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    finiteFourThirdSandwichTest Y L (c • R) = c • finiteFourThirdSandwichTest Y L R := by
  apply schattenFourThirdSpaceLinearEquiv.injective
  change scalarBlockSandwich L (c • R) Y = c • scalarBlockSandwich L R Y
  ext u v
  simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq A] [DecidableEq ι] in
theorem finiteFourThirdSandwichTest_zero_left
    (Y : Matrix (A × ι) (A × ι) ℂ) (R : Matrix ι ι ℂ) :
    finiteFourThirdSandwichTest Y 0 R = 0 := by
  simpa only [zero_smul] using finiteFourThirdSandwichTest_smul_left (0 : ℂ) Y 0 R

omit [DecidableEq A] [DecidableEq ι] in
theorem finiteFourThirdSandwichTest_zero_right
    (Y : Matrix (A × ι) (A × ι) ℂ) (L : Matrix ι ι ℂ) :
    finiteFourThirdSandwichTest Y L 0 = 0 := by
  simpa only [zero_smul] using finiteFourThirdSandwichTest_smul_right (0 : ℂ) Y L 0

theorem finiteFourThirdSandwichTest_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    ‖finiteFourThirdSandwichTest Y L R‖ ≤
      schattenFourThird Y * schattenEightThird L * schattenEightThird R := by
  rw [finiteFourThirdSandwichTest_norm]
  calc
    _ ≤ ‖L‖ * schattenFourThird Y * ‖R‖ := finiteFourThird_scalarBlockSandwich_bound Y L R
    _ ≤ schattenEightThird L * schattenFourThird Y * schattenEightThird R :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (matrix_opNorm_le_schattenEightThird L) (schattenFourThird_nonneg Y))
        (matrix_opNorm_le_schattenEightThird R) (norm_nonneg R)
        (mul_nonneg (schattenEightThird_nonneg L) (schattenFourThird_nonneg Y))
    _ = _ := by ring

/-- The genuine S8/3-weighted supremum, independently of any matrix-dual norm. -/
def finiteFourThirdSandwichNorm (Y : Matrix (A × ι) (A × ι) ℂ) : ℝ :=
  weightedBilinearTestNorm schattenEightThird schattenEightThird (finiteFourThirdSandwichTest Y)

theorem finiteFourThirdSandwichTests_bddAbove (Y : Matrix (A × ι) (A × ι) ℂ) :
    BddAbove (weightedBilinearTestValues schattenEightThird schattenEightThird
      (finiteFourThirdSandwichTest Y)) :=
  weightedBilinearTestValues_bddAbove _ _ _ schattenEightThird_nonneg
    (schattenFourThird Y) (schattenFourThird_nonneg Y) (finiteFourThirdSandwichTest_bound Y)

theorem finiteFourThirdSandwichNorm_nonneg (Y : Matrix (A × ι) (A × ι) ℂ) :
    0 ≤ finiteFourThirdSandwichNorm Y :=
  weightedBilinearTestNorm_nonneg _ _ _ schattenEightThird_zero schattenEightThird_zero
    (finiteFourThirdSandwichTest_zero_left Y 0) (finiteFourThirdSandwichTests_bddAbove Y)

/-- The actual supremum controls every weighted test with the exact homogeneous cost. -/
theorem finiteFourThirdSandwichNorm_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    schattenFourThird (scalarBlockSandwich L R Y) ≤
      finiteFourThirdSandwichNorm Y * schattenEightThird L * schattenEightThird R := by
  rw [← finiteFourThirdSandwichTest_norm]
  exact weightedBilinearTestNorm_bound _ _ _ schattenEightThird_nonneg schattenEightThird_nonneg
    schattenEightThird_eq_zero_iff schattenEightThird_eq_zero_iff
    schattenEightThird_smul schattenEightThird_smul
    (finiteFourThirdSandwichTest_zero_left Y) (finiteFourThirdSandwichTest_zero_right Y)
    (fun c L R => finiteFourThirdSandwichTest_smul_left c Y L R)
    (fun c L R => finiteFourThirdSandwichTest_smul_right c Y L R)
    (finiteFourThirdSandwichTests_bddAbove Y) L R

theorem finiteFourThirdSandwichNorm_le
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ L R : Matrix ι ι ℂ, schattenFourThird (scalarBlockSandwich L R Y) ≤
      K * schattenEightThird L * schattenEightThird R) :
    finiteFourThirdSandwichNorm Y ≤ K := by
  apply weightedBilinearTestNorm_le _ _ _ schattenEightThird_zero schattenEightThird_zero
    (finiteFourThirdSandwichTest_zero_left Y 0)
  intro L R hL hR
  rw [finiteFourThirdSandwichTest_norm]
  calc
    _ ≤ K * schattenEightThird L * schattenEightThird R := h L R
    _ ≤ K * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hL hK) hR
      (schattenEightThird_nonneg R) (by simpa only [mul_one] using hK)
    _ = K := by ring

/-- The upper comparison is dimension-free in both the base and the matrix level. -/
theorem finiteFourThirdSandwichNorm_le_schattenFourThird (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm Y ≤ schattenFourThird Y := by
  apply finiteFourThirdSandwichNorm_le Y _ (schattenFourThird_nonneg Y)
  intro L R
  simpa only [finiteFourThirdSandwichTest_norm] using finiteFourThirdSandwichTest_bound Y L R

/-- The reverse comparison depends only on the scalar matrix level, including empty levels. -/
theorem schattenFourThird_le_finiteFourThirdSandwichNorm (Y : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourThird Y ≤ finiteFourThirdSandwichNorm Y *
      schattenEightThird (1 : Matrix ι ι ℂ) ^ 2 := by
  have h := finiteFourThirdSandwichNorm_bound Y (1 : Matrix ι ι ℂ) 1
  rw [scalarBlockSandwich_one] at h
  simpa only [pow_two, mul_assoc] using h

@[simp] theorem finiteFourThirdSandwichNorm_zero :
    finiteFourThirdSandwichNorm (0 : Matrix (A × ι) (A × ι) ℂ) = 0 := by
  apply le_antisymm
  · simpa only [schattenFourThird_zero] using
      finiteFourThirdSandwichNorm_le_schattenFourThird (0 : Matrix (A × ι) (A × ι) ℂ)
  · exact finiteFourThirdSandwichNorm_nonneg _

@[simp] theorem finiteFourThirdSandwichNorm_eq_zero_iff (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm Y = 0 ↔ Y = 0 := by
  constructor
  · intro h
    have hY := schattenFourThird_le_finiteFourThirdSandwichNorm Y
    rw [h, zero_mul] at hY
    exact (schattenFourThird_eq_zero_iff Y).mp (le_antisymm hY (schattenFourThird_nonneg Y))
  · rintro rfl
    exact finiteFourThirdSandwichNorm_zero

theorem finiteFourThirdSandwichNorm_add_le (Y Z : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm (Y + Z) ≤ finiteFourThirdSandwichNorm Y + finiteFourThirdSandwichNorm Z := by
  apply finiteFourThirdSandwichNorm_le _ _
    (add_nonneg (finiteFourThirdSandwichNorm_nonneg Y) (finiteFourThirdSandwichNorm_nonneg Z))
  intro L R
  rw [← finiteFourThirdSandwichTest_norm]
  change ‖finiteFourThirdScalarSandwichLinear L R (Y + Z)‖ ≤ _
  rw [map_add]
  calc
    _ ≤ ‖finiteFourThirdSandwichTest Y L R‖ + ‖finiteFourThirdSandwichTest Z L R‖ := norm_add_le _ _
    _ ≤ finiteFourThirdSandwichNorm Y * schattenEightThird L * schattenEightThird R +
        finiteFourThirdSandwichNorm Z * schattenEightThird L * schattenEightThird R := by
      simp only [finiteFourThirdSandwichTest_norm]
      exact add_le_add (finiteFourThirdSandwichNorm_bound Y L R) (finiteFourThirdSandwichNorm_bound Z L R)
    _ = _ := by ring

theorem finiteFourThirdSandwichNorm_smul_le (c : ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm (c • Y) ≤ ‖c‖ * finiteFourThirdSandwichNorm Y := by
  apply finiteFourThirdSandwichNorm_le _ _
    (mul_nonneg (norm_nonneg c) (finiteFourThirdSandwichNorm_nonneg Y))
  intro L R
  rw [← finiteFourThirdSandwichTest_norm]
  change ‖finiteFourThirdScalarSandwichLinear L R (c • Y)‖ ≤ _
  rw [map_smul, norm_smul]
  change ‖c‖ * ‖finiteFourThirdSandwichTest Y L R‖ ≤ _
  rw [finiteFourThirdSandwichTest_norm]
  calc
    _ ≤ ‖c‖ * (finiteFourThirdSandwichNorm Y * schattenEightThird L * schattenEightThird R) :=
      mul_le_mul_of_nonneg_left (finiteFourThirdSandwichNorm_bound Y L R) (norm_nonneg c)
    _ = _ := by ring

@[simp] theorem finiteFourThirdSandwichNorm_smul (c : ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm (c • Y) = ‖c‖ * finiteFourThirdSandwichNorm Y := by
  apply le_antisymm (finiteFourThirdSandwichNorm_smul_le c Y)
  by_cases hc : c = 0
  · simp only [hc, norm_zero, zero_mul, zero_smul, finiteFourThirdSandwichNorm_zero, le_refl]
  have h := finiteFourThirdSandwichNorm_smul_le c⁻¹ (c • Y)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  calc
    _ ≤ ‖c‖ * (‖c‖⁻¹ * finiteFourThirdSandwichNorm (c • Y)) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg c)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

end Parcet.Recovery
