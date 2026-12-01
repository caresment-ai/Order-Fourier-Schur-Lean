import Parcet.Recovery.FiniteFourthGradientMargins

/-!
# Exact finite sandwich control of the optimized trace value

Only the amplification index `ι` is weighted. The actual fourth Schatten
norm on the full base-times-amplification matrix identifies the objective,
and its genuine sandwich norm controls the scalar optimization constant.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] finiteFourthObjectiveOrder finiteFourthObjectiveStarOrder
  finiteFourthObjectiveSemigroup finiteFourthObjectiveNonUnitalSemiring
  finiteFourthObjectiveMonoid finiteFourthObjectiveStarMul

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

omit [Fintype A] [DecidableEq A] in
theorem finite_schattenFour_pow_four_eq_row_trace (X : Matrix ι ι ℂ) :
    schattenFour X ^ 4 = (Matrix.trace ((X * star X) ^ 2)).re := by
  simp only [schattenFour_pow_four, fourthMoment_eq_trace, rowGram,
    Matrix.star_eq_conjTranspose, pow_two]

theorem finiteFourthOptimizationObjective_eq_sandwich_pow_four
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    finiteFourthOptimizationObjective Y C D =
      schattenFour (scalarBlockSandwich (A := A) hC.sqrt hD.sqrt Y) ^ 4 := by
  rw [finite_schattenFour_pow_four_eq_row_trace]
  let U := scalarBlockSandwich (A := A) hC.sqrt hD.sqrt Y
  rw [← scalarPartialTrace_trace ((U * star U) ^ 2)]
  rw [finiteFourthSandwich_row_margin_eq Y C D hC.sqrt hD.sqrt
    hC.posSemidef_sqrt.isHermitian hD.posSemidef_sqrt.isHermitian
    hC.sqrt_mul_self hD.sqrt_mul_self]
  have ht : Matrix.trace (hC.sqrt * finiteFourthLeftGradient Y C D * hC.sqrt) =
      Matrix.trace (C * finiteFourthLeftGradient Y C D) := by
    calc
      _ = Matrix.trace (hC.sqrt * (hC.sqrt * finiteFourthLeftGradient Y C D)) :=
        Matrix.trace_mul_comm (hC.sqrt * finiteFourthLeftGradient Y C D) hC.sqrt
      _ = Matrix.trace ((hC.sqrt * hC.sqrt) * finiteFourthLeftGradient Y C D) := by
        rw [Matrix.mul_assoc]
      _ = _ := by rw [hC.sqrt_mul_self]
  rw [ht]
  exact (finiteFourthLeftGradient_euler Y C D).symm

omit [Fintype A] [DecidableEq A] in
/-- Fourth-unit positive scalar weights have eighth-unit square roots. -/
theorem finitePositiveFourthSphere_schattenEight_sqrt {C : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) : schattenEight hC.1.sqrt = 1 := by
  rw [schattenEight, rowGram, hC.1.posSemidef_sqrt.isHermitian.eq,
    hC.1.sqrt_mul_self, hC.2, Real.sqrt_one]

theorem finiteFourthOptimizationObjective_le_sandwich_pow_four
    (Y : Matrix (A × ι) (A × ι) ℂ) {C D : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι) :
    finiteFourthOptimizationObjective Y C D ≤ schattenFourSandwichNorm Y ^ 4 := by
  rw [finiteFourthOptimizationObjective_eq_sandwich_pow_four Y C D hC.1 hD.1]
  have h := schattenFourSandwichNorm_bound Y hC.1.sqrt hD.1.sqrt
  rw [finitePositiveFourthSphere_schattenEight_sqrt hC,
    finitePositiveFourthSphere_schattenEight_sqrt hD, mul_one, mul_one] at h
  exact pow_le_pow_left₀ (schattenFour_nonneg _) h 4

/-- The actual stationary value is controlled by the genuine finite
sandwich norm with a fixed vanishing scalar error. -/
theorem finiteFourthRegularizedLambda_le_sandwich
    (Y : Matrix (A × ι) (A × ι) ℂ) {C D : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι)
    (ε : ℝ) (hε : 0 ≤ ε) :
    finiteFourthRegularizedLambda Y C D ε ≤
      schattenFourSandwichNorm Y ^ 4 + (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 := by
  have ht : (Matrix.trace C).re * (Matrix.trace D).re ≤ ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 := by
    simpa only [pow_two] using mul_le_mul
      (positiveFourthSphere_trace_le hC) (positiveFourthSphere_trace_le hD)
      (positiveFourthSphere_trace_pos hD).le (norm_nonneg (finiteMatrixTraceCLM (σ := ι)))
  have he := mul_le_mul_of_nonneg_left ht (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc] at he
  exact add_le_add (finiteFourthOptimizationObjective_le_sandwich_pow_four Y hC hD) he

end Parcet.Recovery
