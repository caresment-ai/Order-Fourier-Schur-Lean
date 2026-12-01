import Parcet.Recovery.FiniteFourthStationarity

/-!
# The two exact Euler equations of the regularized maximum

The same explicit scalar lambda controls both partial-trace gradients.
It is computed from the actual objective and trace penalty, rather than
introduced as an existential Lagrange multiplier.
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

/-- The explicit common Euler multiplier, including half of the trace penalty. -/
def finiteFourthRegularizedLambda
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  finiteFourthOptimizationObjective Y C D +
    (ε / 2) * (Matrix.trace C).re * (Matrix.trace D).re

theorem finiteFourthRegularizedLambda_pos
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) (ε : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι) (hε : 0 < ε) :
    0 < finiteFourthRegularizedLambda Y C D ε := by
  exact add_pos_of_nonneg_of_pos
    (finiteFourthOptimizationObjective_nonneg Y C D hC.1 hD.1)
    (mul_pos (mul_pos (div_pos hε (by norm_num)) (positiveFourthSphere_trace_pos hC))
      (positiveFourthSphere_trace_pos hD))

/-- A genuine positive regularized maximum satisfies both exact scalar matrix equations. -/
theorem finiteFourth_regularized_stationary_matrices
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) (ε : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι)
    (hCpd : C.PosDef) (hDpd : D.PosDef)
    (hmax : ∀ C' ∈ positiveFourthSphere ι, ∀ D' ∈ positiveFourthSphere ι,
      finiteFourthOptimizationObjective Y C' D' +
          ε * (Matrix.trace C').re * (Matrix.trace D').re ≤
        finiteFourthOptimizationObjective Y C D +
          ε * (Matrix.trace C).re * (Matrix.trace D).re) :
    (finiteFourthLeftGradient Y C D +
        ((ε / 2) * (Matrix.trace D).re) • (1 : Matrix ι ι ℂ) =
      finiteFourthRegularizedLambda Y C D ε • C ^ 3) ∧
    (finiteFourthRightGradient Y C D +
        ((ε / 2) * (Matrix.trace C).re) • (1 : Matrix ι ι ℂ) =
      finiteFourthRegularizedLambda Y C D ε • D ^ 3) := by
  have hmL : ∀ A ∈ positiveFourthSphere ι,
      finiteFourthOptimizationObjective Y A D +
          (ε * (Matrix.trace D).re) * (Matrix.trace A).re ≤
        finiteFourthOptimizationObjective Y C D +
          (ε * (Matrix.trace D).re) * (Matrix.trace C).re := by
    intro A hA
    convert hmax A hA D hD using 1 <;> ring
  have hmR : ∀ A ∈ positiveFourthSphere ι,
      finiteFourthOptimizationObjective (star Y) A C +
          (ε * (Matrix.trace C).re) * (Matrix.trace A).re ≤
        finiteFourthOptimizationObjective (star Y) D C +
          (ε * (Matrix.trace C).re) * (Matrix.trace D).re := by
    intro A hA
    simpa only [← finiteFourthOptimizationObjective_star_swap] using hmax C hC A hA
  have hL := finiteFourth_stationary_matrix Y C D (ε * (Matrix.trace D).re)
    hC hCpd hD.1 hmL
  have hR := finiteFourth_stationary_matrix (star Y) D C (ε * (Matrix.trace C).re)
    hD hDpd hC.1 hmR
  have heL : ε * (Matrix.trace D).re / 2 = (ε / 2) * (Matrix.trace D).re := by ring
  have heR : ε * (Matrix.trace C).re / 2 = (ε / 2) * (Matrix.trace C).re := by ring
  have hcL : finiteFourthOptimizationObjective Y C D +
      (ε * (Matrix.trace D).re / 2) * (Matrix.trace C).re =
      finiteFourthRegularizedLambda Y C D ε := by
    unfold finiteFourthRegularizedLambda
    ring
  have hcR : finiteFourthOptimizationObjective (star Y) D C +
      (ε * (Matrix.trace C).re / 2) * (Matrix.trace D).re =
      finiteFourthRegularizedLambda Y C D ε := by
    rw [← finiteFourthOptimizationObjective_star_swap]
    unfold finiteFourthRegularizedLambda
    ring
  constructor
  · rw [hcL, heL] at hL
    exact hL
  · rw [hcR, heR] at hR
    exact hR

/-- Dropping the positive penalty gives both actual spectral-order gradient bounds. -/
theorem finiteFourth_regularized_gradient_le
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) (ε : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι) (hε : 0 ≤ ε)
    (hL : finiteFourthLeftGradient Y C D +
        ((ε / 2) * (Matrix.trace D).re) • (1 : Matrix ι ι ℂ) =
      finiteFourthRegularizedLambda Y C D ε • C ^ 3)
    (hR : finiteFourthRightGradient Y C D +
        ((ε / 2) * (Matrix.trace C).re) • (1 : Matrix ι ι ℂ) =
      finiteFourthRegularizedLambda Y C D ε • D ^ 3) :
    finiteFourthLeftGradient Y C D ≤ finiteFourthRegularizedLambda Y C D ε • C ^ 3 ∧
    finiteFourthRightGradient Y C D ≤ finiteFourthRegularizedLambda Y C D ε • D ^ 3 := by
  have hpL : 0 ≤ ((ε / 2) * (Matrix.trace D).re) • (1 : Matrix ι ι ℂ) := by
    exact positiveMatrix_nonneg (positiveFourth_real_smul_posSemidef _
      (mul_nonneg (div_nonneg hε (by norm_num)) (le_of_lt (positiveFourthSphere_trace_pos hD)))
      (Matrix.PosDef.one.posSemidef))
  have hpR : 0 ≤ ((ε / 2) * (Matrix.trace C).re) • (1 : Matrix ι ι ℂ) := by
    exact positiveMatrix_nonneg (positiveFourth_real_smul_posSemidef _
      (mul_nonneg (div_nonneg hε (by norm_num)) (le_of_lt (positiveFourthSphere_trace_pos hC)))
      (Matrix.PosDef.one.posSemidef))
  constructor
  · rw [← hL]
    exact le_add_of_nonneg_right hpL
  · rw [← hR]
    exact le_add_of_nonneg_right hpR

end Parcet.Recovery
