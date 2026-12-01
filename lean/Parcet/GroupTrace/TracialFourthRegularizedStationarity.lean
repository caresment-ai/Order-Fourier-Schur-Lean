import Parcet.GroupTrace.TracialFourthStationarity

/-!
# The two exact Euler equations of the regularized maximum

The same explicit scalar lambda controls both partial-trace gradients.
It is computed from the actual objective and trace penalty, rather than
introduced as an existential Lagrange multiplier.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance fourthRegularizedStationarityRangeCStarAlgebra :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthRegularizedStationarityRangeSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthRegularizedStationarityRangeNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthRegularizedStationarityScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance fourthRegularizedStationarityScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- The explicit common Euler multiplier, including half of the trace penalty. -/
def representedFourthRegularizedLambda
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  representedFourthOptimizationObjective Y C D +
    (ε / 2) * (Matrix.trace C).re * (Matrix.trace D).re

theorem representedFourthRegularizedLambda_pos
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) (ε : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι) (hε : 0 < ε) :
    0 < representedFourthRegularizedLambda Y C D ε := by
  exact add_pos_of_nonneg_of_pos
    (representedFourthOptimizationObjective_nonneg Y C D hC.1 hD.1)
    (mul_pos (mul_pos (div_pos hε (by norm_num)) (positiveFourthSphere_trace_pos hC))
      (positiveFourthSphere_trace_pos hD))

/-- A genuine positive regularized maximum satisfies both exact scalar matrix equations. -/
theorem representedFourth_regularized_stationary_matrices
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) (ε : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι)
    (hCpd : C.PosDef) (hDpd : D.PosDef)
    (hmax : ∀ C' ∈ positiveFourthSphere ι, ∀ D' ∈ positiveFourthSphere ι,
      representedFourthOptimizationObjective Y C' D' +
          ε * (Matrix.trace C').re * (Matrix.trace D').re ≤
        representedFourthOptimizationObjective Y C D +
          ε * (Matrix.trace C).re * (Matrix.trace D).re) :
    (representedFourthLeftGradient Y C D +
        ((ε / 2) * (Matrix.trace D).re) • (1 : Matrix ι ι ℂ) =
      representedFourthRegularizedLambda Y C D ε • C ^ 3) ∧
    (representedFourthRightGradient Y C D +
        ((ε / 2) * (Matrix.trace C).re) • (1 : Matrix ι ι ℂ) =
      representedFourthRegularizedLambda Y C D ε • D ^ 3) := by
  have hmL : ∀ A ∈ positiveFourthSphere ι,
      representedFourthOptimizationObjective Y A D +
          (ε * (Matrix.trace D).re) * (Matrix.trace A).re ≤
        representedFourthOptimizationObjective Y C D +
          (ε * (Matrix.trace D).re) * (Matrix.trace C).re := by
    intro A hA
    convert hmax A hA D hD using 1 <;> ring
  have hmR : ∀ A ∈ positiveFourthSphere ι,
      representedFourthOptimizationObjective (star Y) A C +
          (ε * (Matrix.trace C).re) * (Matrix.trace A).re ≤
        representedFourthOptimizationObjective (star Y) D C +
          (ε * (Matrix.trace C).re) * (Matrix.trace D).re := by
    intro A hA
    simpa only [← representedFourthOptimizationObjective_star_swap] using hmax C hC A hA
  have hL := representedFourth_stationary_matrix Y C D (ε * (Matrix.trace D).re)
    hC hCpd hD.1 hmL
  have hR := representedFourth_stationary_matrix (star Y) D C (ε * (Matrix.trace C).re)
    hD hDpd hC.1 hmR
  have heL : ε * (Matrix.trace D).re / 2 = (ε / 2) * (Matrix.trace D).re := by ring
  have heR : ε * (Matrix.trace C).re / 2 = (ε / 2) * (Matrix.trace C).re := by ring
  have hcL : representedFourthOptimizationObjective Y C D +
      (ε * (Matrix.trace D).re / 2) * (Matrix.trace C).re =
      representedFourthRegularizedLambda Y C D ε := by
    unfold representedFourthRegularizedLambda
    ring
  have hcR : representedFourthOptimizationObjective (star Y) D C +
      (ε * (Matrix.trace C).re / 2) * (Matrix.trace D).re =
      representedFourthRegularizedLambda Y C D ε := by
    rw [← representedFourthOptimizationObjective_star_swap]
    unfold representedFourthRegularizedLambda
    ring
  constructor
  · rw [hcL, heL] at hL
    exact hL
  · rw [hcR, heR] at hR
    exact hR

/-- Dropping the positive penalty gives both actual spectral-order gradient bounds. -/
theorem representedFourth_regularized_gradient_le
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) (ε : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hD : D ∈ positiveFourthSphere ι) (hε : 0 ≤ ε)
    (hL : representedFourthLeftGradient Y C D +
        ((ε / 2) * (Matrix.trace D).re) • (1 : Matrix ι ι ℂ) =
      representedFourthRegularizedLambda Y C D ε • C ^ 3)
    (hR : representedFourthRightGradient Y C D +
        ((ε / 2) * (Matrix.trace C).re) • (1 : Matrix ι ι ℂ) =
      representedFourthRegularizedLambda Y C D ε • D ^ 3) :
    representedFourthLeftGradient Y C D ≤ representedFourthRegularizedLambda Y C D ε • C ^ 3 ∧
    representedFourthRightGradient Y C D ≤ representedFourthRegularizedLambda Y C D ε • D ^ 3 := by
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

end Parcet.GroupTrace
