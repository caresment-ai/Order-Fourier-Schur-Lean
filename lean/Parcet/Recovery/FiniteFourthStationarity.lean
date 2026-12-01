import Parcet.Recovery.FiniteFourthGradient
import Parcet.Analysis.PositiveFourthTangentNormalization
import Parcet.Analysis.HermitianTracePairing
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Matrix stationarity for the actual fourth weight optimizer

Every Hermitian direction is represented by an admissible normalized
positive path. Differentiating the actual trace polynomial at a maximum
therefore gives an equality against every Hermitian trace test. Real
trace nondegeneracy turns those tests into the matrix Euler equation.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace Filter
open scoped Matrix.L2OpNorm ComplexOrder Topology

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

attribute [local instance] finiteFourthObjectiveOrder finiteFourthObjectiveStarOrder
  finiteFourthObjectiveSemigroup finiteFourthObjectiveNonUnitalSemiring
  finiteFourthObjectiveMonoid finiteFourthObjectiveStarMul

private theorem finite_fourth_real_trace_tangent_mul
    (C H K : Matrix ι ι ℂ) (a : ℝ) :
    (Matrix.trace ((H - a • C) * K)).re =
      (Matrix.trace (H * K)).re - a * (Matrix.trace (C * K)).re := by
  change fourthTangentRealTraceCLM ((H - a • C) * K) =
    fourthTangentRealTraceCLM (H * K) - a * fourthTangentRealTraceCLM (C * K)
  simp only [sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul]

omit [DecidableEq ι] in
private theorem finite_fourth_real_trace_tangent
    (C H : Matrix ι ι ℂ) (a : ℝ) :
    (Matrix.trace (H - a • C)).re = (Matrix.trace H).re - a * (Matrix.trace C).re := by
  change fourthTangentRealTraceCLM (H - a • C) =
    fourthTangentRealTraceCLM H - a * fourthTangentRealTraceCLM C
  simp only [map_sub, map_smul, smul_eq_mul]

/-- The derivative of the penalized objective along the actual positive sphere path. -/
theorem finiteFourth_penalized_tangent_hasDerivAt
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D H : Matrix ι ι ℂ) (b : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hCpd : C.PosDef) (hH : H.IsHermitian) :
    HasDerivAt
      (fun t => finiteFourthOptimizationObjective Y (positiveFourthTangent C H t) D +
        b * (Matrix.trace (positiveFourthTangent C H t)).re)
      (2 * (Matrix.trace ((H - (Matrix.trace (C ^ 3 * H)).re • C) *
          finiteFourthLeftGradient Y C D)).re +
        b * (Matrix.trace (H - (Matrix.trace (C ^ 3 * H)).re • C)).re) 0 := by
  have hd := positiveFourthTangent_hasDerivAt C H hC hCpd hH
  have hf := finiteFourthOptimizationObjective_hasDerivAt_left Y D hd
  rw [positiveFourthTangent_zero C H hC] at hf
  have ht := (fourthTangentRealTraceCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt 0 hd
  exact hf.add (ht.const_mul b)

/-- Local maximality gives the exact real trace Euler equation in every Hermitian direction. -/
theorem finiteFourth_stationary_trace
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D H : Matrix ι ι ℂ) (b : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hCpd : C.PosDef) (hH : H.IsHermitian)
    (hmax : ∀ A ∈ positiveFourthSphere ι,
      finiteFourthOptimizationObjective Y A D + b * (Matrix.trace A).re ≤
        finiteFourthOptimizationObjective Y C D + b * (Matrix.trace C).re) :
    2 * (Matrix.trace (H * finiteFourthLeftGradient Y C D)).re +
        b * (Matrix.trace H).re =
      (2 * finiteFourthOptimizationObjective Y C D + b * (Matrix.trace C).re) *
        (Matrix.trace (C ^ 3 * H)).re := by
  have hl : IsLocalMax
      (fun t => finiteFourthOptimizationObjective Y (positiveFourthTangent C H t) D +
        b * (Matrix.trace (positiveFourthTangent C H t)).re) 0 := by
    filter_upwards [positiveFourthTangent_eventually_mem C H hC hCpd hH] with t ht
    simpa only [positiveFourthTangent_zero C H hC] using hmax _ ht
  have hz := hl.hasDerivAt_eq_zero
    (finiteFourth_penalized_tangent_hasDerivAt Y C D H b hC hCpd hH)
  rw [finite_fourth_real_trace_tangent_mul, finite_fourth_real_trace_tangent,
    finiteFourthLeftGradient_euler] at hz
  nlinarith only [hz]

/-- The trace tests force a genuine equality of scalar matrices, with no multiplier hypothesis. -/
theorem finiteFourth_stationary_matrix
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) (b : ℝ)
    (hC : C ∈ positiveFourthSphere ι) (hCpd : C.PosDef) (hD : D.PosSemidef)
    (hmax : ∀ A ∈ positiveFourthSphere ι,
      finiteFourthOptimizationObjective Y A D + b * (Matrix.trace A).re ≤
        finiteFourthOptimizationObjective Y C D + b * (Matrix.trace C).re) :
    finiteFourthLeftGradient Y C D + (b / 2) • (1 : Matrix ι ι ℂ) =
      (finiteFourthOptimizationObjective Y C D + (b / 2) * (Matrix.trace C).re) •
        C ^ 3 := by
  have hK := (finiteFourthLeftGradient_posSemidef Y C D hC.1 hD).isHermitian
  have hI : ((b / 2) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    change star ((b / 2) • (1 : Matrix ι ι ℂ)) = _
    rw [star_smul, star_trivial, star_one]
  have hR : ((finiteFourthOptimizationObjective Y C D +
      (b / 2) * (Matrix.trace C).re) • C ^ 3).IsHermitian := by
    change star ((_ : ℝ) • C ^ 3) = _
    rw [star_smul, star_trivial, star_pow, hC.1.isHermitian.isSelfAdjoint.star_eq]
  apply hermitian_eq_of_real_trace_tests _ _ (hK.add hI) hR
  intro H hH
  have ht := finiteFourth_stationary_trace Y C D H b hC hCpd hH hmax
  change fourthTangentRealTraceCLM (H *
      (finiteFourthLeftGradient Y C D + (b / 2) • (1 : Matrix ι ι ℂ))) =
    fourthTangentRealTraceCLM (H *
      ((finiteFourthOptimizationObjective Y C D + (b / 2) * (Matrix.trace C).re) • C ^ 3))
  simp only [mul_add, mul_smul_comm, mul_one, map_add, map_smul, smul_eq_mul,
    fourthTangentRealTraceCLM_apply]
  rw [Matrix.trace_mul_comm H (C ^ 3)]
  nlinarith only [ht]

end Parcet.Recovery
