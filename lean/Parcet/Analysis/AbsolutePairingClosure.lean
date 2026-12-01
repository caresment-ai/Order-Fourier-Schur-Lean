import Parcet.Analysis.AbsolutePairingOrder
import Parcet.Analysis.LeftEndpointPairing

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Convert real scalar multiplication through the complex linear trace. -/
theorem absolute_trace_real_smul (τ : A →ₗ[ℂ] ℂ) (r : ℝ) (a : A) :
    (τ (r • a)).re = r * (τ a).re := by
  rw [← IsScalarTower.algebraMap_smul ℂ r a, map_smul]
  simp [Complex.smul_re]

/-- Left multiplication by X has the required quadratic order bound. -/
theorem absolute_left_mul_gram_order (X Z : A) :
    star (X * Z) * (X * Z) ≤ ‖X‖ ^ 2 • (star Z * Z) := by
  calc
    _ = star Z * (star X * X) * Z := by simp only [star_mul, mul_assoc]
    _ ≤ star Z * algebraMap ℝ A (‖X‖ ^ 2) * Z :=
      conjugate_le_conjugate CStarAlgebra.star_mul_le_algebraMap_norm_sq Z
    _ = _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Full operator/absolute-trace inequality follows from positivity and
quadratic Cauchy-Schwarz, with no polar decomposition assumption. -/
theorem absolute_trace_pairing (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (X Y : A) :
    ‖τ (X * Y)‖ ≤ ‖X‖ * (τ (CFC.sqrt (star Y * Y))).re := by
  let m : ℝ := (τ (CFC.sqrt (star Y * Y))).re
  let n : ℝ := (τ 1).re
  have hm : 0 ≤ m := absolute_trace_nonneg τ hpos Y
  have hreg (δ : ℝ) (hδ : 0 < δ) :
      ‖τ (X * Y)‖ ≤ ‖X‖ * Real.sqrt m * Real.sqrt (m + δ * n) := by
    let Z := Y * absoluteInverseRoot Y δ
    let W := absolutePositiveRoot Y δ
    have hZ : (τ (star Z * Z)).re ≤ m :=
      trace_re_monotone_of_starOrder τ hpos (absolute_inverse_gram_order Y δ hδ)
    have hXZ := trace_re_monotone_of_starOrder τ hpos (absolute_left_mul_gram_order X Z)
    change (τ (star (X * Z) * (X * Z))).re ≤
      (τ (‖X‖ ^ 2 • (star Z * Z))).re at hXZ
    rw [absolute_trace_real_smul] at hXZ
    have hbound : (τ (star (X * Z) * (X * Z))).re ≤ ‖X‖ ^ 2 * m :=
      hXZ.trans (mul_le_mul_of_nonneg_left hZ (sq_nonneg _))
    have hW : (τ (star W * W)).re = m + δ * n := by
      change (τ (star (absolutePositiveRoot Y δ) * absolutePositiveRoot Y δ)).re = _
      rw [absolute_positive_gram_eq Y δ hδ, map_add, Complex.add_re]
      rw [Algebra.algebraMap_eq_smul_one, absolute_trace_real_smul]
    have hprod : (X * Z) * W = X * Y := by
      change (X * (Y * absoluteInverseRoot Y δ)) * absolutePositiveRoot Y δ = _
      rw [← mul_assoc X Y, absolute_pairing_factorization X Y δ hδ]
    calc
      _ = ‖τ ((X * Z) * W)‖ := by rw [hprod]
      _ ≤ Real.sqrt (τ (star (X * Z) * (X * Z))).re *
          Real.sqrt (τ (star W * W)).re := hcs _ _
      _ ≤ Real.sqrt (‖X‖ ^ 2 * m) * Real.sqrt (m + δ * n) := by
        rw [hW]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hc : Continuous (fun δ : ℝ => ‖X‖ * Real.sqrt m * Real.sqrt (m + δ * n)) := by
    fun_prop
  have ht : Tendsto (fun δ : ℝ => ‖X‖ * Real.sqrt m * Real.sqrt (m + δ * n))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (‖X‖ * m)) := by
    have h : ContinuousWithinAt
        (fun δ : ℝ => ‖X‖ * Real.sqrt m * Real.sqrt (m + δ * n))
        (Set.Ioi (0 : ℝ)) 0 := hc.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, zero_mul, add_zero, mul_assoc,
      ← pow_two, Real.sq_sqrt hm] using h
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hreg δ hδ

end Parcet.Analysis
