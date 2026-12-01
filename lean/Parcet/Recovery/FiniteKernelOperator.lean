import Parcet.Recovery.FiniteKernelMatrixEmbedding
import Parcet.Recovery.SchattenOperatorComparison
import Parcet.GroupTrace.HilbertCompression
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Actual Hilbert operators of finitely supported kernels

A finite kernel acts on ell2 by its finite sum of coordinate rank-one
operators. Its matrix coefficients are exactly the original kernel.
The representation factors through every finite set containing the
kernel support, and its operator norm is bounded by the concrete S4 norm.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace
open scoped BigOperators Matrix Matrix.L2OpNorm

attribute [local instance] Classical.propDecidable

variable {I : Type*}

/-- The coordinate matrix coefficient of an actual bounded ell2 operator. -/
def kernelOperatorCoefficient (i j : I) : GroupOperator I →L[ℂ] ℂ := by
  classical
  exact (innerSL ℂ (lp.single 2 i (1 : ℂ))).comp
    (ContinuousLinearMap.apply ℂ (GroupHilbert I) (lp.single 2 j (1 : ℂ)))

@[simp] theorem kernelOperatorCoefficient_apply (i j : I) (T : GroupOperator I) :
    kernelOperatorCoefficient i j T = (T (lp.single 2 j (1 : ℂ))) i := by
  classical
  simp [kernelOperatorCoefficient, lp.inner_single_left]

theorem kernelOperatorCoefficient_norm_bound (i j : I) (T : GroupOperator I) :
    ‖kernelOperatorCoefficient i j T‖ ≤ ‖T‖ := by
  rw [kernelOperatorCoefficient_apply]
  calc
    ‖(T (lp.single 2 j (1 : ℂ))) i‖ ≤ ‖T (lp.single 2 j (1 : ℂ))‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ i
    _ ≤ ‖T‖ * ‖(lp.single 2 j (1 : ℂ) : GroupHilbert I)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp [lp.norm_single]

theorem kernelOperatorCoefficient_opNorm_le (i j : I) :
    ‖kernelOperatorCoefficient i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using kernelOperatorCoefficient_norm_bound i j T

/-- Matrix coefficients determine an actual bounded operator on ell2. -/
theorem kernelOperator_ext {T U : GroupOperator I}
    (h : ∀ i j, kernelOperatorCoefficient i j T = kernelOperatorCoefficient i j U) :
    T = U := by
  classical
  apply lp.ext_continuousLinearMap (by simp : (2 : ENNReal) ≠ ⊤)
  intro j
  apply ContinuousLinearMap.ext
  intro c
  apply lp.ext
  funext i
  change (T (lp.single 2 j c)) i = (U (lp.single 2 j c)) i
  have hc : (lp.single 2 j c : GroupHilbert I) = c • lp.single 2 j (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using
      (lp.single_smul (E := fun _ : I => ℂ) 2 j c (1 : ℂ))
  rw [hc, map_smul, map_smul]
  change c * (T (lp.single 2 j (1 : ℂ))) i = c * (U (lp.single 2 j (1 : ℂ))) i
  exact congrArg (c * ·) (by simpa only [kernelOperatorCoefficient_apply] using h i j)

/-- A single matrix unit on the ambient ell2 space. -/
def kernelCoordinateRankOne (i j : I) : GroupOperator I := by
  classical
  exact (lp.singleContinuousLinearMap ℂ (fun _ : I => ℂ) 2 i).comp
    (innerSL ℂ (lp.single 2 j (1 : ℂ)))

theorem kernelCoordinateRankOne_apply (i j : I) (ξ : GroupHilbert I) :
    kernelCoordinateRankOne i j ξ = lp.single 2 i (ξ j) := by
  classical
  simp [kernelCoordinateRankOne, lp.inner_single_left]

/-- The literal finite kernel action, bundled as a complex linear map. -/
def finiteKernelOperator : FiniteKernel I →ₗ[ℂ] GroupOperator I :=
  Finsupp.linearCombination ℂ (fun p : I × I => kernelCoordinateRankOne p.1 p.2)

@[simp] theorem finiteKernelOperator_coefficient (X : FiniteKernel I) (i j : I) :
    kernelOperatorCoefficient i j (finiteKernelOperator X) = X (i, j) := by
  classical
  rw [finiteKernelOperator, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, kernelOperatorCoefficient_apply,
    kernelCoordinateRankOne_apply, lp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · rintro ⟨a, b⟩ _ hp
    by_cases ha : a = i
    · subst a
      have hb : b ≠ j := by intro hb; exact hp (Prod.ext rfl hb)
      simp [Pi.single_apply, hb, Ne.symm hb]
    · simp [Pi.single_apply, ha, Ne.symm ha]
  · intro hp
    simp [Finsupp.not_mem_support_iff.mp hp]

/-- A finite matrix acts between coordinate restriction and zero extension. -/
def finiteSetKernelOperator (s : Finset I) (X : Matrix s s ℂ) : GroupOperator I :=
  (finiteInclusion Subtype.val Subtype.val_injective).toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (n := s) (𝕜 := ℂ) X).comp
      (finiteRestriction Subtype.val Subtype.val_injective))

theorem finiteInclusion_finset_off (s : Finset I) (x : EuclideanSpace ℂ s)
    (i : I) (hi : i ∉ s) : finiteInclusion Subtype.val Subtype.val_injective x i = 0 := by
  rw [finiteInclusion_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hia : i ≠ (a : I) := by intro h; exact hi (h.symm ▸ a.property)
  simp [lp.single_apply, Pi.single_eq_of_ne hia]

theorem finiteRestriction_finset_delta (s : Finset I) (j : s) :
    finiteRestriction Subtype.val Subtype.val_injective
      (lp.single 2 (j : I) (1 : ℂ)) = EuclideanSpace.basisFun s ℂ j := by
  ext b
  simp only [finiteRestriction_apply, lp.single_apply, Pi.single_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  simp [Subtype.ext_iff]

theorem finiteRestriction_finset_delta_off (s : Finset I) (j : I) (hj : j ∉ s) :
    finiteRestriction (Subtype.val : s → I) Subtype.val_injective
      (lp.single 2 j (1 : ℂ)) = 0 := by
  ext b
  rw [finiteRestriction_apply]
  have hbj : (b : I) ≠ j := by intro h; exact hj (h ▸ b.property)
  simp [lp.single_apply, Pi.single_eq_of_ne hbj]

theorem finiteSetKernelOperator_coefficient (s : Finset I) (X : Matrix s s ℂ) (i j : I) :
    kernelOperatorCoefficient i j (finiteSetKernelOperator s X) =
      if hi : i ∈ s then if hj : j ∈ s then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rw [kernelOperatorCoefficient_apply]
  change finiteInclusion Subtype.val Subtype.val_injective
    (Matrix.toEuclideanCLM (n := s) (𝕜 := ℂ) X
      (finiteRestriction Subtype.val Subtype.val_injective (lp.single 2 j (1 : ℂ)))) i = _
  by_cases hi : i ∈ s
  · rw [dif_pos hi]
    change finiteInclusion Subtype.val Subtype.val_injective _ ((⟨i, hi⟩ : s) : I) = _
    rw [finiteInclusion_apply_at]
    by_cases hj : j ∈ s
    · rw [dif_pos hj, finiteRestriction_finset_delta s (⟨j, hj⟩ : s)]
      change (Matrix.toEuclideanLin X (EuclideanSpace.basisFun s ℂ ⟨j, hj⟩)) ⟨i, hi⟩ = _
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
    · rw [dif_neg hj, finiteRestriction_finset_delta_off s j hj, map_zero]
      rfl
  · rw [dif_neg hi, finiteInclusion_finset_off s _ i hi]

/-- Any finite containing set gives the same actual Hilbert operator. -/
theorem finiteKernelOperator_eq_finiteSet {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) :
    finiteKernelOperator X = finiteSetKernelOperator s (finiteKernelMatrix s X) := by
  apply kernelOperator_ext
  intro i j
  rw [finiteKernelOperator_coefficient, finiteSetKernelOperator_coefficient]
  by_cases hi : i ∈ s
  · rw [dif_pos hi]
    by_cases hj : j ∈ s
    · rw [dif_pos hj]
      rfl
    · rw [dif_neg hj]
      exact hX.zero_off_column i j hj
  · rw [dif_neg hi]
    exact hX.zero_off_row i j hi

theorem finiteSetKernelOperator_norm_le (s : Finset I) (X : Matrix s s ℂ) :
    ‖finiteSetKernelOperator s X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  change ‖finiteInclusion Subtype.val Subtype.val_injective
    (Matrix.toEuclideanCLM (n := s) (𝕜 := ℂ) X
      (finiteRestriction Subtype.val Subtype.val_injective ξ))‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact ((Matrix.toEuclideanCLM (n := s) (𝕜 := ℂ) X).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left
      (norm_finiteRestriction_apply_le Subtype.val Subtype.val_injective ξ) (norm_nonneg _))

/-- The actual finite-kernel action is contractive from S4 into the operator norm. -/
theorem finiteKernelOperator_norm_le (X : FiniteKernel I) :
    ‖finiteKernelOperator X‖ ≤ finiteKernelFourNorm X := by
  rw [finiteKernelOperator_eq_finiteSet (finiteKernelSupported_coordinates X)]
  exact (finiteSetKernelOperator_norm_le _ _).trans (matrix_opNorm_le_schattenFour _)

theorem finiteSetKernelOperator_isCompact (s : Finset I) (X : Matrix s s ℂ) :
    IsCompactOperator (finiteSetKernelOperator s X) := by
  have hR : IsCompactOperator (finiteRestriction (Subtype.val : s → I) Subtype.val_injective) := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact
      (finiteRestriction (Subtype.val : s → I) Subtype.val_injective).toLinearMap zero_lt_one).mpr
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, ?_⟩
    rintro y ⟨ξ, hξ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hξ ⊢
    exact (norm_finiteRestriction_apply_le Subtype.val Subtype.val_injective ξ).trans hξ
  exact (hR.clm_comp (Matrix.toEuclideanCLM (n := s) (𝕜 := ℂ) X)).clm_comp
    (finiteInclusion Subtype.val Subtype.val_injective).toContinuousLinearMap

theorem finiteKernelOperator_isCompact (X : FiniteKernel I) :
    IsCompactOperator (finiteKernelOperator X) := by
  rw [finiteKernelOperator_eq_finiteSet (finiteKernelSupported_coordinates X)]
  exact finiteSetKernelOperator_isCompact _ _

theorem finiteKernelOperator_injective : Function.Injective (finiteKernelOperator (I := I)) := by
  intro X Y h
  ext p
  simpa only [finiteKernelOperator_coefficient] using
    congrArg (kernelOperatorCoefficient p.1 p.2) h

end Parcet.Recovery
