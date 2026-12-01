import Parcet.GroupTrace.Regular
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Finite coordinate compression of complex Hilbert operators

An injective finite list of coordinates gives an actual linear isometric
inclusion into ell2. Its adjoint is coordinate restriction, so compression
is contractive in the Euclidean operator norm on finite matrices.

The finite index type may be empty. No group structure, countability,
amenability, or nonempty-index hypothesis is imposed on the ambient set.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators ENNReal Matrix.L2OpNorm

attribute [local instance] Classical.propDecidable

universe uΩ uA

variable {Ω : Type uΩ} {A : Type uA} [Fintype A]

private def finiteInclusionLinear (e : A → Ω) :
    EuclideanSpace ℂ A →ₗ[ℂ] GroupHilbert Ω where
  toFun x := ∑ a : A, x a • lp.single 2 (e a) (1 : ℂ)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

private theorem finiteInclusionLinear_apply (e : A → Ω) (x : EuclideanSpace ℂ A) :
    finiteInclusionLinear e x = ∑ a : A, x a •
      (lp.single 2 (e a) (1 : ℂ) : GroupHilbert Ω) := rfl

private theorem finiteInclusionLinear_basisFun (e : A → Ω) (a : A) :
    finiteInclusionLinear e (EuclideanSpace.basisFun A ℂ a) = lp.single 2 (e a) 1 := by
  simp [finiteInclusionLinear, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
    ite_smul]

omit [Fintype A] in
private theorem finiteCoordinate_orthonormal (e : A → Ω) (he : Function.Injective e) :
    Orthonormal ℂ (fun a : A => (lp.single 2 (e a) (1 : ℂ) : GroupHilbert Ω)) := by
  rw [orthonormal_iff_ite]
  intro a b
  simp [lp.inner_single_left, lp.single_apply, Pi.single_apply, he.eq_iff]

/-- Extension by zero on an injectively selected finite set of coordinates. -/
def finiteInclusion (e : A → Ω) (he : Function.Injective e) :
    EuclideanSpace ℂ A →ₗᵢ[ℂ] GroupHilbert Ω :=
  (finiteInclusionLinear e).isometryOfInner fun x y => by
    rw [finiteInclusionLinear_apply, finiteInclusionLinear_apply]
    rw [(finiteCoordinate_orthonormal e he).inner_sum]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Each standard Euclidean basis vector is sent to the corresponding ell2 delta. -/
@[simp] theorem finiteInclusion_basisFun (e : A → Ω) (he : Function.Injective e) (a : A) :
    finiteInclusion e he (EuclideanSpace.basisFun A ℂ a) = lp.single 2 (e a) 1 :=
  finiteInclusionLinear_basisFun e a

/-- The inclusion is the finite sum of coordinate deltas with the supplied coefficients. -/
theorem finiteInclusion_apply (e : A → Ω) (he : Function.Injective e)
    (x : EuclideanSpace ℂ A) :
    finiteInclusion e he x = ∑ a : A, x a • lp.single 2 (e a) (1 : ℂ) := rfl

/-- Evaluation on a selected coordinate recovers the original vector. -/
@[simp] theorem finiteInclusion_apply_at (e : A → Ω) (he : Function.Injective e)
    (x : EuclideanSpace ℂ A) (a : A) :
    finiteInclusion e he x (e a) = x a := by
  rw [finiteInclusion_apply]
  simp [lp.coeFn_sum, lp.coeFn_smul, lp.single_apply, Pi.single_apply, he.eq_iff]

/-- Finite coordinate restriction is the Hilbert-space adjoint of the inclusion. -/
def finiteRestriction (e : A → Ω) (he : Function.Injective e) :
    GroupHilbert Ω →L[ℂ] EuclideanSpace ℂ A :=
  ContinuousLinearMap.adjoint (finiteInclusion e he).toContinuousLinearMap

/-- The adjoint is exactly coordinate evaluation, with no extra normalization. -/
@[simp] theorem finiteRestriction_apply (e : A → Ω) (he : Function.Injective e)
    (ξ : GroupHilbert Ω) (a : A) :
    finiteRestriction e he ξ a = ξ (e a) := by
  have h := ContinuousLinearMap.adjoint_inner_right
    (finiteInclusion e he).toContinuousLinearMap (EuclideanSpace.basisFun A ℂ a) ξ
  simp only [LinearIsometry.coe_toContinuousLinearMap] at h
  rw [finiteInclusion_basisFun] at h
  simpa only [finiteRestriction, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, lp.inner_single_left,
    RCLike.inner_apply, map_one, one_mul, mul_one] using h

/-- The norm bound remains valid for an empty finite index type. -/
theorem norm_finiteInclusion_le (e : A → Ω) (he : Function.Injective e) :
    ‖(finiteInclusion e he).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

theorem norm_finiteRestriction_le (e : A → Ω) (he : Function.Injective e) :
    ‖finiteRestriction e he‖ ≤ 1 := by
  calc
    ‖finiteRestriction e he‖ = ‖(finiteInclusion e he).toContinuousLinearMap‖ :=
      ContinuousLinearMap.adjoint.norm_map _
    _ ≤ 1 := norm_finiteInclusion_le e he

theorem norm_finiteRestriction_apply_le (e : A → Ω) (he : Function.Injective e)
    (ξ : GroupHilbert Ω) : ‖finiteRestriction e he ξ‖ ≤ ‖ξ‖ := by
  calc
    ‖finiteRestriction e he ξ‖ ≤ ‖finiteRestriction e he‖ * ‖ξ‖ :=
      (finiteRestriction e he).le_opNorm ξ
    _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (norm_finiteRestriction_le e he) (norm_nonneg ξ)
    _ = ‖ξ‖ := one_mul _

/-- Compression of an actual bounded operator, as an operator on Euclidean space. -/
def finiteCompression (e : A → Ω) (he : Function.Injective e) (T : GroupOperator Ω) :
    EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A :=
  (finiteRestriction e he).comp (T.comp (finiteInclusion e he).toContinuousLinearMap)

@[simp] theorem finiteCompression_apply (e : A → Ω) (he : Function.Injective e)
    (T : GroupOperator Ω) (x : EuclideanSpace ℂ A) :
    finiteCompression e he T x = finiteRestriction e he (T (finiteInclusion e he x)) := rfl

theorem norm_finiteCompression_le (e : A → Ω) (he : Function.Injective e)
    (T : GroupOperator Ω) : ‖finiteCompression e he T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  calc
    ‖finiteCompression e he T x‖ ≤ ‖T (finiteInclusion e he x)‖ :=
      norm_finiteRestriction_apply_le e he _
    _ ≤ ‖T‖ * ‖finiteInclusion e he x‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by rw [LinearIsometry.norm_map]

/-- A generic entry formula for the Euclidean matrix equivalence. -/
theorem euclideanMatrix_entry
    (K : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (a b : A) :
    (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ)).symm K a b =
      K (EuclideanSpace.basisFun A ℂ b) a := by
  change LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun A ℂ)
    K.toLinearMap a b = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The finite matrix of a Hilbert-space compression. -/
def finiteCompressionMatrix (e : A → Ω) (he : Function.Injective e)
    (T : GroupOperator Ω) : Matrix A A ℂ :=
  (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ)).symm (finiteCompression e he T)

/-- Matrix entries are the actual ambient operator matrix coefficients. -/
@[simp] theorem finiteCompressionMatrix_apply (e : A → Ω) (he : Function.Injective e)
    (T : GroupOperator Ω) (a b : A) :
    finiteCompressionMatrix e he T a b = (T (lp.single 2 (e b) (1 : ℂ))) (e a) := by
  rw [finiteCompressionMatrix, euclideanMatrix_entry, finiteCompression_apply,
    finiteRestriction_apply, finiteInclusion_basisFun]

/-- Compression is contractive for the finite Euclidean operator norm. -/
theorem finiteCompressionMatrix_opNorm_le (e : A → Ω) (he : Function.Injective e)
    (T : GroupOperator Ω) : ‖finiteCompressionMatrix e he T‖ ≤ ‖T‖ := by
  rw [Matrix.cstar_norm_def, finiteCompressionMatrix, StarAlgEquiv.apply_symm_apply]
  exact norm_finiteCompression_le e he T

end Parcet.GroupTrace
