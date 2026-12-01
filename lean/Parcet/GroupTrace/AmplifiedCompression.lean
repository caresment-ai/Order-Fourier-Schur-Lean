import Parcet.GroupTrace.HilbertCompression
import Parcet.GroupTrace.MatrixRepresentation
import Parcet.GroupTrace.TracePlancherel

/-!
# Finite compressions at every matrix level

The finite coordinate inclusion is amplified with the genuine Hilbert sum
norm and flattened over `A × ι`. Its adjoint is coordinate restriction.
Compression of an arbitrary bounded operator is contractive, including
empty finite index types. For matrices of regular group operators the
compressed entries are the Fourier coefficients at `e a * (e b)⁻¹`.

No support restriction is imposed on those group operators. This module
does not identify a tracial Lp completion or its canonical cb norm.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators Matrix.L2OpNorm

attribute [local instance] Classical.propDecidable

section HilbertCompression

variable {Ω A ι : Type*} [Fintype A] [Fintype ι]

/-- A column of a flattened finite Hilbert vector, with its Euclidean norm. -/
def finiteAmplifiedColumn (v : EuclideanSpace ℂ (A × ι)) (i : ι) :
    EuclideanSpace ℂ A :=
  (WithLp.equiv 2 (A → ℂ)).symm (fun a => v (a, i))

omit [Fintype A] [Fintype ι] in
@[simp] theorem finiteAmplifiedColumn_apply
    (v : EuclideanSpace ℂ (A × ι)) (i : ι) (a : A) :
    finiteAmplifiedColumn v i a = v (a, i) := rfl

/-- The coordinatewise inclusion, with the square-sum Hilbert norm at both ends. -/
def finiteAmplifiedInclusion (e : A → Ω) (he : Function.Injective e) :
    EuclideanSpace ℂ (A × ι) →ₗᵢ[ℂ] MatrixHilbert Ω ι where
  toFun v := (WithLp.equiv 2 (ι → GroupHilbert Ω)).symm
    (fun i => finiteInclusion e he (finiteAmplifiedColumn v i))
  map_add' v w := by
    apply PiLp.ext
    intro i
    change finiteInclusion e he (finiteAmplifiedColumn v i + finiteAmplifiedColumn w i) =
      finiteInclusion e he (finiteAmplifiedColumn v i) +
        finiteInclusion e he (finiteAmplifiedColumn w i)
    exact map_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    intro i
    change finiteInclusion e he (c • finiteAmplifiedColumn v i) =
      c • finiteInclusion e he (finiteAmplifiedColumn v i)
    exact map_smul _ _ _
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ i : ι, ‖finiteInclusion e he (finiteAmplifiedColumn v i)‖ ^ 2) =
      ∑ p : A × ι, ‖v p‖ ^ 2
    simp only [WithLp.equiv_symm_pi_apply, LinearIsometry.norm_map,
      PiLp.norm_sq_eq_of_L2, finiteAmplifiedColumn_apply]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm (f := fun (i : ι) (a : A) => ‖v (a, i)‖ ^ 2)

@[simp] theorem finiteAmplifiedInclusion_apply (e : A → Ω) (he : Function.Injective e)
    (v : EuclideanSpace ℂ (A × ι)) (i : ι) :
    finiteAmplifiedInclusion e he v i =
      finiteInclusion e he (finiteAmplifiedColumn v i) := rfl

/-- A flattened coordinate basis vector becomes a single block delta. -/
theorem finiteAmplifiedInclusion_basisFun (e : A → Ω) (he : Function.Injective e)
    (a : A) (i : ι) :
    finiteAmplifiedInclusion e he (EuclideanSpace.basisFun (A × ι) ℂ (a, i)) =
      matrixHilbertSingle i (lp.single 2 (e a) (1 : ℂ)) := by
  classical
  apply PiLp.ext
  intro j
  rw [finiteAmplifiedInclusion_apply]
  by_cases hji : j = i
  · subst j
    have hc : finiteAmplifiedColumn (EuclideanSpace.basisFun (A × ι) ℂ (a, i)) i =
        EuclideanSpace.basisFun A ℂ a := by
      apply PiLp.ext
      intro b
      simp [finiteAmplifiedColumn_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single_apply]
    rw [hc, finiteInclusion_basisFun]
    simp [matrixHilbertSingle]
  · have hc : finiteAmplifiedColumn (EuclideanSpace.basisFun (A × ι) ℂ (a, i)) j = 0 := by
      apply PiLp.ext
      intro b
      simp [finiteAmplifiedColumn_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single_apply, hji]
    rw [hc, map_zero]
    simp [matrixHilbertSingle, hji]

/-- The adjoint of the amplified coordinate inclusion. -/
def finiteAmplifiedRestriction (e : A → Ω) (he : Function.Injective e) :
    MatrixHilbert Ω ι →L[ℂ] EuclideanSpace ℂ (A × ι) :=
  (finiteAmplifiedInclusion (ι := ι) e he).toContinuousLinearMap.adjoint

/-- The adjoint restricts exactly to the selected block coordinates. -/
@[simp] theorem finiteAmplifiedRestriction_apply (e : A → Ω) (he : Function.Injective e)
    (v : MatrixHilbert Ω ι) (a : A) (i : ι) :
    finiteAmplifiedRestriction e he v (a, i) = v i (e a) := by
  classical
  calc
    finiteAmplifiedRestriction e he v (a, i) =
        @inner ℂ _ _ (EuclideanSpace.basisFun (A × ι) ℂ (a, i))
          (finiteAmplifiedRestriction e he v) := by
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    _ = @inner ℂ _ _
        (finiteAmplifiedInclusion e he (EuclideanSpace.basisFun (A × ι) ℂ (a, i))) v :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = @inner ℂ _ _ (lp.single 2 (e a) (1 : ℂ)) (v i) := by
      rw [finiteAmplifiedInclusion_basisFun, matrixHilbertSingle_inner_left]
    _ = v i (e a) := by simp [lp.inner_single_left]

/-- This operator-norm estimate remains valid when the finite domain is zero. -/
theorem norm_finiteAmplifiedInclusion_le (e : A → Ω) (he : Function.Injective e) :
    ‖(finiteAmplifiedInclusion (ι := ι) e he).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, one_mul]
  exact le_rfl

theorem norm_finiteAmplifiedRestriction_le (e : A → Ω) (he : Function.Injective e) :
    ‖finiteAmplifiedRestriction (ι := ι) e he‖ ≤ 1 := by
  rw [finiteAmplifiedRestriction, LinearIsometryEquiv.norm_map]
  exact norm_finiteAmplifiedInclusion_le e he

theorem finiteAmplifiedRestriction_norm_le (e : A → Ω) (he : Function.Injective e)
    (v : MatrixHilbert Ω ι) : ‖finiteAmplifiedRestriction e he v‖ ≤ ‖v‖ := by
  calc
    ‖finiteAmplifiedRestriction e he v‖ ≤ ‖finiteAmplifiedRestriction e he‖ * ‖v‖ :=
      (finiteAmplifiedRestriction e he).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
      (norm_finiteAmplifiedRestriction_le e he) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- Compression by the actual isometric inclusion and its Hilbert adjoint. -/
def finiteAmplifiedCompression (e : A → Ω) (he : Function.Injective e)
    (T : MatrixOperator Ω ι) :
    EuclideanSpace ℂ (A × ι) →L[ℂ] EuclideanSpace ℂ (A × ι) :=
  (finiteAmplifiedRestriction e he).comp
    (T.comp (finiteAmplifiedInclusion e he).toContinuousLinearMap)

theorem norm_finiteAmplifiedCompression_le (e : A → Ω) (he : Function.Injective e)
    (T : MatrixOperator Ω ι) : ‖finiteAmplifiedCompression e he T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  change ‖finiteAmplifiedRestriction e he (T (finiteAmplifiedInclusion e he v))‖ ≤ _
  calc
    ‖finiteAmplifiedRestriction e he (T (finiteAmplifiedInclusion e he v))‖ ≤
        ‖T (finiteAmplifiedInclusion e he v)‖ := finiteAmplifiedRestriction_norm_le e he _
    _ ≤ ‖T‖ * ‖finiteAmplifiedInclusion e he v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [LinearIsometry.norm_map]

/-- The flattened matrix of the finite Hilbert compression. -/
def finiteAmplifiedCompressionMatrix (e : A → Ω) (he : Function.Injective e)
    (T : MatrixOperator Ω ι) : Matrix (A × ι) (A × ι) ℂ := by
  classical
  exact (Matrix.toEuclideanCLM (n := A × ι) (𝕜 := ℂ)).symm
    (finiteAmplifiedCompression e he T)

@[simp] theorem toEuclideanCLM_finiteAmplifiedCompressionMatrix
    (e : A → Ω) (he : Function.Injective e) (T : MatrixOperator Ω ι) :
    (Matrix.toEuclideanCLM (n := A × ι) (𝕜 := ℂ)) (finiteAmplifiedCompressionMatrix e he T) =
      finiteAmplifiedCompression e he T := by
  classical
  exact (Matrix.toEuclideanCLM (n := A × ι) (𝕜 := ℂ)).apply_symm_apply _

/-- The matrix norm here is the Euclidean operator norm, uniformly in both finite indices. -/
theorem norm_finiteAmplifiedCompressionMatrix_le (e : A → Ω) (he : Function.Injective e)
    (T : MatrixOperator Ω ι) : ‖finiteAmplifiedCompressionMatrix e he T‖ ≤ ‖T‖ := by
  classical
  rw [Matrix.cstar_norm_def, toEuclideanCLM_finiteAmplifiedCompressionMatrix]
  exact norm_finiteAmplifiedCompression_le e he T

/-- Every matrix entry is the corresponding block-delta coefficient of the original operator. -/
theorem finiteAmplifiedCompressionMatrix_apply (e : A → Ω) (he : Function.Injective e)
    (T : MatrixOperator Ω ι) (a b : A) (i j : ι) :
    finiteAmplifiedCompressionMatrix e he T (a, i) (b, j) =
      (T (matrixHilbertSingle j (lp.single 2 (e b) (1 : ℂ)))) i (e a) := by
  classical
  have hentry : finiteAmplifiedCompressionMatrix e he T (a, i) (b, j) =
      (finiteAmplifiedCompression e he T
        (EuclideanSpace.basisFun (A × ι) ℂ (b, j))) (a, i) := by
    change LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (A × ι) ℂ)
      (finiteAmplifiedCompression e he T).toLinearMap (a, i) (b, j) = _
    rw [LinearMap.toMatrixOrthonormal_apply_apply]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hentry]
  change finiteAmplifiedRestriction e he
    (T (finiteAmplifiedInclusion e he (EuclideanSpace.basisFun (A × ι) ℂ (b, j))))
      (a, i) = _
  rw [finiteAmplifiedRestriction_apply, finiteAmplifiedInclusion_basisFun]

end HilbertCompression

section GroupCompression

variable {G A ι : Type*} [Group G] [Fintype A] [Fintype ι]

/-- Concrete compressed entries of an arbitrary matrix of bounded regular group operators. -/
theorem finiteAmplifiedCompressionMatrix_matrixAction
    (e : A → G) (he : Function.Injective e)
    (X : Matrix ι ι (groupVonNeumann G)) (a b : A) (i j : ι) :
    finiteAmplifiedCompressionMatrix e he (matrixAction X) (a, i) (b, j) =
      ((X i j : GroupOperator G) (lp.single 2 (e b) (1 : ℂ))) (e a) := by
  classical
  rw [finiteAmplifiedCompressionMatrix_apply, matrixAction_single_apply]

/-- The full input operator gives the `xy⁻¹` coefficient; no truncation is introduced. -/
theorem finiteAmplifiedCompressionMatrix_fourierCoefficient
    (e : A → G) (he : Function.Injective e)
    (X : Matrix ι ι (groupVonNeumann G)) (a b : A) (i j : ι) :
    finiteAmplifiedCompressionMatrix e he (matrixAction X) (a, i) (b, j) =
      fourierCoefficient (X i j) (e a * (e b)⁻¹) := by
  classical
  rw [finiteAmplifiedCompressionMatrix_matrixAction, groupVN_matrix]
  rfl

end GroupCompression

end Parcet.GroupTrace
