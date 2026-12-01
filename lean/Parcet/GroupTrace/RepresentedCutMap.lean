import Parcet.GroupTrace.RepresentedTraceContinuity
import Parcet.Analysis.AbsolutePairingClosure
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The concrete represented cut and its two tracial endpoints

The finite output algebra carries its genuine Euclidean operator norm and
the unnormalized matrix trace.  Its trace pairing satisfies Cauchy--Schwarz
without a dimension factor.  Restricting the existing cut map to the closed
represented group algebra gives one continuous linear map with operator
constant `2` and tracial Hilbert constant `sqrt (N + 1)`.

All statements include empty finite matrix indices.  No interpolation
estimate, Fourier support condition, or endpoint bound is assumed.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators Matrix.L2OpNorm
open Parcet.Recovery

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

section FiniteMatrixTrace

variable {σ : Type*} [Fintype σ]

/-- The unnormalized matrix trace on the actual finite operator-normed algebra. -/
def finiteMatrixTraceCLM : Matrix σ σ ℂ →L[ℂ] ℂ :=
  (Matrix.traceLinearMap σ ℂ ℂ).toContinuousLinearMap

@[simp] theorem finiteMatrixTraceCLM_apply (X : Matrix σ σ ℂ) :
    finiteMatrixTraceCLM X = Matrix.trace X := rfl

/-- The trace quadratic form is exactly the entrywise Hilbert--Schmidt energy. -/
theorem finiteMatrixTraceCLM_star_mul_self (X : Matrix σ σ ℂ) :
    (finiteMatrixTraceCLM (star X * X)).re = frobeniusSq X := by
  change (Matrix.trace (X.conjTranspose * X)).re = frobeniusSq X
  simpa only [Matrix.conjTranspose_conjTranspose, frobeniusSq_conjTranspose]
    using (frobeniusSq_eq_trace X.conjTranspose).symm

theorem finiteMatrixTraceCLM_positive (X : Matrix σ σ ℂ) :
    0 ≤ (finiteMatrixTraceCLM (star X * X)).re := by
  rw [finiteMatrixTraceCLM_star_mul_self]
  exact frobeniusSq_nonneg X

/-- Complex bilinear trace Cauchy--Schwarz, with no matrix-size factor. -/
theorem finiteMatrixTraceCLM_cauchy_schwarz (X Y : Matrix σ σ ℂ) :
    ‖finiteMatrixTraceCLM (X * Y)‖ ≤
      Real.sqrt (finiteMatrixTraceCLM (star X * X)).re *
        Real.sqrt (finiteMatrixTraceCLM (star Y * Y)).re := by
  rw [finiteMatrixTraceCLM_star_mul_self, finiteMatrixTraceCLM_star_mul_self]
  have hX : (∑ p : σ × σ, ‖X p.1 p.2‖ ^ 2) = frobeniusSq X := by
    simp only [Fintype.sum_prod_type, Complex.sq_norm, frobeniusSq]
  have hY : (∑ p : σ × σ, ‖Y p.2 p.1‖ ^ 2) = frobeniusSq Y := by
    simp only [Fintype.sum_prod_type, Complex.sq_norm, frobeniusSq]
    exact Finset.sum_comm
  calc
    ‖finiteMatrixTraceCLM (X * Y)‖ =
        ‖∑ p : σ × σ, X p.1 p.2 * Y p.2 p.1‖ := by
      simp only [finiteMatrixTraceCLM_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ ∑ p : σ × σ, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
      simpa only [norm_mul] using
        (norm_sum_le Finset.univ (fun p : σ × σ => X p.1 p.2 * Y p.2 p.1))
    _ ≤ Real.sqrt (frobeniusSq X) * Real.sqrt (frobeniusSq Y) := by
      simpa only [hX, hY] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun p : σ × σ => ‖X p.1 p.2‖)
          (fun p : σ × σ => ‖Y p.2 p.1‖)

variable [DecidableEq σ]

/-- Package the finite matrix C-star algebra with its Euclidean operator norm.
This named structure avoids the unrelated pointwise function-algebra instances. -/
def finiteMatrixCStarAlgebra : CStarAlgebra (Matrix σ σ ℂ) where
  toNormedRing := Matrix.instL2OpNormedRing
  toStarRing := Matrix.instStarRing
  toCompleteSpace := inferInstance
  toCStarRing := Matrix.instCStarRing
  toNormedAlgebra := Matrix.instL2OpNormedAlgebra
  toStarModule := inferInstance

attribute [local instance] finiteMatrixCStarAlgebra

section Ordered

variable [PartialOrder (Matrix σ σ ℂ)] [StarOrderedRing (Matrix σ σ ℂ)]

/-- The finite output trace also has the proven operator--absolute-value bound. -/
theorem finiteMatrixTraceCLM_absolute_pairing (X Y : Matrix σ σ ℂ) :
    ‖finiteMatrixTraceCLM (X * Y)‖ ≤
      ‖X‖ * (finiteMatrixTraceCLM (CFC.sqrt (star Y * Y))).re := by
  exact Parcet.Analysis.absolute_trace_pairing
    (finiteMatrixTraceCLM (σ := σ)).toLinearMap
    finiteMatrixTraceCLM_positive finiteMatrixTraceCLM_cauchy_schwarz X Y

end Ordered
end FiniteMatrixTrace

section RepresentedCut

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable [Fintype ι] [DecidableEq ι]

attribute [local instance] Classical.propDecidable

/-- The actual operator cut, restricted to the represented C-star algebra. -/
def representedFreeCutMap (N : ℕ) :
    matrixActionRange (G := FreeGroup α) (ι := ι) →L[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ := by
  let f : matrixActionRange (G := FreeGroup α) (ι := ι) →ₗ[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ :=
    { toFun := fun T => freeRegularCut N (representedMatrix T)
      map_add' := fun T U => by
        simp only [representedMatrix_add, freeRegularCut_add]
      map_smul' := fun c T => by
        simp only [representedMatrix_smul, freeRegularCut_smul, RingHom.id_apply] }
  exact f.mkContinuous 2 (fun T => represented_freeCut_opNorm_bound N T)

/-- The restriction still extracts exactly the represented Fourier coefficients. -/
@[simp] theorem representedFreeCutMap_apply (N : ℕ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedFreeCutMap N T = freeRegularCut N (representedMatrix T) := rfl

/-- The concrete operator endpoint has constant two, independent of matrix size. -/
theorem representedFreeCutMap_opNorm_bound (N : ℕ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    ‖representedFreeCutMap N T‖ ≤ 2 * ‖T‖ := by
  rw [representedFreeCutMap_apply]
  exact represented_freeCut_opNorm_bound N T

theorem representedFreeCutMap_norm_le (N : ℕ) :
    ‖representedFreeCutMap (α := α) (ι := ι) N‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact representedFreeCutMap_opNorm_bound N

/-- The Hilbert endpoint for the same map, with the actual two traces. -/
theorem representedFreeCutMap_hilbert_sq_bound (N : ℕ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    (finiteMatrixTraceCLM
      (star (representedFreeCutMap N T) * representedFreeCutMap N T)).re ≤
      ((N + 1 : ℕ) : ℝ) * (representedTraceCLM (star T * T)).re := by
  rw [finiteMatrixTraceCLM_star_mul_self, representedFreeCutMap_apply,
    representedTraceCLM_apply, representedTrace_star_mul_self, Complex.ofReal_re]
  exact freeRegularCut_hilbert_energy_bound N (representedMatrix T)

/-- The concrete tracial Hilbert endpoint has constant `sqrt (N + 1)`. -/
theorem representedFreeCutMap_hilbert_bound (N : ℕ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    Real.sqrt (finiteMatrixTraceCLM
      (star (representedFreeCutMap N T) * representedFreeCutMap N T)).re ≤
      Real.sqrt ((N + 1 : ℕ) : ℝ) *
        Real.sqrt (representedTraceCLM (star T * T)).re := by
  calc
    _ ≤ Real.sqrt (((N + 1 : ℕ) : ℝ) *
        (representedTraceCLM (star T * T)).re) :=
      Real.sqrt_le_sqrt (representedFreeCutMap_hilbert_sq_bound N T)
    _ = _ := Real.sqrt_mul (Nat.cast_nonneg _) _

end RepresentedCut

end Parcet.GroupTrace
