import Parcet.Analysis.TraceDensitySpace
import Parcet.Recovery.BlockIsometryTraceEndpoint

/-!
# Finite trace densities and the genuine matrix-algebra dual

The bounded matrix algebra has its Euclidean operator norm throughout.
Every continuous functional on that algebra is represented by a unique
trace density. Its existing dual norm is the actual absolute trace.
All statements include the empty matrix algebra.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance finiteTraceDensitySpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance finiteTraceDensityStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ordinary dual functional `X ↦ Tr(YX)` on the operator-normed algebra. -/
def finiteTraceDensityFunctional (Y : Matrix n n ℂ) :
    (Matrix n n ℂ) →L[ℂ] ℂ :=
  traceDensityFunctional (finiteMatrixTraceCLM (σ := n)) Y

@[simp] theorem finiteTraceDensityFunctional_apply (Y X : Matrix n n ℂ) :
    finiteTraceDensityFunctional Y X = Matrix.trace (Y * X) := rfl

theorem finiteTraceDensityFunctional_norm (Y : Matrix n n ℂ) :
    ‖finiteTraceDensityFunctional Y‖ = finiteMatrixAbsoluteTrace Y :=
  norm_traceDensityFunctional (finiteMatrixTraceCLM (σ := n))
    finiteMatrixTraceCLM_positive Matrix.trace_mul_comm
    finiteMatrixTraceCLM_cauchy_schwarz Y

omit [DecidableEq n] in
theorem finiteMatrixTraceCLM_faithful (Y : Matrix n n ℂ)
    (hY : finiteMatrixTraceCLM (star Y * Y) = 0) : Y = 0 := by
  apply (frobeniusSq_eq_zero_iff Y).mp
  rw [← finiteMatrixTraceCLM_star_mul_self, hY, Complex.zero_re]

theorem finiteTraceDensityFunctional_injective :
    Function.Injective (finiteTraceDensityFunctional (n := n)) :=
  traceDensityLinearMap_injective (finiteMatrixTraceCLM (σ := n))
    Matrix.trace_mul_comm finiteMatrixTraceCLM_faithful

/-- Matrix units give every functional its explicit trace density. -/
theorem finiteTraceDensityFunctional_surjective :
    Function.Surjective (finiteTraceDensityFunctional (n := n)) := by
  intro f
  let Y : Matrix n n ℂ := fun i j => f (Matrix.stdBasisMatrix j i 1)
  refine ⟨Y, ?_⟩
  ext X
  have hX : X = ∑ i, ∑ j, X i j • Matrix.stdBasisMatrix i j 1 := by
    simpa only [Matrix.smul_stdBasisMatrix, smul_eq_mul, mul_one] using
      Matrix.matrix_eq_sum_stdBasisMatrix X
  calc
    finiteTraceDensityFunctional Y X = ∑ i, ∑ j,
        f (Matrix.stdBasisMatrix j i 1) * X j i := by
      simp only [finiteTraceDensityFunctional_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Y]
    _ = ∑ i, ∑ j, X i j * f (Matrix.stdBasisMatrix i j 1) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = f (∑ i, ∑ j, X i j • Matrix.stdBasisMatrix i j 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = f X := congrArg f hX.symm

/-- An independent dual realization of the finite trace-class endpoint.
The source here still carries its original operator norm; the equivalence
is algebraic, and its target norm is identified by the next theorem. -/
def finiteTraceDensityEquiv : Matrix n n ℂ ≃ₗ[ℂ] ((Matrix n n ℂ) →L[ℂ] ℂ) :=
  LinearEquiv.ofBijective (traceDensityLinearMap (finiteMatrixTraceCLM (σ := n)))
    ⟨finiteTraceDensityFunctional_injective, finiteTraceDensityFunctional_surjective⟩

theorem finiteTraceDensityEquiv_norm (Y : Matrix n n ℂ) :
    ‖finiteTraceDensityEquiv Y‖ = finiteMatrixAbsoluteTrace Y :=
  finiteTraceDensityFunctional_norm Y

theorem finiteMatrixAbsoluteTrace_add_le (X Y : Matrix n n ℂ) :
    finiteMatrixAbsoluteTrace (X + Y) ≤
      finiteMatrixAbsoluteTrace X + finiteMatrixAbsoluteTrace Y := by
  rw [← finiteTraceDensityEquiv_norm, map_add,
    ← finiteTraceDensityEquiv_norm, ← finiteTraceDensityEquiv_norm]
  exact norm_add_le _ _

theorem finiteMatrixAbsoluteTrace_smul (c : ℂ) (X : Matrix n n ℂ) :
    finiteMatrixAbsoluteTrace (c • X) = ‖c‖ * finiteMatrixAbsoluteTrace X := by
  calc
    _ = ‖finiteTraceDensityEquiv (c • X)‖ := (finiteTraceDensityEquiv_norm _).symm
    _ = ‖c • finiteTraceDensityEquiv X‖ := by rw [map_smul]
    _ = ‖c‖ * ‖finiteTraceDensityEquiv X‖ := norm_smul c (finiteTraceDensityEquiv X)
    _ = _ := by rw [finiteTraceDensityEquiv_norm]

theorem finiteMatrixAbsoluteTrace_eq_zero_iff (X : Matrix n n ℂ) :
    finiteMatrixAbsoluteTrace X = 0 ↔ X = 0 := by
  rw [← finiteTraceDensityEquiv_norm]
  exact (ContinuousLinearMap.opNorm_zero_iff (finiteTraceDensityEquiv X)).trans
    (finiteTraceDensityEquiv (n := n)).map_eq_zero_iff

/-- In finite dimension the trace-density closure is the whole operator dual. -/
theorem finiteTraceDensityClosedSubmodule_eq_top :
    traceDensityClosedSubmodule (finiteMatrixTraceCLM (σ := n)) = ⊤ := by
  apply top_unique
  intro f _
  rcases finiteTraceDensityFunctional_surjective f with ⟨Y, rfl⟩
  exact Submodule.le_topologicalClosure _ ⟨Y, rfl⟩

end Parcet.Recovery
