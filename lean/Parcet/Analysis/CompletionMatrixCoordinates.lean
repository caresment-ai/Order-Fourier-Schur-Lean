import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Topology.Algebra.Module.Equiv

/-! # Finite block coordinates commute with normed completion -/

noncomputable section
namespace Parcet.Analysis
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unique continuous extension of a linear map to both completions. -/
def completedLinearMap (T : E →L[ℂ] F) :
    UniformSpace.Completion E →L[ℂ] UniformSpace.Completion F :=
  ((UniformSpace.Completion.toComplL : F →L[ℂ] UniformSpace.Completion F).comp T).extend
    (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.toComplₗᵢ : E →ₗᵢ[ℂ] UniformSpace.Completion E).isometry.isUniformInducing

@[simp] theorem completedLinearMap_coe (T : E →L[ℂ] F) (x : E) :
    completedLinearMap T (x : UniformSpace.Completion E) = (T x : UniformSpace.Completion F) :=
  ContinuousLinearMap.extend_eq _ _ _ _ x

def completedBlockRead (entry : ι → ι → E →L[ℂ] F) :
    UniformSpace.Completion E →L[ℂ] Matrix ι ι (UniformSpace.Completion F) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j => completedLinearMap (entry i j)))

def completedBlockAssemble (insert : ι → ι → F →L[ℂ] E) :
    Matrix ι ι (UniformSpace.Completion F) →L[ℂ] UniformSpace.Completion E :=
  ∑ i : ι, ∑ j : ι, (completedLinearMap (insert i j)).comp
    ((ContinuousLinearMap.proj j :
      (ι → UniformSpace.Completion F) →L[ℂ] UniformSpace.Completion F).comp
        (ContinuousLinearMap.proj i :
          Matrix ι ι (UniformSpace.Completion F) →L[ℂ] ι → UniformSpace.Completion F))

omit [Fintype ι] [DecidableEq ι] in
theorem completedBlockRead_apply (entry : ι → ι → E →L[ℂ] F)
    (x : UniformSpace.Completion E) (i j : ι) :
    completedBlockRead entry x i j = completedLinearMap (entry i j) x := rfl

omit [DecidableEq ι] in
theorem completedBlockAssemble_apply (insert : ι → ι → F →L[ℂ] E)
    (Y : Matrix ι ι (UniformSpace.Completion F)) :
    completedBlockAssemble insert Y = ∑ i : ι, ∑ j : ι, completedLinearMap (insert i j) (Y i j) := by
  simp only [completedBlockAssemble, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

omit [Fintype ι] in
theorem completedBlock_entry_insert
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (h : ∀ i j r s (x : F), entry r s (insert i j x) =
      if r = i ∧ s = j then x else 0)
    (i j r s : ι) (x : UniformSpace.Completion F) :
    completedLinearMap (entry r s) (completedLinearMap (insert i j) x) =
      if r = i ∧ s = j then x else 0 := by
  apply isClosed_property (UniformSpace.Completion.denseRange_coe (α := F))
    (isClosed_eq ((completedLinearMap (entry r s)).continuous.comp
      (completedLinearMap (insert i j)).continuous) (by
        split_ifs <;> fun_prop)) _ x
  intro y
  change completedLinearMap (entry r s) (completedLinearMap (insert i j)
    (y : UniformSpace.Completion F)) = _
  rw [completedLinearMap_coe, completedLinearMap_coe, h]
  split_ifs <;> rfl

omit [DecidableEq ι] in
theorem completedBlock_reconstruction
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (h : ∀ x : E, (∑ i : ι, ∑ j : ι, insert i j (entry i j x)) = x)
    (x : UniformSpace.Completion E) :
    completedBlockAssemble insert (completedBlockRead entry x) = x := by
  apply isClosed_property (UniformSpace.Completion.denseRange_coe (α := E))
    (isClosed_eq ((completedBlockAssemble insert).continuous.comp
      (completedBlockRead entry).continuous) continuous_id) _ x
  intro y
  change completedBlockAssemble insert (completedBlockRead entry
    (y : UniformSpace.Completion E)) = _
  simp only [completedBlockAssemble_apply, completedBlockRead_apply, completedLinearMap_coe]
  change (∑ i : ι, ∑ j : ι,
    (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) (insert i j (entry i j y))) = _
  simpa only [map_sum] using congrArg
    (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) (h y)

theorem completedBlock_read_assemble
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (h : ∀ i j r s (x : F), entry r s (insert i j x) =
      if r = i ∧ s = j then x else 0)
    (Y : Matrix ι ι (UniformSpace.Completion F)) :
    completedBlockRead entry (completedBlockAssemble insert Y) = Y := by
  ext r s
  rw [completedBlockRead_apply, completedBlockAssemble_apply]
  simp only [map_sum, completedBlock_entry_insert entry insert h]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs
      simp [Ne.symm hjs]
    · simp
  · intro i _ hir
    simp [Ne.symm hir]
  · simp

/-- The complete carrier is the same linear and topological space as
    matrices over the complete scalar carrier. No matrix norm is imposed. -/
def completionMatrixCoordinates
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (hentry : ∀ i j r s (x : F), entry r s (insert i j x) =
      if r = i ∧ s = j then x else 0)
    (hreconstruct : ∀ x : E, (∑ i : ι, ∑ j : ι, insert i j (entry i j x)) = x) :
    UniformSpace.Completion E ≃L[ℂ] Matrix ι ι (UniformSpace.Completion F) :=
  ContinuousLinearEquiv.equivOfInverse (completedBlockRead entry) (completedBlockAssemble insert)
    (completedBlock_reconstruction entry insert hreconstruct)
    (completedBlock_read_assemble entry insert hentry)

end Parcet.Analysis
