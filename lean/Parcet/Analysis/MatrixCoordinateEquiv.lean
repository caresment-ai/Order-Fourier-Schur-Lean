import Parcet.Analysis.CompletionMatrixCoordinates

/-! # Finite matrix coordinates from continuous entry and insertion maps -/

noncomputable section
namespace Parcet.Analysis

open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Apply a scalar continuous equivalence in every matrix entry. -/
noncomputable def matrixMapContinuousLinearEquiv (e : E ≃L[ℂ] F) :
    Matrix ι ι E ≃L[ℂ] Matrix ι ι F :=
  ContinuousLinearEquiv.piCongrRight (fun _ : ι =>
    ContinuousLinearEquiv.piCongrRight (fun _ : ι => e))

omit [DecidableEq ι] in
/-- Evaluate a finite matrix reconstruction after exchanging its two indices. -/
theorem continuousLinearMap_matrix_sum_comm (L : E →L[ℂ] ℂ)
    (U : ι → ι → E) (x : E) (h : (∑ i, ∑ j, U i j) = x) :
    (∑ i, ∑ j, L (U j i)) = L x := by
  rw [Finset.sum_comm]
  simpa only [map_sum] using congrArg L h

omit [DecidableEq ι] in
/-- Literal dual pullbacks reconstruct whenever their bounded matrix units do. -/
theorem closedDual_matrixUnit_reconstruction
    (D : Submodule ℂ (E →L[ℂ] ℂ)) (D₀ : Submodule ℂ (F →L[ℂ] ℂ))
    (entry : ι → ι → D →L[ℂ] D₀) (insert : ι → ι → D₀ →L[ℂ] D)
    (read : ι → ι → E → F) (write : ι → ι → F → E)
    (hentry : ∀ i j (f : D) (X : F),
      (entry i j f : F →L[ℂ] ℂ) X = (f : E →L[ℂ] ℂ) (write j i X))
    (hinsert : ∀ i j (f : D₀) (X : E),
      (insert i j f : E →L[ℂ] ℂ) X = (f : F →L[ℂ] ℂ) (read j i X))
    (hbounded : ∀ X : E, (∑ i, ∑ j, write i j (read i j X)) = X) (f : D) :
    (∑ i, ∑ j, insert i j (entry i j f)) = f := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro X
  simp only [Submodule.coe_sum, ContinuousLinearMap.sum_apply, hinsert, hentry]
  exact continuousLinearMap_matrix_sum_comm (f : E →L[ℂ] ℂ)
    (fun i j => write i j (read i j X)) X (hbounded X)

/-- Collect the entries in the ordinary finite product topology. -/
noncomputable def blockCoordinateMap (entry : ι → ι → E →L[ℂ] F) : E →L[ℂ] Matrix ι ι F :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (entry i))

/-- Reconstruct a vector by summing its inserted entries. -/
noncomputable def blockReconstructionMap (insert : ι → ι → F →L[ℂ] E) : Matrix ι ι F →L[ℂ] E :=
  ∑ i, ∑ j, (insert i j).comp
    ((ContinuousLinearMap.proj j : (ι → F) →L[ℂ] F).comp
      (ContinuousLinearMap.proj i : Matrix ι ι F →L[ℂ] (ι → F)))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem blockCoordinateMap_apply (entry : ι → ι → E →L[ℂ] F)
    (x : E) (i j : ι) : blockCoordinateMap entry x i j = entry i j x := rfl

omit [DecidableEq ι] in
theorem blockReconstructionMap_apply (insert : ι → ι → F →L[ℂ] E) (X : Matrix ι ι F) :
    blockReconstructionMap insert X = ∑ i, ∑ j, insert i j (X i j) := by
  simp only [blockReconstructionMap, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

theorem blockCoordinateMap_reconstruction
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (hentry : ∀ i j k l (x : F), entry i j (insert k l x) =
      if i = k ∧ j = l then x else 0) (X : Matrix ι ι F) :
    blockCoordinateMap entry (blockReconstructionMap insert X) = X := by
  ext i j
  rw [blockCoordinateMap_apply, blockReconstructionMap_apply]
  simp only [map_sum, hentry]
  simp [ite_and]

omit [DecidableEq ι] in
theorem blockReconstructionMap_coordinates
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (hreconstruct : ∀ x : E, (∑ i, ∑ j, insert i j (entry i j x)) = x) (x : E) :
    blockReconstructionMap insert (blockCoordinateMap entry x) = x := by
  simpa only [blockReconstructionMap_apply, blockCoordinateMap_apply] using hreconstruct x

/-- The two matrix-unit identities give an equivalence onto every matrix of entries. -/
noncomputable def matrixCoordinateEquiv
    (entry : ι → ι → E →L[ℂ] F) (insert : ι → ι → F →L[ℂ] E)
    (hentry : ∀ i j k l (x : F), entry i j (insert k l x) =
      if i = k ∧ j = l then x else 0)
    (hreconstruct : ∀ x : E, (∑ i, ∑ j, insert i j (entry i j x)) = x) :
    E ≃L[ℂ] Matrix ι ι F :=
  ContinuousLinearEquiv.equivOfInverse (blockCoordinateMap entry) (blockReconstructionMap insert)
    (blockReconstructionMap_coordinates entry insert hreconstruct)
    (blockCoordinateMap_reconstruction entry insert hentry)

end Parcet.Analysis
