import Parcet.Analysis.CompletionMatrixCoordinates
import Parcet.Recovery.FiniteKernelBlockNorms
import Parcet.Recovery.CanonicalSchurOperatorEmbedding

/-! # Global Schatten 4 carriers as actual matrices of scalar operators -/

noncomputable section
namespace Parcet.Recovery
open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I : Type*} {n : ℕ}

noncomputable def finiteKernelSchattenFourBlockEntry (i j : Fin n) :
    FiniteKernelSchattenFour (I × Fin n) →L[ℂ] FiniteKernelSchattenFour I :=
  (((finiteKernelSchattenFourLinearEquiv (I := I)).symm.toLinearMap.comp
    (finiteKernelBlockEntry i j)).comp
      (finiteKernelSchattenFourLinearEquiv (I := I × Fin n)).toLinearMap).mkContinuous 1
    (fun X => by simpa only [one_mul] using
      finiteKernelBlockEntry_fourNorm_le i j (finiteKernelSchattenFourLinearEquiv X))

noncomputable def finiteKernelSchattenFourBlockInsert (i j : Fin n) :
    FiniteKernelSchattenFour I →L[ℂ] FiniteKernelSchattenFour (I × Fin n) :=
  (((finiteKernelSchattenFourLinearEquiv (I := I × Fin n)).symm.toLinearMap.comp
    (finiteKernelBlockInsert i j)).comp
      (finiteKernelSchattenFourLinearEquiv (I := I)).toLinearMap).mkContinuous 1
    (fun X => by simpa only [one_mul] using
      (finiteKernelBlockInsert_fourNorm i j (finiteKernelSchattenFourLinearEquiv X)).le)

private theorem finiteKernelSchattenFourBlock_entry_insert
    (i j r s : Fin n) (X : FiniteKernelSchattenFour I) :
    finiteKernelSchattenFourBlockEntry r s (finiteKernelSchattenFourBlockInsert i j X) =
      if r = i ∧ s = j then X else 0 := by
  apply finiteKernelSchattenFourLinearEquiv.injective
  change finiteKernelBlockEntry r s (finiteKernelBlockInsert i j
    (finiteKernelSchattenFourLinearEquiv X)) = _
  rw [finiteKernelBlockEntry_insert]
  split_ifs <;> rfl

private theorem finiteKernelSchattenFourBlock_reconstruction
    (X : FiniteKernelSchattenFour (I × Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      finiteKernelSchattenFourBlockInsert i j (finiteKernelSchattenFourBlockEntry i j X)) = X := by
  apply finiteKernelSchattenFourLinearEquiv.injective
  simp only [map_sum]
  exact finiteKernelBlock_reconstruction (finiteKernelSchattenFourLinearEquiv X)

/-- Completion preserves all literal block entries and their finite reconstruction. -/
noncomputable def kernelSchattenFourMatrixCoordinatesEquiv (n : ℕ) :
    KernelSchattenFourCompletion (I × Fin n) ≃L[ℂ]
      Matrix (Fin n) (Fin n) (KernelSchattenFourCompletion I) :=
  completionMatrixCoordinates finiteKernelSchattenFourBlockEntry
    finiteKernelSchattenFourBlockInsert finiteKernelSchattenFourBlock_entry_insert
    finiteKernelSchattenFourBlock_reconstruction

theorem kernelSchattenFourMatrixCoordinatesEquiv_inclusion
    (K : FiniteKernel (I × Fin n)) (i j : Fin n) :
    kernelSchattenFourMatrixCoordinatesEquiv n (kernelSchattenFourInclusion K) i j =
      kernelSchattenFourInclusion (finiteKernelBlockEntry i j K) := by
  change completedLinearMap (finiteKernelSchattenFourBlockEntry i j)
    ((finiteKernelSchattenFourLinearEquiv.symm K : FiniteKernelSchattenFour (I × Fin n)) :
      KernelSchattenFourCompletion (I × Fin n)) = _
  rw [completedLinearMap_coe]
  rfl

theorem kernelSchattenFourMatrixCoordinatesEquiv_coefficient
    (Z : KernelSchattenFourCompletion (I × Fin n)) (i j : Fin n) (a b : I) :
    kernelSchattenFourCoefficient a b (kernelSchattenFourMatrixCoordinatesEquiv n Z i j) =
      kernelSchattenFourCoefficient (a, i) (b, j) Z := by
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I × Fin n))
    (isClosed_eq (by fun_prop) (kernelSchattenFourCoefficient (a, i) (b, j)).continuous) _ Z
  intro X
  change kernelSchattenFourCoefficient a b
    (kernelSchattenFourMatrixCoordinatesEquiv n
      (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X)) i j) =
      kernelSchattenFourCoefficient (a, i) (b, j)
        (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))
  rw [kernelSchattenFourMatrixCoordinatesEquiv_inclusion,
    kernelSchattenFourCoefficient_inclusion, kernelSchattenFourCoefficient_inclusion]
  rfl

theorem kernelSchattenFourOperatorLinearIsometryEquiv_symm_realization
    (T : OperatorSchattenFour I) :
    kernelSchattenFourOperator ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).symm T) =
      (operatorSchattenFourCarrierEquiv (I := I) T).val :=
  (kernelSchattenFourOperatorLinearIsometryEquiv_apply (I := I)
    ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).symm T)).symm.trans
      (congrArg (fun U : OperatorSchattenFour I => (operatorSchattenFourCarrierEquiv (I := I) U).val)
        ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).apply_symm_apply T))

theorem kernelSchattenFourOperatorLinearIsometryEquiv_coefficient
    (Z : KernelSchattenFourCompletion I) (a b : I) :
    kernelOperatorCoefficient a b
        (operatorSchattenFourCarrierEquiv (I := I) (kernelSchattenFourOperatorLinearIsometryEquiv Z)).val =
      kernelSchattenFourCoefficient a b Z := rfl

theorem kernelSchattenFourOperatorLinearIsometryEquiv_symm_coefficient
    (T : OperatorSchattenFour I) (a b : I) :
    kernelSchattenFourCoefficient a b ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).symm T) =
      kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv (I := I) T).val :=
  congrArg (kernelOperatorCoefficient a b)
    (kernelSchattenFourOperatorLinearIsometryEquiv_symm_realization (I := I) T)

/-- The actual global carrier is continuously linearly equivalent to
    all matrices over the actual scalar Schatten carrier. -/
noncomputable def operatorSchattenFourMatrixCoordinatesEquiv (n : ℕ) :
    OperatorSchattenFour (I × Fin n) ≃L[ℂ]
      Matrix (Fin n) (Fin n) (OperatorSchattenFour I) :=
  (kernelSchattenFourOperatorLinearIsometryEquiv (I := I × Fin n)).symm.toContinuousLinearEquiv.trans
    ((kernelSchattenFourMatrixCoordinatesEquiv (I := I) n).trans
      (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
        ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
          (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).toContinuousLinearEquiv))))

theorem operatorSchattenFourMatrixCoordinatesEquiv_apply
    (T : OperatorSchattenFour (I × Fin n)) (i j : Fin n) :
    operatorSchattenFourMatrixCoordinatesEquiv n T i j =
      kernelSchattenFourOperatorLinearIsometryEquiv
        (kernelSchattenFourMatrixCoordinatesEquiv n
          ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I × Fin n)).symm T) i j) := rfl

theorem operatorSchattenFourMatrixCoordinatesEquiv_apply_kernel
    (Z : KernelSchattenFourCompletion (I × Fin n)) (i j : Fin n) :
    operatorSchattenFourMatrixCoordinatesEquiv n
        (kernelSchattenFourOperatorLinearIsometryEquiv Z) i j =
      kernelSchattenFourOperatorLinearIsometryEquiv
        (kernelSchattenFourMatrixCoordinatesEquiv n Z i j) := by
  simp only [operatorSchattenFourMatrixCoordinatesEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.piCongrRight_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem operatorSchattenFourMatrixCoordinatesEquiv_coefficient
    (T : OperatorSchattenFour (I × Fin n)) (i j : Fin n) (a b : I) :
    kernelOperatorCoefficient a b
        (operatorSchattenFourCarrierEquiv (operatorSchattenFourMatrixCoordinatesEquiv n T i j)).val =
      kernelOperatorCoefficient (a, i) (b, j) (operatorSchattenFourCarrierEquiv T).val :=
  (congrArg (fun U : OperatorSchattenFour I =>
    kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv (I := I) U).val)
      (operatorSchattenFourMatrixCoordinatesEquiv_apply (I := I) (n := n) T i j)).trans
        ((kernelSchattenFourOperatorLinearIsometryEquiv_coefficient (I := I)
          (kernelSchattenFourMatrixCoordinatesEquiv (I := I) n
            ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I × Fin n)).symm T) i j) a b).trans
              ((kernelSchattenFourMatrixCoordinatesEquiv_coefficient (I := I) (n := n)
                ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I × Fin n)).symm T) i j a b).trans
                  (kernelSchattenFourOperatorLinearIsometryEquiv_symm_coefficient (I := I × Fin n)
                    T (a, i) (b, j))))

theorem operatorSchattenFourMatrixCoordinatesEquiv_finiteEmbedding
    {A : Type*} [Fintype A] (e : A ↪ I)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) (i j : Fin n) :
    operatorSchattenFourMatrixCoordinatesEquiv n
        (operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n))) X) i j =
      operatorSchattenFourMatrixEmbedding e (fun a b => X (a, i) (b, j)) := by
  change operatorSchattenFourMatrixCoordinatesEquiv n
    (kernelSchattenFourOperatorLinearIsometryEquiv
      (kernelSchattenFourInclusion (finiteKernelFromMatrix
        (e.prodMap (Function.Embedding.refl (Fin n))) X))) i j = _
  rw [operatorSchattenFourMatrixCoordinatesEquiv_apply_kernel,
    kernelSchattenFourMatrixCoordinatesEquiv_inclusion, finiteKernelBlockEntry_fromMatrix]
  rfl

end Parcet.Recovery
