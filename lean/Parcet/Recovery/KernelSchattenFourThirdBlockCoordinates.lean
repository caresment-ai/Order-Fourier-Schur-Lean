import Parcet.Analysis.CompletionMatrixCoordinates
import Parcet.Recovery.FiniteKernelBlockNorms
import Parcet.Recovery.CanonicalSchurFourThirdOperatorEmbedding

/-! # Global Schatten 4/3 carriers as actual matrices of scalar operators -/

noncomputable section
namespace Parcet.Recovery
open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I : Type*} {n : ℕ}

noncomputable def finiteKernelSchattenFourThirdBlockEntry (i j : Fin n) :
    FiniteKernelSchattenFourThird (I × Fin n) →L[ℂ] FiniteKernelSchattenFourThird I :=
  (((finiteKernelSchattenFourThirdLinearEquiv (I := I)).symm.toLinearMap.comp
    (finiteKernelBlockEntry i j)).comp
      (finiteKernelSchattenFourThirdLinearEquiv (I := I × Fin n)).toLinearMap).mkContinuous 1
    (fun X => by simpa only [one_mul] using
      finiteKernelBlockEntry_fourThirdNorm_le i j (finiteKernelSchattenFourThirdLinearEquiv X))

noncomputable def finiteKernelSchattenFourThirdBlockInsert (i j : Fin n) :
    FiniteKernelSchattenFourThird I →L[ℂ] FiniteKernelSchattenFourThird (I × Fin n) :=
  (((finiteKernelSchattenFourThirdLinearEquiv (I := I × Fin n)).symm.toLinearMap.comp
    (finiteKernelBlockInsert i j)).comp
      (finiteKernelSchattenFourThirdLinearEquiv (I := I)).toLinearMap).mkContinuous 1
    (fun X => by simpa only [one_mul] using
      (finiteKernelBlockInsert_fourThirdNorm i j (finiteKernelSchattenFourThirdLinearEquiv X)).le)

private theorem finiteKernelSchattenFourThirdBlock_entry_insert
    (i j r s : Fin n) (X : FiniteKernelSchattenFourThird I) :
    finiteKernelSchattenFourThirdBlockEntry r s (finiteKernelSchattenFourThirdBlockInsert i j X) =
      if r = i ∧ s = j then X else 0 := by
  apply finiteKernelSchattenFourThirdLinearEquiv.injective
  change finiteKernelBlockEntry r s (finiteKernelBlockInsert i j
    (finiteKernelSchattenFourThirdLinearEquiv X)) = _
  rw [finiteKernelBlockEntry_insert]
  split_ifs <;> rfl

private theorem finiteKernelSchattenFourThirdBlock_reconstruction
    (X : FiniteKernelSchattenFourThird (I × Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      finiteKernelSchattenFourThirdBlockInsert i j (finiteKernelSchattenFourThirdBlockEntry i j X)) = X := by
  apply finiteKernelSchattenFourThirdLinearEquiv.injective
  simp only [map_sum]
  exact finiteKernelBlock_reconstruction (finiteKernelSchattenFourThirdLinearEquiv X)

/-- Completion preserves all literal block entries and their finite reconstruction. -/
noncomputable def kernelSchattenFourThirdMatrixCoordinatesEquiv (n : ℕ) :
    KernelSchattenFourThirdCompletion (I × Fin n) ≃L[ℂ]
      Matrix (Fin n) (Fin n) (KernelSchattenFourThirdCompletion I) :=
  completionMatrixCoordinates finiteKernelSchattenFourThirdBlockEntry
    finiteKernelSchattenFourThirdBlockInsert finiteKernelSchattenFourThirdBlock_entry_insert
    finiteKernelSchattenFourThirdBlock_reconstruction

theorem kernelSchattenFourThirdMatrixCoordinatesEquiv_inclusion
    (K : FiniteKernel (I × Fin n)) (i j : Fin n) :
    kernelSchattenFourThirdMatrixCoordinatesEquiv n (kernelSchattenFourThirdInclusion K) i j =
      kernelSchattenFourThirdInclusion (finiteKernelBlockEntry i j K) := by
  change completedLinearMap (finiteKernelSchattenFourThirdBlockEntry i j)
    ((finiteKernelSchattenFourThirdLinearEquiv.symm K : FiniteKernelSchattenFourThird (I × Fin n)) :
      KernelSchattenFourThirdCompletion (I × Fin n)) = _
  rw [completedLinearMap_coe]
  rfl

theorem kernelSchattenFourThirdMatrixCoordinatesEquiv_coefficient
    (Z : KernelSchattenFourThirdCompletion (I × Fin n)) (i j : Fin n) (a b : I) :
    kernelSchattenFourThirdCoefficient a b (kernelSchattenFourThirdMatrixCoordinatesEquiv n Z i j) =
      kernelSchattenFourThirdCoefficient (a, i) (b, j) Z := by
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I × Fin n))
    (isClosed_eq (by fun_prop) (kernelSchattenFourThirdCoefficient (a, i) (b, j)).continuous) _ Z
  intro X
  change kernelSchattenFourThirdCoefficient a b
    (kernelSchattenFourThirdMatrixCoordinatesEquiv n
      (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X)) i j) =
      kernelSchattenFourThirdCoefficient (a, i) (b, j)
        (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))
  rw [kernelSchattenFourThirdMatrixCoordinatesEquiv_inclusion,
    kernelSchattenFourThirdCoefficient_inclusion, kernelSchattenFourThirdCoefficient_inclusion]
  rfl

theorem kernelSchattenFourThirdOperatorLinearIsometryEquiv_symm_realization
    (T : OperatorSchattenFourThird I) :
    kernelSchattenFourThirdOperator ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).symm T) =
      (operatorSchattenFourThirdCarrierEquiv (I := I) T).val :=
  (kernelSchattenFourThirdOperatorLinearIsometryEquiv_apply (I := I)
    ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).symm T)).symm.trans
      (congrArg (fun U : OperatorSchattenFourThird I => (operatorSchattenFourThirdCarrierEquiv (I := I) U).val)
        ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).apply_symm_apply T))

theorem kernelSchattenFourThirdOperatorLinearIsometryEquiv_coefficient
    (Z : KernelSchattenFourThirdCompletion I) (a b : I) :
    kernelOperatorCoefficient a b
        (operatorSchattenFourThirdCarrierEquiv (I := I) (kernelSchattenFourThirdOperatorLinearIsometryEquiv Z)).val =
      kernelSchattenFourThirdCoefficient a b Z := rfl

theorem kernelSchattenFourThirdOperatorLinearIsometryEquiv_symm_coefficient
    (T : OperatorSchattenFourThird I) (a b : I) :
    kernelSchattenFourThirdCoefficient a b ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).symm T) =
      kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv (I := I) T).val :=
  congrArg (kernelOperatorCoefficient a b)
    (kernelSchattenFourThirdOperatorLinearIsometryEquiv_symm_realization (I := I) T)

/-- The actual global carrier is continuously linearly equivalent to
    all matrices over the actual scalar Schatten carrier. -/
noncomputable def operatorSchattenFourThirdMatrixCoordinatesEquiv (n : ℕ) :
    OperatorSchattenFourThird (I × Fin n) ≃L[ℂ]
      Matrix (Fin n) (Fin n) (OperatorSchattenFourThird I) :=
  (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I × Fin n)).symm.toContinuousLinearEquiv.trans
    ((kernelSchattenFourThirdMatrixCoordinatesEquiv (I := I) n).trans
      (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
        ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
          (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).toContinuousLinearEquiv))))

theorem operatorSchattenFourThirdMatrixCoordinatesEquiv_apply
    (T : OperatorSchattenFourThird (I × Fin n)) (i j : Fin n) :
    operatorSchattenFourThirdMatrixCoordinatesEquiv n T i j =
      kernelSchattenFourThirdOperatorLinearIsometryEquiv
        (kernelSchattenFourThirdMatrixCoordinatesEquiv n
          ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I × Fin n)).symm T) i j) := rfl

theorem operatorSchattenFourThirdMatrixCoordinatesEquiv_apply_kernel
    (Z : KernelSchattenFourThirdCompletion (I × Fin n)) (i j : Fin n) :
    operatorSchattenFourThirdMatrixCoordinatesEquiv n
        (kernelSchattenFourThirdOperatorLinearIsometryEquiv Z) i j =
      kernelSchattenFourThirdOperatorLinearIsometryEquiv
        (kernelSchattenFourThirdMatrixCoordinatesEquiv n Z i j) := by
  simp only [operatorSchattenFourThirdMatrixCoordinatesEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.piCongrRight_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem operatorSchattenFourThirdMatrixCoordinatesEquiv_coefficient
    (T : OperatorSchattenFourThird (I × Fin n)) (i j : Fin n) (a b : I) :
    kernelOperatorCoefficient a b
        (operatorSchattenFourThirdCarrierEquiv (operatorSchattenFourThirdMatrixCoordinatesEquiv n T i j)).val =
      kernelOperatorCoefficient (a, i) (b, j) (operatorSchattenFourThirdCarrierEquiv T).val :=
  (congrArg (fun U : OperatorSchattenFourThird I =>
    kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv (I := I) U).val)
      (operatorSchattenFourThirdMatrixCoordinatesEquiv_apply (I := I) (n := n) T i j)).trans
        ((kernelSchattenFourThirdOperatorLinearIsometryEquiv_coefficient (I := I)
          (kernelSchattenFourThirdMatrixCoordinatesEquiv (I := I) n
            ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I × Fin n)).symm T) i j) a b).trans
              ((kernelSchattenFourThirdMatrixCoordinatesEquiv_coefficient (I := I) (n := n)
                ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I × Fin n)).symm T) i j a b).trans
                  (kernelSchattenFourThirdOperatorLinearIsometryEquiv_symm_coefficient (I := I × Fin n)
                    T (a, i) (b, j))))

theorem operatorSchattenFourThirdMatrixCoordinatesEquiv_finiteEmbedding
    {A : Type*} [Fintype A] (e : A ↪ I)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) (i j : Fin n) :
    operatorSchattenFourThirdMatrixCoordinatesEquiv n
        (operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n))) X) i j =
      operatorSchattenFourThirdMatrixEmbedding e (fun a b => X (a, i) (b, j)) := by
  change operatorSchattenFourThirdMatrixCoordinatesEquiv n
    (kernelSchattenFourThirdOperatorLinearIsometryEquiv
      (kernelSchattenFourThirdInclusion (finiteKernelFromMatrix
        (e.prodMap (Function.Embedding.refl (Fin n))) X))) i j = _
  rw [operatorSchattenFourThirdMatrixCoordinatesEquiv_apply_kernel,
    kernelSchattenFourThirdMatrixCoordinatesEquiv_inclusion, finiteKernelBlockEntry_fromMatrix]
  rfl

end Parcet.Recovery
