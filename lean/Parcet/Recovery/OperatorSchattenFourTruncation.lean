import Parcet.Recovery.KernelSchattenFourClarkson
import Parcet.Recovery.KernelSchattenFourOperator
import Parcet.Analysis.ClarksonDirectedCauchy

/-!
# Finite truncations of actual bounded Hilbert operators

An operator with uniformly bounded finite S4 compressions has a Cauchy net
of literal finite kernels in the concrete kernel completion. The boundedness
condition is defined directly on the actual operator, independently of any
completed-kernel range.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Filter

variable {I : Type*}

/-- The actual coordinate matrix of an operator on a finite coordinate set. -/
def kernelOperatorMatrix (s : Finset I) (T : GroupOperator I) : Matrix s s ℂ :=
  fun i j => kernelOperatorCoefficient (i : I) (j : I) T

theorem kernelOperatorMatrix_eq_compression (s : Finset I) (T : GroupOperator I) :
    kernelOperatorMatrix s T =
      finiteCompressionMatrix (Subtype.val : s → I) Subtype.val_injective T := by
  ext i j
  rw [finiteCompressionMatrix_apply]
  exact kernelOperatorCoefficient_apply (i : I) (j : I) T

/-- An independent finite-compression definition on actual bounded operators. -/
def HasFiniteSchattenFourBound (T : GroupOperator I) : Prop :=
  ∃ C : ℝ, ∀ s : Finset I, schattenFour (kernelOperatorMatrix s T) ≤ C

/-- The literal finite coordinate truncation, viewed in the kernel completion. -/
def operatorSchattenFourTruncation (s : Finset I) (T : GroupOperator I) :
    KernelSchattenFourCompletion I :=
  kernelSchattenFourInclusion (finiteKernelFromMatrix
    ⟨Subtype.val, Subtype.val_injective⟩ (kernelOperatorMatrix s T))

theorem operatorSchattenFourTruncation_norm (s : Finset I) (T : GroupOperator I) :
    ‖operatorSchattenFourTruncation s T‖ = schattenFour (kernelOperatorMatrix s T) :=
  kernelSchattenFourInclusion_fromMatrix_norm _ _

theorem operatorSchattenFourTruncation_compression {s t : Finset I} (hst : s ⊆ t)
    (T : GroupOperator I) :
    kernelSchattenFourCompression s (operatorSchattenFourTruncation t T) =
      schattenFourSpaceLinearEquiv.symm (kernelOperatorMatrix s T) := by
  rw [operatorSchattenFourTruncation, kernelSchattenFourCompression_inclusion]
  apply congrArg schattenFourSpaceLinearEquiv.symm
  ext i j
  exact finiteKernelFromMatrix_apply
    (⟨Subtype.val, Subtype.val_injective⟩ : t ↪ I)
    (kernelOperatorMatrix t T) ⟨i, hst i.property⟩ ⟨j, hst j.property⟩

theorem operatorSchattenFourTruncation_sum_norm {s t : Finset I} (hst : s ⊆ t)
    (T : GroupOperator I) :
    2 * ‖operatorSchattenFourTruncation s T‖ ≤
      ‖operatorSchattenFourTruncation s T + operatorSchattenFourTruncation t T‖ := by
  have h := kernelSchattenFourCompression_norm_le s
    (operatorSchattenFourTruncation s T + operatorSchattenFourTruncation t T)
  rw [map_add, operatorSchattenFourTruncation_compression (le_refl s),
    operatorSchattenFourTruncation_compression hst] at h
  rw [← two_smul ℂ, norm_smul] at h
  norm_num only [Complex.norm_ofNat] at h
  simpa only [operatorSchattenFourTruncation_norm, schattenFourSpace_ofMatrix_norm] using h

theorem operatorSchattenFourTruncation_cauchy (T : GroupOperator I)
    (hT : HasFiniteSchattenFourBound T) :
    CauchySeq (fun s : Finset I => operatorSchattenFourTruncation s T) := by
  classical
  apply Parcet.Analysis.clarkson_four_cauchySeq
    (fun s : Finset I => operatorSchattenFourTruncation s T)
    (fun _ _ => kernelSchattenFour_clarkson _ _)
    (fun _ _ h => operatorSchattenFourTruncation_sum_norm h T)
  obtain ⟨C, hC⟩ := hT
  refine ⟨C ^ 4, ?_⟩
  rintro v ⟨s, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    rw [operatorSchattenFourTruncation_norm]
    exact hC s) 4

end Parcet.Recovery
