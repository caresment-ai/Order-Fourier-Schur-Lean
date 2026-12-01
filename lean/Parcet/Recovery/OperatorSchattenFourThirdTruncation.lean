import Parcet.Recovery.OperatorSchattenFourTruncation
import Parcet.Recovery.KernelSchattenFourThirdGap
import Parcet.Recovery.KernelSchattenFourThirdOperator
import Parcet.Analysis.QuadraticGapDirectedCauchy

/-!
# Cauchy truncations in the genuine global Schatten-four-thirds norm

The independent bound is on the actual finite q norms, already identified
with their fractional CFC trace formula. No S4 bound is substituted for q.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Filter

variable {I : Type*}

def HasFiniteSchattenFourThirdBound (T : GroupOperator I) : Prop :=
  ∃ C : ℝ, ∀ s : Finset I,
    ‖schattenFourThirdSpaceLinearEquiv.symm (kernelOperatorMatrix s T)‖ ≤ C

def operatorSchattenFourThirdTruncation (s : Finset I) (T : GroupOperator I) :
    KernelSchattenFourThirdCompletion I :=
  kernelSchattenFourThirdInclusion (finiteKernelFromMatrix
    ⟨Subtype.val, Subtype.val_injective⟩ (kernelOperatorMatrix s T))

theorem operatorSchattenFourThirdTruncation_norm (s : Finset I) (T : GroupOperator I) :
    ‖operatorSchattenFourThirdTruncation s T‖ =
      ‖schattenFourThirdSpaceLinearEquiv.symm (kernelOperatorMatrix s T)‖ :=
  kernelSchattenFourThirdInclusion_fromMatrix_norm _ _

theorem operatorSchattenFourThirdTruncation_compression {s t : Finset I} (hst : s ⊆ t)
    (T : GroupOperator I) :
    kernelSchattenFourThirdCompression s (operatorSchattenFourThirdTruncation t T) =
      schattenFourThirdSpaceLinearEquiv.symm (kernelOperatorMatrix s T) := by
  rw [operatorSchattenFourThirdTruncation, kernelSchattenFourThirdCompression_inclusion]
  apply congrArg schattenFourThirdSpaceLinearEquiv.symm
  ext i j
  exact finiteKernelFromMatrix_apply
    (⟨Subtype.val, Subtype.val_injective⟩ : t ↪ I)
    (kernelOperatorMatrix t T) ⟨i, hst i.property⟩ ⟨j, hst j.property⟩

theorem operatorSchattenFourThirdTruncation_sum_norm {s t : Finset I} (hst : s ⊆ t)
    (T : GroupOperator I) :
    2 * ‖operatorSchattenFourThirdTruncation s T‖ ≤
      ‖operatorSchattenFourThirdTruncation s T + operatorSchattenFourThirdTruncation t T‖ := by
  have h := kernelSchattenFourThirdCompression_norm_le s
    (operatorSchattenFourThirdTruncation s T + operatorSchattenFourThirdTruncation t T)
  rw [map_add, operatorSchattenFourThirdTruncation_compression (le_refl s),
    operatorSchattenFourThirdTruncation_compression hst] at h
  rw [← two_smul ℂ, norm_smul] at h
  norm_num only [Complex.norm_ofNat] at h
  simpa only [operatorSchattenFourThirdTruncation_norm] using h

theorem operatorSchattenFourThirdTruncation_cauchy (T : GroupOperator I)
    (hT : HasFiniteSchattenFourThirdBound T) :
    CauchySeq (fun s : Finset I => operatorSchattenFourThirdTruncation s T) := by
  classical
  apply Parcet.Analysis.quadratic_gap_cauchySeq
    (fun s : Finset I => operatorSchattenFourThirdTruncation s T)
    (fun _ _ t ht => kernelSchattenFourThird_quadratic_gap _ _ t ht)
    (fun _ _ h => operatorSchattenFourThirdTruncation_sum_norm h T)
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, ?_⟩
  rintro v ⟨s, rfl⟩
  change ‖operatorSchattenFourThirdTruncation s T‖ ≤ C
  rw [operatorSchattenFourThirdTruncation_norm]
  exact hC s

end Parcet.Recovery
