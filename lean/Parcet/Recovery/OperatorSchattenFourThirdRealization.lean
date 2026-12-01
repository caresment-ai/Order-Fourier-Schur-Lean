import Parcet.Recovery.OperatorSchattenFourThirdTruncation

/-!
# Surjectivity onto the independent finite-compression class

Uniformly bounded actual finite S4/3 compressions force the coordinate
truncations to converge in the kernel completion. Continuity of each actual
operator coefficient identifies the realized limit with the original
operator. Compactness is a consequence, not an assumption in the model.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Filter
open scoped Topology

variable {I : Type*}

theorem operatorSchattenFourThirdTruncation_coefficient (s : Finset I) (T : GroupOperator I)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    kernelSchattenFourThirdCoefficient i j (operatorSchattenFourThirdTruncation s T) =
      kernelOperatorCoefficient i j T := by
  rw [operatorSchattenFourThirdTruncation, kernelSchattenFourThirdCoefficient_inclusion]
  exact finiteKernelFromMatrix_apply
    (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I)
    (kernelOperatorMatrix s T) ⟨i, hi⟩ ⟨j, hj⟩

theorem exists_kernelSchattenFourThirdOperator_of_finite_bound (T : GroupOperator I)
    (hT : HasFiniteSchattenFourThirdBound T) :
    ∃ Z : KernelSchattenFourThirdCompletion I, kernelSchattenFourThirdOperator Z = T ∧
      Tendsto (fun s : Finset I => operatorSchattenFourThirdTruncation s T) atTop (𝓝 Z) := by
  classical
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete
    (operatorSchattenFourThirdTruncation_cauchy T hT)
  refine ⟨Z, ?_, hZ⟩
  apply kernelOperator_ext
  intro i j
  have hcoeff := ((kernelSchattenFourThirdCoefficient i j).continuous.tendsto Z).comp hZ
  have hevent : ∀ᶠ s : Finset I in atTop,
      kernelSchattenFourThirdCoefficient i j (operatorSchattenFourThirdTruncation s T) =
        kernelOperatorCoefficient i j T := by
    filter_upwards [eventually_ge_atTop ({i, j} : Finset I)] with s hs
    exact operatorSchattenFourThirdTruncation_coefficient s T
      (hs (by simp)) (hs (by simp))
  have hconst : Tendsto
      (fun s : Finset I => kernelSchattenFourThirdCoefficient i j (operatorSchattenFourThirdTruncation s T))
      atTop (𝓝 (kernelOperatorCoefficient i j T)) :=
    tendsto_const_nhds.congr' (hevent.mono (fun _ h => h.symm))
  exact tendsto_nhds_unique hcoeff hconst

theorem hasFiniteSchattenFourThirdBound_realization (Z : KernelSchattenFourThirdCompletion I) :
    HasFiniteSchattenFourThirdBound (kernelSchattenFourThirdOperator Z) := by
  refine ⟨‖Z‖, ?_⟩
  intro s
  rw [kernelOperatorMatrix_eq_compression, kernelSchattenFourThirdOperator_compression,
    LinearEquiv.symm_apply_apply]
  exact kernelSchattenFourThirdCompression_norm_le s Z

/-- The range characterization is proved from the independent compression condition. -/
theorem hasFiniteSchattenFourThirdBound_iff_realization (T : GroupOperator I) :
    HasFiniteSchattenFourThirdBound T ↔
      ∃ Z : KernelSchattenFourThirdCompletion I, kernelSchattenFourThirdOperator Z = T := by
  constructor
  · intro hT
    obtain ⟨Z, hZ, _⟩ := exists_kernelSchattenFourThirdOperator_of_finite_bound T hT
    exact ⟨Z, hZ⟩
  · rintro ⟨Z, rfl⟩
    exact hasFiniteSchattenFourThirdBound_realization Z

theorem HasFiniteSchattenFourThirdBound.isCompactOperator {T : GroupOperator I}
    (hT : HasFiniteSchattenFourThirdBound T) : IsCompactOperator T := by
  obtain ⟨Z, rfl⟩ := (hasFiniteSchattenFourThirdBound_iff_realization T).mp hT
  exact kernelSchattenFourThirdOperator_isCompact Z

theorem operatorSchattenFourThirdTruncation_tendsto_realization (Z : KernelSchattenFourThirdCompletion I) :
    Tendsto (fun s : Finset I => operatorSchattenFourThirdTruncation s (kernelSchattenFourThirdOperator Z))
      atTop (𝓝 Z) := by
  obtain ⟨W, hW, hlim⟩ := exists_kernelSchattenFourThirdOperator_of_finite_bound
    (kernelSchattenFourThirdOperator Z) (hasFiniteSchattenFourThirdBound_realization Z)
  have hWZ := kernelSchattenFourThirdOperator_injective hW
  simpa only [hWZ] using hlim

end Parcet.Recovery
