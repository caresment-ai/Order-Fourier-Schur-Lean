import Parcet.Recovery.OperatorSchattenFourTruncation

/-!
# Surjectivity onto the independent finite-compression class

Uniformly bounded actual finite S4 compressions force the coordinate
truncations to converge in the kernel completion. Continuity of each actual
operator coefficient identifies the realized limit with the original
operator. Compactness is a consequence, not an assumption in the model.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace Filter
open scoped Topology

variable {I : Type*}

theorem operatorSchattenFourTruncation_coefficient (s : Finset I) (T : GroupOperator I)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    kernelSchattenFourCoefficient i j (operatorSchattenFourTruncation s T) =
      kernelOperatorCoefficient i j T := by
  rw [operatorSchattenFourTruncation, kernelSchattenFourCoefficient_inclusion]
  exact finiteKernelFromMatrix_apply
    (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I)
    (kernelOperatorMatrix s T) ⟨i, hi⟩ ⟨j, hj⟩

theorem exists_kernelSchattenFourOperator_of_finite_bound (T : GroupOperator I)
    (hT : HasFiniteSchattenFourBound T) :
    ∃ Z : KernelSchattenFourCompletion I, kernelSchattenFourOperator Z = T ∧
      Tendsto (fun s : Finset I => operatorSchattenFourTruncation s T) atTop (𝓝 Z) := by
  classical
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete
    (operatorSchattenFourTruncation_cauchy T hT)
  refine ⟨Z, ?_, hZ⟩
  apply kernelOperator_ext
  intro i j
  have hcoeff := ((kernelSchattenFourCoefficient i j).continuous.tendsto Z).comp hZ
  have hevent : ∀ᶠ s : Finset I in atTop,
      kernelSchattenFourCoefficient i j (operatorSchattenFourTruncation s T) =
        kernelOperatorCoefficient i j T := by
    filter_upwards [eventually_ge_atTop ({i, j} : Finset I)] with s hs
    exact operatorSchattenFourTruncation_coefficient s T
      (hs (by simp)) (hs (by simp))
  have hconst : Tendsto
      (fun s : Finset I => kernelSchattenFourCoefficient i j (operatorSchattenFourTruncation s T))
      atTop (𝓝 (kernelOperatorCoefficient i j T)) :=
    tendsto_const_nhds.congr' (hevent.mono (fun _ h => h.symm))
  exact tendsto_nhds_unique hcoeff hconst

theorem hasFiniteSchattenFourBound_realization (Z : KernelSchattenFourCompletion I) :
    HasFiniteSchattenFourBound (kernelSchattenFourOperator Z) := by
  refine ⟨‖Z‖, ?_⟩
  intro s
  rw [kernelOperatorMatrix_eq_compression, kernelSchattenFourOperator_compression]
  exact kernelSchattenFourCompression_norm_le s Z

/-- The range characterization is proved from the independent compression condition. -/
theorem hasFiniteSchattenFourBound_iff_realization (T : GroupOperator I) :
    HasFiniteSchattenFourBound T ↔
      ∃ Z : KernelSchattenFourCompletion I, kernelSchattenFourOperator Z = T := by
  constructor
  · intro hT
    obtain ⟨Z, hZ, _⟩ := exists_kernelSchattenFourOperator_of_finite_bound T hT
    exact ⟨Z, hZ⟩
  · rintro ⟨Z, rfl⟩
    exact hasFiniteSchattenFourBound_realization Z

theorem HasFiniteSchattenFourBound.isCompactOperator {T : GroupOperator I}
    (hT : HasFiniteSchattenFourBound T) : IsCompactOperator T := by
  obtain ⟨Z, rfl⟩ := (hasFiniteSchattenFourBound_iff_realization T).mp hT
  exact kernelSchattenFourOperator_isCompact Z

theorem operatorSchattenFourTruncation_tendsto_realization (Z : KernelSchattenFourCompletion I) :
    Tendsto (fun s : Finset I => operatorSchattenFourTruncation s (kernelSchattenFourOperator Z))
      atTop (𝓝 Z) := by
  obtain ⟨W, hW, hlim⟩ := exists_kernelSchattenFourOperator_of_finite_bound
    (kernelSchattenFourOperator Z) (hasFiniteSchattenFourBound_realization Z)
  have hWZ := kernelSchattenFourOperator_injective hW
  simpa only [hWZ] using hlim

end Parcet.Recovery
