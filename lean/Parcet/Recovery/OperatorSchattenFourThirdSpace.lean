import Parcet.Recovery.OperatorSchattenFourThirdRealization

/-!
# An independent operator model of global Schatten four thirds

The carrier consists of actual bounded operators whose finite coordinate
compressions have bounded S4/3 norms. Its norm is the supremum of those finite
norms. The linear isometry from the kernel completion is proved surjective;
the operator model is not defined as its range.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace

variable {I : Type*}

/-- The finite-compression norm, defined directly on an actual operator. -/
def operatorSchattenFourThirdNorm (T : GroupOperator I) : ℝ :=
  sSup (Set.range (fun s : Finset I => ‖schattenFourThirdSpaceLinearEquiv.symm (kernelOperatorMatrix s T)‖))

theorem operatorSchattenFourThirdNorm_le (T : GroupOperator I) (C : ℝ)
    (hC : ∀ s : Finset I, ‖schattenFourThirdSpaceLinearEquiv.symm (kernelOperatorMatrix s T)‖ ≤ C) :
    operatorSchattenFourThirdNorm T ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s, rfl⟩
  exact hC s

theorem schattenFourThird_kernelOperatorMatrix_le {T : GroupOperator I}
    (hT : HasFiniteSchattenFourThirdBound T) (s : Finset I) :
    ‖schattenFourThirdSpaceLinearEquiv.symm (kernelOperatorMatrix s T)‖ ≤ operatorSchattenFourThirdNorm T := by
  obtain ⟨C, hC⟩ := hT
  unfold operatorSchattenFourThirdNorm
  apply le_csSup ?_ (Set.mem_range_self s)
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hC t

theorem operatorSchattenFourThirdNorm_realization (Z : KernelSchattenFourThirdCompletion I) :
    operatorSchattenFourThirdNorm (kernelSchattenFourThirdOperator Z) = ‖Z‖ := by
  apply le_antisymm
  · apply operatorSchattenFourThirdNorm_le
    intro s
    rw [kernelOperatorMatrix_eq_compression, kernelSchattenFourThirdOperator_compression,
      LinearEquiv.symm_apply_apply]
    exact kernelSchattenFourThirdCompression_norm_le s Z
  · apply kernelSchattenFourThird_norm_le_of_operator_compressions
    intro s
    rw [← kernelOperatorMatrix_eq_compression]
    exact schattenFourThird_kernelOperatorMatrix_le (hasFiniteSchattenFourThirdBound_realization Z) s

/-- The actual operator subspace specified solely by finite compression bounds. -/
def operatorSchattenFourThirdSubmodule (I : Type*) : Submodule ℂ (GroupOperator I) where
  carrier := {T | HasFiniteSchattenFourThirdBound T}
  zero_mem' := by
    simpa only [map_zero] using hasFiniteSchattenFourThirdBound_realization
      (0 : KernelSchattenFourThirdCompletion I)
  add_mem' := by
    intro T U hT hU
    obtain ⟨X, rfl⟩ := (hasFiniteSchattenFourThirdBound_iff_realization T).mp hT
    obtain ⟨Y, rfl⟩ := (hasFiniteSchattenFourThirdBound_iff_realization U).mp hU
    simpa only [map_add] using hasFiniteSchattenFourThirdBound_realization (X + Y)
  smul_mem' := by
    intro c T hT
    obtain ⟨X, rfl⟩ := (hasFiniteSchattenFourThirdBound_iff_realization T).mp hT
    simpa only [map_smul] using hasFiniteSchattenFourThirdBound_realization (c • X)

abbrev OperatorSchattenFourThird (I : Type*) := WithLp (4 / 3) (operatorSchattenFourThirdSubmodule I)

def operatorSchattenFourThirdCarrierEquiv :
    OperatorSchattenFourThird I ≃ₗ[ℂ] operatorSchattenFourThirdSubmodule I where
  toEquiv := WithLp.equiv (4 / 3) _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kernelSchattenFourThirdToOperatorLinear :
    KernelSchattenFourThirdCompletion I →ₗ[ℂ] OperatorSchattenFourThird I where
  toFun Z := operatorSchattenFourThirdCarrierEquiv.symm
    ⟨kernelSchattenFourThirdOperator Z, hasFiniteSchattenFourThirdBound_realization Z⟩
  map_add' X Y := by
    apply operatorSchattenFourThirdCarrierEquiv.injective
    apply Subtype.ext
    exact map_add kernelSchattenFourThirdOperator X Y
  map_smul' c X := by
    apply operatorSchattenFourThirdCarrierEquiv.injective
    apply Subtype.ext
    exact map_smul kernelSchattenFourThirdOperator c X

theorem kernelSchattenFourThirdToOperatorLinear_bijective :
    Function.Bijective (kernelSchattenFourThirdToOperatorLinear (I := I)) := by
  constructor
  · intro X Y h
    apply kernelSchattenFourThirdOperator_injective
    exact congrArg (fun T => (operatorSchattenFourThirdCarrierEquiv T).val) h
  · intro T
    obtain ⟨Z, hZ⟩ := (hasFiniteSchattenFourThirdBound_iff_realization
      (operatorSchattenFourThirdCarrierEquiv T).val).mp
      (operatorSchattenFourThirdCarrierEquiv T).property
    refine ⟨Z, ?_⟩
    apply operatorSchattenFourThirdCarrierEquiv.injective
    exact Subtype.ext hZ

def kernelSchattenFourThirdOperatorLinearEquiv :
    KernelSchattenFourThirdCompletion I ≃ₗ[ℂ] OperatorSchattenFourThird I :=
  LinearEquiv.ofBijective kernelSchattenFourThirdToOperatorLinear
    kernelSchattenFourThirdToOperatorLinear_bijective

instance operatorSchattenFourThirdCompressionNorm : Norm (OperatorSchattenFourThird I) where
  norm T := operatorSchattenFourThirdNorm (operatorSchattenFourThirdCarrierEquiv T).val

theorem kernelSchattenFourThirdOperatorLinearEquiv_norm (Z : KernelSchattenFourThirdCompletion I) :
    ‖kernelSchattenFourThirdOperatorLinearEquiv Z‖ = ‖Z‖ :=
  operatorSchattenFourThirdNorm_realization Z

private def operatorSchattenFourThirdCompressionNormCore : NormedSpace.Core ℂ (OperatorSchattenFourThird I) where
  norm_nonneg T := by
    obtain ⟨Z, rfl⟩ := kernelSchattenFourThirdOperatorLinearEquiv.surjective T
    rw [kernelSchattenFourThirdOperatorLinearEquiv_norm]
    exact norm_nonneg Z
  norm_eq_zero_iff T := by
    obtain ⟨Z, rfl⟩ := kernelSchattenFourThirdOperatorLinearEquiv.surjective T
    rw [kernelSchattenFourThirdOperatorLinearEquiv_norm, norm_eq_zero,
      LinearEquiv.map_eq_zero_iff]
  norm_smul c T := by
    obtain ⟨Z, rfl⟩ := kernelSchattenFourThirdOperatorLinearEquiv.surjective T
    rw [← map_smul, kernelSchattenFourThirdOperatorLinearEquiv_norm,
      kernelSchattenFourThirdOperatorLinearEquiv_norm, norm_smul]
  norm_triangle T U := by
    obtain ⟨X, rfl⟩ := kernelSchattenFourThirdOperatorLinearEquiv.surjective T
    obtain ⟨Y, rfl⟩ := kernelSchattenFourThirdOperatorLinearEquiv.surjective U
    rw [← map_add, kernelSchattenFourThirdOperatorLinearEquiv_norm,
      kernelSchattenFourThirdOperatorLinearEquiv_norm, kernelSchattenFourThirdOperatorLinearEquiv_norm]
    exact norm_add_le X Y

instance operatorSchattenFourThirdCompressionNormedAddCommGroup :
    NormedAddCommGroup (OperatorSchattenFourThird I) :=
  NormedAddCommGroup.ofCore (operatorSchattenFourThirdCompressionNormCore (I := I))

instance operatorSchattenFourThirdCompressionNormedSpace : NormedSpace ℂ (OperatorSchattenFourThird I) :=
  NormedSpace.ofCore (operatorSchattenFourThirdCompressionNormCore (I := I))

/-- The exact, surjective global comparison with the independent operator model. -/
def kernelSchattenFourThirdOperatorLinearIsometryEquiv :
    KernelSchattenFourThirdCompletion I ≃ₗᵢ[ℂ] OperatorSchattenFourThird I where
  toLinearEquiv := kernelSchattenFourThirdOperatorLinearEquiv
  norm_map' := kernelSchattenFourThirdOperatorLinearEquiv_norm

instance operatorSchattenFourThirdCompressionCompleteSpace : CompleteSpace (OperatorSchattenFourThird I) :=
  (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).symm.toIsometryEquiv.completeSpace

theorem operatorSchattenFourThird_norm (T : OperatorSchattenFourThird I) :
    ‖T‖ = operatorSchattenFourThirdNorm (operatorSchattenFourThirdCarrierEquiv T).val := rfl

theorem operatorSchattenFourThird_isCompact (T : OperatorSchattenFourThird I) :
    IsCompactOperator (operatorSchattenFourThirdCarrierEquiv T).val :=
  (operatorSchattenFourThirdCarrierEquiv T).property.isCompactOperator

theorem kernelSchattenFourThirdOperatorLinearIsometryEquiv_apply (Z : KernelSchattenFourThirdCompletion I) :
    (operatorSchattenFourThirdCarrierEquiv (kernelSchattenFourThirdOperatorLinearIsometryEquiv Z)).val =
      kernelSchattenFourThirdOperator Z := rfl

theorem operatorSchattenFourThird_operator_norm_le (T : OperatorSchattenFourThird I) :
    ‖(operatorSchattenFourThirdCarrierEquiv T).val‖ ≤ ‖T‖ := by
  obtain ⟨Z, rfl⟩ := kernelSchattenFourThirdOperatorLinearIsometryEquiv.surjective T
  rw [(kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).norm_map]
  exact kernelSchattenFourThirdOperator_norm_le Z

/-- The independent operator norm uses the genuine finite fractional norm. -/
theorem operatorSchattenFourThirdNorm_eq_fractional [DecidableEq I] (T : GroupOperator I) :
    operatorSchattenFourThirdNorm T =
      sSup (Set.range (fun s : Finset I => schattenFourThird (kernelOperatorMatrix s T))) := by
  simp only [operatorSchattenFourThirdNorm, schattenFourThirdSpace_norm_formula,
    LinearEquiv.apply_symm_apply]

theorem operatorSchattenFourThird_norm_fractional [DecidableEq I] (T : OperatorSchattenFourThird I) :
    ‖T‖ = sSup (Set.range (fun s : Finset I =>
      schattenFourThird (kernelOperatorMatrix s (operatorSchattenFourThirdCarrierEquiv T).val))) :=
  operatorSchattenFourThirdNorm_eq_fractional _

end Parcet.Recovery
