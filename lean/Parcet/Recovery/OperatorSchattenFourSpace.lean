import Parcet.Recovery.OperatorSchattenFourRealization

/-!
# An independent operator model of global Schatten four

The carrier consists of actual bounded operators whose finite coordinate
compressions have bounded S4 norms. Its norm is the supremum of those finite
norms. The linear isometry from the kernel completion is proved surjective;
the operator model is not defined as its range.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace

variable {I : Type*}

/-- The finite-compression norm, defined directly on an actual operator. -/
def operatorSchattenFourNorm (T : GroupOperator I) : ℝ :=
  sSup (Set.range (fun s : Finset I => schattenFour (kernelOperatorMatrix s T)))

theorem operatorSchattenFourNorm_le (T : GroupOperator I) (C : ℝ)
    (hC : ∀ s : Finset I, schattenFour (kernelOperatorMatrix s T) ≤ C) :
    operatorSchattenFourNorm T ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s, rfl⟩
  exact hC s

theorem schattenFour_kernelOperatorMatrix_le {T : GroupOperator I}
    (hT : HasFiniteSchattenFourBound T) (s : Finset I) :
    schattenFour (kernelOperatorMatrix s T) ≤ operatorSchattenFourNorm T := by
  obtain ⟨C, hC⟩ := hT
  unfold operatorSchattenFourNorm
  apply le_csSup ?_ (Set.mem_range_self s)
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hC t

theorem operatorSchattenFourNorm_realization (Z : KernelSchattenFourCompletion I) :
    operatorSchattenFourNorm (kernelSchattenFourOperator Z) = ‖Z‖ := by
  apply le_antisymm
  · apply operatorSchattenFourNorm_le
    intro s
    rw [kernelOperatorMatrix_eq_compression, kernelSchattenFourOperator_compression]
    exact kernelSchattenFourCompression_norm_le s Z
  · apply kernelSchattenFour_norm_le_of_operator_compressions
    intro s
    rw [← kernelOperatorMatrix_eq_compression]
    exact schattenFour_kernelOperatorMatrix_le (hasFiniteSchattenFourBound_realization Z) s

/-- The actual operator subspace specified solely by finite compression bounds. -/
def operatorSchattenFourSubmodule (I : Type*) : Submodule ℂ (GroupOperator I) where
  carrier := {T | HasFiniteSchattenFourBound T}
  zero_mem' := by
    simpa only [map_zero] using hasFiniteSchattenFourBound_realization
      (0 : KernelSchattenFourCompletion I)
  add_mem' := by
    intro T U hT hU
    obtain ⟨X, rfl⟩ := (hasFiniteSchattenFourBound_iff_realization T).mp hT
    obtain ⟨Y, rfl⟩ := (hasFiniteSchattenFourBound_iff_realization U).mp hU
    simpa only [map_add] using hasFiniteSchattenFourBound_realization (X + Y)
  smul_mem' := by
    intro c T hT
    obtain ⟨X, rfl⟩ := (hasFiniteSchattenFourBound_iff_realization T).mp hT
    simpa only [map_smul] using hasFiniteSchattenFourBound_realization (c • X)

abbrev OperatorSchattenFour (I : Type*) := WithLp 4 (operatorSchattenFourSubmodule I)

def operatorSchattenFourCarrierEquiv :
    OperatorSchattenFour I ≃ₗ[ℂ] operatorSchattenFourSubmodule I where
  toEquiv := WithLp.equiv 4 _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kernelSchattenFourToOperatorLinear :
    KernelSchattenFourCompletion I →ₗ[ℂ] OperatorSchattenFour I where
  toFun Z := operatorSchattenFourCarrierEquiv.symm
    ⟨kernelSchattenFourOperator Z, hasFiniteSchattenFourBound_realization Z⟩
  map_add' X Y := by
    apply operatorSchattenFourCarrierEquiv.injective
    apply Subtype.ext
    exact map_add kernelSchattenFourOperator X Y
  map_smul' c X := by
    apply operatorSchattenFourCarrierEquiv.injective
    apply Subtype.ext
    exact map_smul kernelSchattenFourOperator c X

theorem kernelSchattenFourToOperatorLinear_bijective :
    Function.Bijective (kernelSchattenFourToOperatorLinear (I := I)) := by
  constructor
  · intro X Y h
    apply kernelSchattenFourOperator_injective
    exact congrArg (fun T => (operatorSchattenFourCarrierEquiv T).val) h
  · intro T
    obtain ⟨Z, hZ⟩ := (hasFiniteSchattenFourBound_iff_realization
      (operatorSchattenFourCarrierEquiv T).val).mp
      (operatorSchattenFourCarrierEquiv T).property
    refine ⟨Z, ?_⟩
    apply operatorSchattenFourCarrierEquiv.injective
    exact Subtype.ext hZ

def kernelSchattenFourOperatorLinearEquiv :
    KernelSchattenFourCompletion I ≃ₗ[ℂ] OperatorSchattenFour I :=
  LinearEquiv.ofBijective kernelSchattenFourToOperatorLinear
    kernelSchattenFourToOperatorLinear_bijective

instance operatorSchattenFourCompressionNorm : Norm (OperatorSchattenFour I) where
  norm T := operatorSchattenFourNorm (operatorSchattenFourCarrierEquiv T).val

theorem kernelSchattenFourOperatorLinearEquiv_norm (Z : KernelSchattenFourCompletion I) :
    ‖kernelSchattenFourOperatorLinearEquiv Z‖ = ‖Z‖ :=
  operatorSchattenFourNorm_realization Z

private def operatorSchattenFourCompressionNormCore : NormedSpace.Core ℂ (OperatorSchattenFour I) where
  norm_nonneg T := by
    obtain ⟨Z, rfl⟩ := kernelSchattenFourOperatorLinearEquiv.surjective T
    rw [kernelSchattenFourOperatorLinearEquiv_norm]
    exact norm_nonneg Z
  norm_eq_zero_iff T := by
    obtain ⟨Z, rfl⟩ := kernelSchattenFourOperatorLinearEquiv.surjective T
    rw [kernelSchattenFourOperatorLinearEquiv_norm, norm_eq_zero,
      LinearEquiv.map_eq_zero_iff]
  norm_smul c T := by
    obtain ⟨Z, rfl⟩ := kernelSchattenFourOperatorLinearEquiv.surjective T
    rw [← map_smul, kernelSchattenFourOperatorLinearEquiv_norm,
      kernelSchattenFourOperatorLinearEquiv_norm, norm_smul]
  norm_triangle T U := by
    obtain ⟨X, rfl⟩ := kernelSchattenFourOperatorLinearEquiv.surjective T
    obtain ⟨Y, rfl⟩ := kernelSchattenFourOperatorLinearEquiv.surjective U
    rw [← map_add, kernelSchattenFourOperatorLinearEquiv_norm,
      kernelSchattenFourOperatorLinearEquiv_norm, kernelSchattenFourOperatorLinearEquiv_norm]
    exact norm_add_le X Y

instance operatorSchattenFourCompressionNormedAddCommGroup :
    NormedAddCommGroup (OperatorSchattenFour I) :=
  NormedAddCommGroup.ofCore (operatorSchattenFourCompressionNormCore (I := I))

instance operatorSchattenFourCompressionNormedSpace : NormedSpace ℂ (OperatorSchattenFour I) :=
  NormedSpace.ofCore (operatorSchattenFourCompressionNormCore (I := I))

/-- The exact, surjective global comparison with the independent operator model. -/
def kernelSchattenFourOperatorLinearIsometryEquiv :
    KernelSchattenFourCompletion I ≃ₗᵢ[ℂ] OperatorSchattenFour I where
  toLinearEquiv := kernelSchattenFourOperatorLinearEquiv
  norm_map' := kernelSchattenFourOperatorLinearEquiv_norm

instance operatorSchattenFourCompressionCompleteSpace : CompleteSpace (OperatorSchattenFour I) :=
  (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).symm.toIsometryEquiv.completeSpace

theorem operatorSchattenFour_norm (T : OperatorSchattenFour I) :
    ‖T‖ = operatorSchattenFourNorm (operatorSchattenFourCarrierEquiv T).val := rfl

theorem operatorSchattenFour_isCompact (T : OperatorSchattenFour I) :
    IsCompactOperator (operatorSchattenFourCarrierEquiv T).val :=
  (operatorSchattenFourCarrierEquiv T).property.isCompactOperator

theorem kernelSchattenFourOperatorLinearIsometryEquiv_apply (Z : KernelSchattenFourCompletion I) :
    (operatorSchattenFourCarrierEquiv (kernelSchattenFourOperatorLinearIsometryEquiv Z)).val =
      kernelSchattenFourOperator Z := rfl

theorem operatorSchattenFour_operator_norm_le (T : OperatorSchattenFour I) :
    ‖(operatorSchattenFourCarrierEquiv T).val‖ ≤ ‖T‖ := by
  obtain ⟨Z, rfl⟩ := kernelSchattenFourOperatorLinearIsometryEquiv.surjective T
  rw [(kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).norm_map]
  exact kernelSchattenFourOperator_norm_le Z

end Parcet.Recovery
