import Parcet.Recovery.KernelFourThirdSchurCompletion

/-!
# Contractive finite compressions of the kernel S4/3 completion

Restriction of a finite kernel to any coordinate set is contractive in
the genuine S4/3 norm. Each restriction therefore extends continuously
to the completed kernel space. On a containing set it recovers the
entire norm of the finite kernel.
-/

noncomputable section

namespace Parcet.Recovery

variable {I : Type*}

local instance kernelFourThirdCompressionComplete {A : Type*} [Fintype A] :
    CompleteSpace (SchattenFourThirdSpace A) := schattenFourThirdSpace_complete

theorem finiteKernelMatrix_fourThirdNorm_le (s : Finset I) (X : FiniteKernel I) :
    ‖schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s X)‖ ≤ finiteKernelFourThirdNorm X := by
  classical
  let t := s ∪ finiteKernelCoordinates X
  have hs : s ⊆ t := Finset.subset_union_left
  have hX : FiniteKernelSupported X t :=
    (finiteKernelSupported_coordinates X).mono Finset.subset_union_right
  rw [finiteKernelFourThirdNorm_eq X t hX]
  exact schattenFourTraceFunctional_submatrix_norm_le
    (finiteKernelSetEmbedding hs) (finiteKernelMatrix t X)

def finiteKernelFourThirdCompressionLinear (s : Finset I) :
    FiniteKernelSchattenFourThird I →ₗ[ℂ] SchattenFourThirdSpace s where
  toFun X := schattenFourThirdSpaceLinearEquiv.symm
    (finiteKernelMatrix s (finiteKernelSchattenFourThirdLinearEquiv X))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def finiteKernelFourThirdCompression (s : Finset I) :
    FiniteKernelSchattenFourThird I →L[ℂ] SchattenFourThirdSpace s :=
  (finiteKernelFourThirdCompressionLinear s).mkContinuous 1 (fun X => by
    simpa only [one_mul] using
      finiteKernelMatrix_fourThirdNorm_le s (finiteKernelSchattenFourThirdLinearEquiv X))

def kernelSchattenFourThirdCompression (s : Finset I) :
    KernelSchattenFourThirdCompletion I →L[ℂ] SchattenFourThirdSpace s :=
  (finiteKernelFourThirdCompression s).extend kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourThirdCoreToCompletion_dense kernelSchattenFourThirdCoreToCompletion.isometry.isUniformInducing

@[simp] theorem kernelSchattenFourThirdCompression_inclusion (s : Finset I) (X : FiniteKernel I) :
    kernelSchattenFourThirdCompression s (kernelSchattenFourThirdInclusion X) =
      schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s X) :=
  ContinuousLinearMap.extend_eq (finiteKernelFourThirdCompression s)
    kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourThirdCoreToCompletion_dense kernelSchattenFourThirdCoreToCompletion.isometry.isUniformInducing
    (finiteKernelSchattenFourThirdLinearEquiv.symm X)

theorem kernelSchattenFourThirdCompression_norm_le (s : Finset I) (Z : KernelSchattenFourThirdCompletion I) :
    ‖kernelSchattenFourThirdCompression s Z‖ ≤ ‖Z‖ := by
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_le (kernelSchattenFourThirdCompression s).continuous.norm continuous_norm) _ Z
  intro X
  change ‖kernelSchattenFourThirdCompression s
    (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))‖ ≤ _
  rw [kernelSchattenFourThirdCompression_inclusion, kernelSchattenFourThirdCoreToCompletion.norm_map]
  exact finiteKernelMatrix_fourThirdNorm_le s (finiteKernelSchattenFourThirdLinearEquiv X)

theorem kernelSchattenFourThirdCompression_opNorm_le (s : Finset I) :
    ‖kernelSchattenFourThirdCompression s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  simpa only [one_mul] using kernelSchattenFourThirdCompression_norm_le s Z

theorem kernelSchattenFourThirdCompression_inclusion_norm {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) :
    ‖kernelSchattenFourThirdCompression s (kernelSchattenFourThirdInclusion X)‖ =
      ‖kernelSchattenFourThirdInclusion X‖ := by
  rw [kernelSchattenFourThirdCompression_inclusion, kernelSchattenFourThirdInclusion_norm]
  exact (finiteKernelFourThirdNorm_eq X s hX).symm

/-- The completed norm is recovered by all finite coordinate compressions. -/
theorem kernelSchattenFourThird_norm_le_of_compressions (Z : KernelSchattenFourThirdCompletion I)
    (D : ℝ) (hD : ∀ s : Finset I, ‖kernelSchattenFourThirdCompression s Z‖ ≤ D) : ‖Z‖ ≤ D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨X, hX⟩ := (kernelSchattenFourThirdCoreToCompletion_dense (I := I)).exists_dist_lt Z
    (half_pos hε)
  let Y : KernelSchattenFourThirdCompletion I := kernelSchattenFourThirdCoreToCompletion X
  let s := finiteKernelCoordinates (finiteKernelSchattenFourThirdLinearEquiv X)
  have hZY : ‖Z - Y‖ < ε / 2 := by simpa only [dist_eq_norm] using hX
  have hYX : ‖Y - Z‖ < ε / 2 := by rw [norm_sub_rev]; exact hZY
  have hYn : ‖kernelSchattenFourThirdCompression s Y‖ = ‖Y‖ :=
    kernelSchattenFourThirdCompression_inclusion_norm
      (finiteKernelSupported_coordinates (finiteKernelSchattenFourThirdLinearEquiv X))
  have hY : ‖Y‖ ≤ ‖Y - Z‖ + D := by
    rw [← hYn]
    calc
      ‖kernelSchattenFourThirdCompression s Y‖ =
          ‖kernelSchattenFourThirdCompression s (Y - Z) + kernelSchattenFourThirdCompression s Z‖ := by
        rw [← map_add, sub_add_cancel]
      _ ≤ ‖kernelSchattenFourThirdCompression s (Y - Z)‖ + ‖kernelSchattenFourThirdCompression s Z‖ :=
        norm_add_le _ _
      _ ≤ ‖Y - Z‖ + D := add_le_add (kernelSchattenFourThirdCompression_norm_le s _) (hD s)
  have hZ : ‖Z‖ ≤ ‖Z - Y‖ + ‖Y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (Z - Y) Y
  linarith

theorem kernelSchattenFourThird_eq_zero_of_compressions (Z : KernelSchattenFourThirdCompletion I)
    (hZ : ∀ s : Finset I, kernelSchattenFourThirdCompression s Z = 0) : Z = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply kernelSchattenFourThird_norm_le_of_compressions Z 0
  intro s
  rw [hZ s, norm_zero]

end Parcet.Recovery
