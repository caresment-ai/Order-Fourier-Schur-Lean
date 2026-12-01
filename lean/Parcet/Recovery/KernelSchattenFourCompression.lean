import Parcet.Recovery.KernelSchurCompletion

/-!
# Contractive finite compressions of the kernel S4 completion

Restriction of a finite kernel to any coordinate set is contractive in
the genuine S4 norm. Each restriction therefore extends continuously
to the completed kernel space. On a containing set it recovers the
entire norm of the finite kernel.
-/

noncomputable section

namespace Parcet.Recovery

variable {I : Type*}

theorem finiteKernelMatrix_schattenFour_le (s : Finset I) (X : FiniteKernel I) :
    schattenFour (finiteKernelMatrix s X) ≤ finiteKernelFourNorm X := by
  classical
  let t := s ∪ finiteKernelCoordinates X
  have hs : s ⊆ t := Finset.subset_union_left
  have hX : FiniteKernelSupported X t :=
    (finiteKernelSupported_coordinates X).mono Finset.subset_union_right
  rw [finiteKernelFourNorm_eq X t hX]
  exact schattenFour_submatrix_le (finiteKernelSetEmbedding hs)
    (finiteKernelSetEmbedding hs) (finiteKernelMatrix t X)

def finiteKernelCompressionLinear (s : Finset I) :
    FiniteKernelSchattenFour I →ₗ[ℂ] SchattenFourSpace s s where
  toFun X := schattenFourSpaceLinearEquiv.symm
    (finiteKernelMatrix s (finiteKernelSchattenFourLinearEquiv X))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def finiteKernelCompression (s : Finset I) :
    FiniteKernelSchattenFour I →L[ℂ] SchattenFourSpace s s :=
  (finiteKernelCompressionLinear s).mkContinuous 1 (fun X => by
    simpa only [one_mul] using
      finiteKernelMatrix_schattenFour_le s (finiteKernelSchattenFourLinearEquiv X))

def kernelSchattenFourCompression (s : Finset I) :
    KernelSchattenFourCompletion I →L[ℂ] SchattenFourSpace s s :=
  (finiteKernelCompression s).extend kernelSchattenFourCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourCoreToCompletion_dense kernelSchattenFourCoreToCompletion.isometry.isUniformInducing

@[simp] theorem kernelSchattenFourCompression_inclusion (s : Finset I) (X : FiniteKernel I) :
    kernelSchattenFourCompression s (kernelSchattenFourInclusion X) =
      schattenFourSpaceLinearEquiv.symm (finiteKernelMatrix s X) :=
  ContinuousLinearMap.extend_eq (finiteKernelCompression s)
    kernelSchattenFourCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourCoreToCompletion_dense kernelSchattenFourCoreToCompletion.isometry.isUniformInducing
    (finiteKernelSchattenFourLinearEquiv.symm X)

theorem kernelSchattenFourCompression_norm_le (s : Finset I) (Z : KernelSchattenFourCompletion I) :
    ‖kernelSchattenFourCompression s Z‖ ≤ ‖Z‖ := by
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_le (kernelSchattenFourCompression s).continuous.norm continuous_norm) _ Z
  intro X
  change ‖kernelSchattenFourCompression s
    (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))‖ ≤ _
  rw [kernelSchattenFourCompression_inclusion, kernelSchattenFourCoreToCompletion.norm_map]
  exact finiteKernelMatrix_schattenFour_le s (finiteKernelSchattenFourLinearEquiv X)

theorem kernelSchattenFourCompression_opNorm_le (s : Finset I) :
    ‖kernelSchattenFourCompression s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  simpa only [one_mul] using kernelSchattenFourCompression_norm_le s Z

theorem kernelSchattenFourCompression_inclusion_norm {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) :
    ‖kernelSchattenFourCompression s (kernelSchattenFourInclusion X)‖ =
      ‖kernelSchattenFourInclusion X‖ := by
  rw [kernelSchattenFourCompression_inclusion, kernelSchattenFourInclusion_norm,
    schattenFourSpace_ofMatrix_norm, finiteKernelFourNorm_eq X s hX]

/-- The completed norm is recovered by all finite coordinate compressions. -/
theorem kernelSchattenFour_norm_le_of_compressions (Z : KernelSchattenFourCompletion I)
    (D : ℝ) (hD : ∀ s : Finset I, ‖kernelSchattenFourCompression s Z‖ ≤ D) : ‖Z‖ ≤ D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨X, hX⟩ := (kernelSchattenFourCoreToCompletion_dense (I := I)).exists_dist_lt Z
    (half_pos hε)
  let Y : KernelSchattenFourCompletion I := kernelSchattenFourCoreToCompletion X
  let s := finiteKernelCoordinates (finiteKernelSchattenFourLinearEquiv X)
  have hZY : ‖Z - Y‖ < ε / 2 := by simpa only [dist_eq_norm] using hX
  have hYX : ‖Y - Z‖ < ε / 2 := by rw [norm_sub_rev]; exact hZY
  have hYn : ‖kernelSchattenFourCompression s Y‖ = ‖Y‖ :=
    kernelSchattenFourCompression_inclusion_norm
      (finiteKernelSupported_coordinates (finiteKernelSchattenFourLinearEquiv X))
  have hY : ‖Y‖ ≤ ‖Y - Z‖ + D := by
    rw [← hYn]
    calc
      ‖kernelSchattenFourCompression s Y‖ =
          ‖kernelSchattenFourCompression s (Y - Z) + kernelSchattenFourCompression s Z‖ := by
        rw [← map_add, sub_add_cancel]
      _ ≤ ‖kernelSchattenFourCompression s (Y - Z)‖ + ‖kernelSchattenFourCompression s Z‖ :=
        norm_add_le _ _
      _ ≤ ‖Y - Z‖ + D := add_le_add (kernelSchattenFourCompression_norm_le s _) (hD s)
  have hZ : ‖Z‖ ≤ ‖Z - Y‖ + ‖Y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (Z - Y) Y
  linarith

theorem kernelSchattenFour_eq_zero_of_compressions (Z : KernelSchattenFourCompletion I)
    (hZ : ∀ s : Finset I, kernelSchattenFourCompression s Z = 0) : Z = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply kernelSchattenFour_norm_le_of_compressions Z 0
  intro s
  rw [hZ s, norm_zero]

end Parcet.Recovery
