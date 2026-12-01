import Parcet.Recovery.FiniteKernelMatrixEmbedding
import Parcet.Recovery.SchattenFourThirdCompression

/-!
# The genuine four-thirds norm and completion of finite kernels

The finite support matrix carries the actual SchattenFourThirdSpace norm.
Its previously proved fractional CFC trace formula identifies this norm.
Zero-extension isometry proves independence of the finite containing set.
This is a separate normed core and completion from the fourth-norm model.
-/

noncomputable section

namespace Parcet.Recovery

variable {I : Type*}

def finiteKernelFourThirdNorm (X : FiniteKernel I) : ℝ :=
  ‖schattenFourThirdSpaceLinearEquiv.symm
    (finiteKernelMatrix (finiteKernelCoordinates X) X)‖

theorem finiteKernelFourThirdNorm_eq (X : FiniteKernel I) (s : Finset I)
    (hX : FiniteKernelSupported X s) :
    finiteKernelFourThirdNorm X =
      ‖schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s X)‖ := by
  classical
  rw [finiteKernelMatrix_zeroExtend (finiteKernelSupported_coordinates X)
    hX.coordinates_subset]
  exact (schattenFourTraceFunctional_schattenZeroExtend_norm
    (finiteKernelSetEmbedding hX.coordinates_subset)
    (finiteKernelMatrix (finiteKernelCoordinates X) X)).symm

theorem finiteKernelFourThirdNorm_formula [DecidableEq I] (X : FiniteKernel I) (s : Finset I)
    (hX : FiniteKernelSupported X s) :
    finiteKernelFourThirdNorm X = schattenFourThird (finiteKernelMatrix s X) := by
  classical
  rw [finiteKernelFourThirdNorm_eq X s hX, schattenFourThirdSpace_norm_formula]
  rfl

theorem finiteKernelFourThirdNorm_nonneg (X : FiniteKernel I) :
    0 ≤ finiteKernelFourThirdNorm X := norm_nonneg _

theorem finiteKernelFourThirdNorm_smul (c : ℂ) (X : FiniteKernel I) :
    finiteKernelFourThirdNorm (c • X) = ‖c‖ * finiteKernelFourThirdNorm X := by
  rw [finiteKernelFourThirdNorm_eq _ (finiteKernelCoordinates X)
    ((finiteKernelSupported_coordinates X).smul c)]
  exact norm_smul c (schattenFourThirdSpaceLinearEquiv.symm
    (finiteKernelMatrix (finiteKernelCoordinates X) X))

theorem finiteKernelFourThirdNorm_add_le (X Y : FiniteKernel I) :
    finiteKernelFourThirdNorm (X + Y) ≤
      finiteKernelFourThirdNorm X + finiteKernelFourThirdNorm Y := by
  classical
  let s := finiteKernelCoordinates X ∪ finiteKernelCoordinates Y
  have hX : FiniteKernelSupported X s :=
    (finiteKernelSupported_coordinates X).mono Finset.subset_union_left
  have hY : FiniteKernelSupported Y s :=
    (finiteKernelSupported_coordinates Y).mono Finset.subset_union_right
  rw [finiteKernelFourThirdNorm_eq _ s (hX.add hY), finiteKernelFourThirdNorm_eq _ s hX,
    finiteKernelFourThirdNorm_eq _ s hY]
  exact norm_add_le (schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s X))
    (schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s Y))

theorem finiteKernelFourThirdNorm_eq_zero_iff (X : FiniteKernel I) :
    finiteKernelFourThirdNorm X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro h
    have hm : finiteKernelMatrix (finiteKernelCoordinates X) X = 0 := by
      exact congrArg schattenFourThirdSpaceLinearEquiv (norm_eq_zero.mp h)
    ext p
    by_contra hp
    have hs := finiteKernelSupported_coordinates X p.1 p.2 hp
    exact hp (congrFun (congrFun hm ⟨p.1, hs.1⟩) ⟨p.2, hs.2⟩)
  · rintro rfl
    exact norm_zero

abbrev FiniteKernelSchattenFourThird (I : Type*) := WithLp (4 / 3) (FiniteKernel I)

instance finiteKernelSchattenFourThirdNorm : Norm (FiniteKernelSchattenFourThird I) where
  norm X := finiteKernelFourThirdNorm ((WithLp.equiv (4 / 3) (FiniteKernel I)) X)

private def finiteKernelSchattenFourThirdNormCore :
    NormedSpace.Core ℂ (FiniteKernelSchattenFourThird I) where
  norm_nonneg X := finiteKernelFourThirdNorm_nonneg ((WithLp.equiv (4 / 3) (FiniteKernel I)) X)
  norm_smul c X := finiteKernelFourThirdNorm_smul c ((WithLp.equiv (4 / 3) (FiniteKernel I)) X)
  norm_triangle X Y := finiteKernelFourThirdNorm_add_le
    ((WithLp.equiv (4 / 3) (FiniteKernel I)) X) ((WithLp.equiv (4 / 3) (FiniteKernel I)) Y)
  norm_eq_zero_iff X := finiteKernelFourThirdNorm_eq_zero_iff
    ((WithLp.equiv (4 / 3) (FiniteKernel I)) X)

instance finiteKernelSchattenFourThirdNormedAddCommGroup :
    NormedAddCommGroup (FiniteKernelSchattenFourThird I) :=
  NormedAddCommGroup.ofCore (finiteKernelSchattenFourThirdNormCore (I := I))

instance finiteKernelSchattenFourThirdNormedSpace : NormedSpace ℂ (FiniteKernelSchattenFourThird I) :=
  NormedSpace.ofCore (finiteKernelSchattenFourThirdNormCore (I := I))

def finiteKernelSchattenFourThirdLinearEquiv :
    FiniteKernelSchattenFourThird I ≃ₗ[ℂ] FiniteKernel I where
  toEquiv := WithLp.equiv (4 / 3) (FiniteKernel I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev KernelSchattenFourThirdCompletion (I : Type*) :=
  UniformSpace.Completion (FiniteKernelSchattenFourThird I)

theorem kernelSchattenFourThirdCompletion_complete (I : Type*) :
    CompleteSpace (KernelSchattenFourThirdCompletion I) := inferInstance

def kernelSchattenFourThirdInclusion (X : FiniteKernel I) : KernelSchattenFourThirdCompletion I :=
  (finiteKernelSchattenFourThirdLinearEquiv.symm X : KernelSchattenFourThirdCompletion I)

theorem kernelSchattenFourThirdInclusion_norm (X : FiniteKernel I) :
    ‖kernelSchattenFourThirdInclusion X‖ = finiteKernelFourThirdNorm X := by
  rw [kernelSchattenFourThirdInclusion, UniformSpace.Completion.norm_coe]
  rfl

theorem finiteKernelFromMatrix_fourThirdNorm {A : Type*} [Fintype A]
    (e : A ↪ I) (X : Matrix A A ℂ) :
    finiteKernelFourThirdNorm (finiteKernelFromMatrix e X) =
      ‖schattenFourThirdSpaceLinearEquiv.symm X‖ := by
  classical
  rw [finiteKernelFourThirdNorm_eq _ (finiteKernelMatrixRange e)
    (finiteKernelFromMatrix_supported e X)]
  let f := (finiteKernelMatrixRangeEquiv e).toEmbedding
  have hm : finiteKernelMatrix (finiteKernelMatrixRange e) (finiteKernelFromMatrix e X) =
      schattenZeroExtend f f X := by
    ext i j
    obtain ⟨k, rfl⟩ := (finiteKernelMatrixRangeEquiv e).surjective i
    obtain ⟨l, rfl⟩ := (finiteKernelMatrixRangeEquiv e).surjective j
    exact (finiteKernelFromMatrix_apply e X k l).trans
      (schattenZeroExtend_apply f f X k l).symm
  rw [hm]
  exact schattenFourTraceFunctional_schattenZeroExtend_norm f X

def finiteKernelSchattenFourThirdEmbedding {A : Type*} [Fintype A] (e : A ↪ I) :
    SchattenFourThirdSpace A →ₗᵢ[ℂ] FiniteKernelSchattenFourThird I where
  toFun X := finiteKernelSchattenFourThirdLinearEquiv.symm
    (finiteKernelFromMatrix e (schattenFourThirdSpaceLinearEquiv X))
  map_add' X Y := by
    apply finiteKernelSchattenFourThirdLinearEquiv.injective
    exact finiteKernelFromMatrix_add e _ _
  map_smul' c X := by
    apply finiteKernelSchattenFourThirdLinearEquiv.injective
    exact finiteKernelFromMatrix_smul e c _
  norm_map' X := finiteKernelFromMatrix_fourThirdNorm e (schattenFourThirdSpaceLinearEquiv X)

def kernelSchattenFourThirdFiniteEmbedding {A : Type*} [Fintype A] (e : A ↪ I) :
    SchattenFourThirdSpace A →ₗᵢ[ℂ] KernelSchattenFourThirdCompletion I :=
  UniformSpace.Completion.toComplₗᵢ.comp (finiteKernelSchattenFourThirdEmbedding e)

theorem kernelSchattenFourThirdInclusion_fromMatrix_norm {A : Type*} [Fintype A]
    (e : A ↪ I) (X : Matrix A A ℂ) :
    ‖kernelSchattenFourThirdInclusion (finiteKernelFromMatrix e X)‖ =
      ‖schattenFourThirdSpaceLinearEquiv.symm X‖ := by
  rw [kernelSchattenFourThirdInclusion_norm, finiteKernelFromMatrix_fourThirdNorm]

end Parcet.Recovery
