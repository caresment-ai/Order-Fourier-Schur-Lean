import Parcet.Recovery.FiniteKernelSchattenFourThird
import Parcet.Recovery.KernelSchurCompletion
import Parcet.Recovery.SchurFourThirdNorm

/-!
# Actual Schur multipliers on the four-thirds kernel completion

The domain and codomain carry the proved fractional trace norm. The same
entrywise kernel action extends continuously to this separate completion.
-/

noncomputable section

namespace Parcet.Recovery

variable {I G : Type*} [Group G]

theorem finiteSchurFourThirdTestNorm_mem (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    finiteSchurFourThirdTestNorm a ∈ finiteSchurFourThirdUpperBounds a := by
  have hn : (finiteSchurUpperBounds a).Nonempty := by
    simpa only [finiteSchurFourThirdUpperBounds_eq] using hne
  simpa only [finiteSchurFourThirdUpperBounds_eq, finiteSchurFourThirdTestNorm_eq] using
    finiteSchurTestNorm_mem a hn

theorem finiteSchurFourThirdTestNorm_le (a : G → ℂ) {D : ℝ}
    (hD : D ∈ finiteSchurFourThirdUpperBounds a) : finiteSchurFourThirdTestNorm a ≤ D := by
  rw [finiteSchurFourThirdTestNorm_eq]
  apply finiteSchurTestNorm_le a
  simpa only [finiteSchurFourThirdUpperBounds_eq] using hD

theorem finiteSchurFourThirdUpperBounds_all {A : Type*} [Fintype A]
    (a : G → ℂ) {D : ℝ} (hD : D ∈ finiteSchurFourThirdUpperBounds a)
    (w : A → G) (X : SchattenFourThirdSpace A) :
    ‖finiteSectionSchurFourThirdContinuous w a X‖ ≤ D * ‖X‖ := by
  have hD4 : D ∈ finiteSchurUpperBounds a := by
    simpa only [finiteSchurFourThirdUpperBounds_eq] using hD
  have hop : ‖finiteSectionSchurFourThirdContinuous w a‖ ≤ D := by
    rw [finiteSectionSchurFourThirdContinuous_opNorm_eq]
    exact (finiteSectionSchurContinuous_opNorm_le_iff w a hD.1).mpr
      (finiteSchurUpperBounds_all a hD4 w)
  exact ((finiteSectionSchurFourThirdContinuous w a).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg X))

theorem finiteKernelSchur_fourThirdNorm_bound (w : I → G) (a : G → ℂ)
    {D : ℝ} (hD : D ∈ finiteSchurFourThirdUpperBounds a) (X : FiniteKernel I) :
    finiteKernelFourThirdNorm (finiteKernelSchur w a X) ≤ D * finiteKernelFourThirdNorm X := by
  rw [finiteKernelFourThirdNorm_eq _ (finiteKernelCoordinates X)
    ((finiteKernelSupported_coordinates X).schur w a)]
  exact finiteSchurFourThirdUpperBounds_all a hD
    (fun i : finiteKernelCoordinates X => w i)
    (schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix (finiteKernelCoordinates X) X))

def finiteKernelFourThirdSchurLinear (w : I → G) (a : G → ℂ) :
    FiniteKernelSchattenFourThird I →ₗ[ℂ] FiniteKernelSchattenFourThird I where
  toFun X := finiteKernelSchattenFourThirdLinearEquiv.symm
    (finiteKernelSchur w a (finiteKernelSchattenFourThirdLinearEquiv X))
  map_add' X Y := by
    apply finiteKernelSchattenFourThirdLinearEquiv.injective
    exact finiteKernelSchur_add w a _ _
  map_smul' c X := by
    apply finiteKernelSchattenFourThirdLinearEquiv.injective
    exact finiteKernelSchur_smul w a c _

def finiteKernelFourThirdSchurContinuous (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    FiniteKernelSchattenFourThird I →L[ℂ] FiniteKernelSchattenFourThird I :=
  (finiteKernelFourThirdSchurLinear w a).mkContinuous (finiteSchurFourThirdTestNorm a)
    (fun X => finiteKernelSchur_fourThirdNorm_bound w a (finiteSchurFourThirdTestNorm_mem a hne)
      (finiteKernelSchattenFourThirdLinearEquiv X))

def kernelSchattenFourThirdCoreToCompletion :
    FiniteKernelSchattenFourThird I →ₗᵢ[ℂ] KernelSchattenFourThirdCompletion I :=
  UniformSpace.Completion.toComplₗᵢ

theorem kernelSchattenFourThirdCoreToCompletion_dense :
    DenseRange (kernelSchattenFourThirdCoreToCompletion (I := I)) :=
  UniformSpace.Completion.denseRange_coe

def kernelFourThirdSchurCore (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    FiniteKernelSchattenFourThird I →L[ℂ] KernelSchattenFourThirdCompletion I :=
  kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap.comp
    (finiteKernelFourThirdSchurContinuous w a hne)

def kernelFourThirdSchur (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    KernelSchattenFourThirdCompletion I →L[ℂ] KernelSchattenFourThirdCompletion I :=
  (kernelFourThirdSchurCore w a hne).extend
    kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourThirdCoreToCompletion_dense
    kernelSchattenFourThirdCoreToCompletion.isometry.isUniformInducing

theorem kernelFourThirdSchur_inclusion (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (X : FiniteKernel I) :
    kernelFourThirdSchur w a hne (kernelSchattenFourThirdInclusion X) =
      kernelSchattenFourThirdInclusion (finiteKernelSchur w a X) :=
  ContinuousLinearMap.extend_eq (kernelFourThirdSchurCore w a hne)
    kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourThirdCoreToCompletion_dense
    kernelSchattenFourThirdCoreToCompletion.isometry.isUniformInducing
    (finiteKernelSchattenFourThirdLinearEquiv.symm X)

theorem kernelFourThirdSchur_opNorm_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    ‖kernelFourThirdSchur w a hne‖ ≤ finiteSchurFourThirdTestNorm a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (finiteSchurFourThirdTestNorm_mem a hne).1
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_le (kernelFourThirdSchur w a hne).continuous.norm
      (continuous_const.mul continuous_norm))
  intro Z
  change ‖kernelFourThirdSchur w a hne
    (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv Z))‖ ≤ _
  rw [kernelFourThirdSchur_inclusion, kernelSchattenFourThirdInclusion_norm,
    kernelSchattenFourThirdCoreToCompletion.norm_map]
  exact finiteKernelSchur_fourThirdNorm_bound w a (finiteSchurFourThirdTestNorm_mem a hne)
    (finiteKernelSchattenFourThirdLinearEquiv Z)

theorem kernelFourThirdSchur_fromMatrix {A : Type*} [Fintype A]
    (e : A ↪ I) (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (X : Matrix A A ℂ) :
    kernelFourThirdSchur w a hne (kernelSchattenFourThirdInclusion (finiteKernelFromMatrix e X)) =
      kernelSchattenFourThirdInclusion
        (finiteKernelFromMatrix e (finiteSectionSchur (fun i => w (e i)) a X)) := by
  rw [kernelFourThirdSchur_inclusion, finiteKernelSchur_fromMatrix]

end Parcet.Recovery
