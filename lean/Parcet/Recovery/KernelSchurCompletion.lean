import Parcet.Recovery.FiniteKernelMatrixEmbedding

/-!
# Schur multipliers on the completion of finite kernels

Every admissible uniform finite-section bound yields an actual continuous
Schur multiplier on the concrete kernel completion. Its action on every
finitely supported kernel is the literal entrywise group multiplier.
-/

noncomputable section

namespace Parcet.Recovery

variable {I G : Type*} [Group G]

def finiteKernelSchur (w : I → G) (a : G → ℂ) (X : FiniteKernel I) : FiniteKernel I := by
  classical
  exact Finsupp.onFinset X.support (fun p => a (w p.1 * (w p.2)⁻¹) * X p)
    (fun p hp => Finsupp.mem_support_iff.mpr (fun hX => hp (by simp [hX])))

@[simp] theorem finiteKernelSchur_apply (w : I → G) (a : G → ℂ)
    (X : FiniteKernel I) (i j : I) :
    finiteKernelSchur w a X (i, j) = a (w i * (w j)⁻¹) * X (i, j) := rfl

theorem finiteKernelSchur_add (w : I → G) (a : G → ℂ) (X Y : FiniteKernel I) :
    finiteKernelSchur w a (X + Y) = finiteKernelSchur w a X + finiteKernelSchur w a Y := by
  ext p
  exact mul_add _ _ _

theorem finiteKernelSchur_smul (w : I → G) (a : G → ℂ) (c : ℂ) (X : FiniteKernel I) :
    finiteKernelSchur w a (c • X) = c • finiteKernelSchur w a X := by
  ext p
  change a (w p.1 * (w p.2)⁻¹) * (c * X p) = c * (a (w p.1 * (w p.2)⁻¹) * X p)
  ring

theorem FiniteKernelSupported.schur {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) (w : I → G) (a : G → ℂ) :
    FiniteKernelSupported (finiteKernelSchur w a X) s := by
  intro i j hij
  apply hX i j
  intro hx
  exact hij (by simp [hx])

theorem finiteKernelSchur_fourNorm_bound (w : I → G) (a : G → ℂ)
    {D : ℝ} (hD : D ∈ finiteSchurUpperBounds a) (X : FiniteKernel I) :
    finiteKernelFourNorm (finiteKernelSchur w a X) ≤ D * finiteKernelFourNorm X := by
  rw [finiteKernelFourNorm_eq _ (finiteKernelCoordinates X)
    ((finiteKernelSupported_coordinates X).schur w a)]
  exact finiteSchurUpperBounds_all a hD (fun i : finiteKernelCoordinates X => w i)
    (finiteKernelMatrix (finiteKernelCoordinates X) X)

theorem finiteKernelSchur_fromMatrix {A : Type*} [Fintype A]
    (e : A ↪ I) (w : I → G) (a : G → ℂ) (X : Matrix A A ℂ) :
    finiteKernelSchur w a (finiteKernelFromMatrix e X) =
      finiteKernelFromMatrix e (finiteSectionSchur (fun i => w (e i)) a X) := by
  ext p
  by_cases hp : p ∈ Set.range (e.prodMap e)
  · obtain ⟨⟨i, j⟩, rfl⟩ := hp
    change finiteKernelSchur w a (finiteKernelFromMatrix e X) (e i, e j) =
      finiteKernelFromMatrix e (finiteSectionSchur (fun i => w (e i)) a X) (e i, e j)
    simp only [finiteKernelSchur_apply, finiteKernelFromMatrix_apply, finiteSectionSchur]
  · change a (w p.1 * (w p.2)⁻¹) * finiteKernelFromMatrix e X p = _
    rw [finiteKernelFromMatrix_zero_off e X p hp, mul_zero,
      finiteKernelFromMatrix_zero_off e _ p hp]

def finiteKernelSchurLinear (w : I → G) (a : G → ℂ) :
    FiniteKernelSchattenFour I →ₗ[ℂ] FiniteKernelSchattenFour I where
  toFun X := finiteKernelSchattenFourLinearEquiv.symm
    (finiteKernelSchur w a (finiteKernelSchattenFourLinearEquiv X))
  map_add' X Y := by
    apply finiteKernelSchattenFourLinearEquiv.injective
    exact finiteKernelSchur_add w a _ _
  map_smul' c X := by
    apply finiteKernelSchattenFourLinearEquiv.injective
    exact finiteKernelSchur_smul w a c _

def finiteKernelSchurContinuous (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    FiniteKernelSchattenFour I →L[ℂ] FiniteKernelSchattenFour I :=
  (finiteKernelSchurLinear w a).mkContinuous (finiteSchurTestNorm a)
    (fun X => finiteKernelSchur_fourNorm_bound w a (finiteSchurTestNorm_mem a hne)
      (finiteKernelSchattenFourLinearEquiv X))

theorem finiteKernelSchurContinuous_opNorm_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    ‖finiteKernelSchurContinuous w a hne‖ ≤ finiteSchurTestNorm a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (finiteSchurTestNorm_mem a hne).1
  intro X
  exact finiteKernelSchur_fourNorm_bound w a (finiteSchurTestNorm_mem a hne)
    (finiteKernelSchattenFourLinearEquiv X)

def kernelSchattenFourCoreToCompletion :
    FiniteKernelSchattenFour I →ₗᵢ[ℂ] KernelSchattenFourCompletion I :=
  UniformSpace.Completion.toComplₗᵢ

theorem kernelSchattenFourCoreToCompletion_dense :
    DenseRange (kernelSchattenFourCoreToCompletion (I := I)) :=
  UniformSpace.Completion.denseRange_coe

def kernelSchurCore (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    FiniteKernelSchattenFour I →L[ℂ] KernelSchattenFourCompletion I :=
  kernelSchattenFourCoreToCompletion.toContinuousLinearMap.comp (finiteKernelSchurContinuous w a hne)

def kernelSchur (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    KernelSchattenFourCompletion I →L[ℂ] KernelSchattenFourCompletion I :=
  (kernelSchurCore w a hne).extend kernelSchattenFourCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourCoreToCompletion_dense kernelSchattenFourCoreToCompletion.isometry.isUniformInducing

theorem kernelSchur_inclusion (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (X : FiniteKernel I) :
    kernelSchur w a hne (kernelSchattenFourInclusion X) =
      kernelSchattenFourInclusion (finiteKernelSchur w a X) :=
  ContinuousLinearMap.extend_eq (kernelSchurCore w a hne)
    kernelSchattenFourCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourCoreToCompletion_dense kernelSchattenFourCoreToCompletion.isometry.isUniformInducing
    (finiteKernelSchattenFourLinearEquiv.symm X)

theorem kernelSchur_opNorm_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    ‖kernelSchur w a hne‖ ≤ finiteSchurTestNorm a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (finiteSchurTestNorm_mem a hne).1
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_le (kernelSchur w a hne).continuous.norm (continuous_const.mul continuous_norm))
  intro Z
  change ‖kernelSchur w a hne
    (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv Z))‖ ≤ _
  rw [kernelSchur_inclusion, kernelSchattenFourInclusion_norm]
  rw [kernelSchattenFourCoreToCompletion.norm_map]
  exact finiteKernelSchur_fourNorm_bound w a (finiteSchurTestNorm_mem a hne)
    (finiteKernelSchattenFourLinearEquiv Z)

theorem kernelSchur_fromMatrix {A : Type*} [Fintype A]
    (e : A ↪ I) (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (X : Matrix A A ℂ) :
    kernelSchur w a hne (kernelSchattenFourInclusion (finiteKernelFromMatrix e X)) =
      kernelSchattenFourInclusion
        (finiteKernelFromMatrix e (finiteSectionSchur (fun i => w (e i)) a X)) := by
  rw [kernelSchur_inclusion, finiteKernelSchur_fromMatrix]

end Parcet.Recovery
