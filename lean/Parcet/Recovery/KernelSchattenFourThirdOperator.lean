import Parcet.Recovery.FiniteKernelOperator
import Parcet.Recovery.KernelSchattenFourThirdCompression
import Parcet.Recovery.SchattenFourThirdNormComparison

/-!
# A compact-operator realization of the kernel S4/3 completion

The literal action of finite kernels extends contractively to bounded
operators on ell2. Every resulting operator is compact. Finite coordinate
compressions agree with the independent S4/3 compression maps, which recover
the completed norm and prove injectivity. No surjectivity onto an
independently defined infinite Schatten ideal is asserted.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace
open scoped Matrix Matrix.L2OpNorm

attribute [local instance] Classical.propDecidable

variable {I : Type*}

theorem finiteKernelFourNorm_le_fourThirdNorm (X : FiniteKernel I) :
    finiteKernelFourNorm X ≤ finiteKernelFourThirdNorm X :=
  schattenFour_le_traceFunctional_norm (finiteKernelMatrix (finiteKernelCoordinates X) X)

theorem finiteKernelOperator_fourThird_norm_le (X : FiniteKernel I) :
    ‖finiteKernelOperator X‖ ≤ finiteKernelFourThirdNorm X :=
  (finiteKernelOperator_norm_le X).trans (finiteKernelFourNorm_le_fourThirdNorm X)

def finiteKernelFourThirdOperatorCore : FiniteKernelSchattenFourThird I →L[ℂ] GroupOperator I :=
  (finiteKernelOperator.comp finiteKernelSchattenFourThirdLinearEquiv.toLinearMap).mkContinuous 1
    (fun X => by simpa only [one_mul] using
      finiteKernelOperator_fourThird_norm_le (finiteKernelSchattenFourThirdLinearEquiv X))

/-- The actual bounded Hilbert operator represented by an element of the S4/3 completion. -/
def kernelSchattenFourThirdOperator : KernelSchattenFourThirdCompletion I →L[ℂ] GroupOperator I :=
  finiteKernelFourThirdOperatorCore.extend kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourThirdCoreToCompletion_dense kernelSchattenFourThirdCoreToCompletion.isometry.isUniformInducing

@[simp] theorem kernelSchattenFourThirdOperator_inclusion (X : FiniteKernel I) :
    kernelSchattenFourThirdOperator (kernelSchattenFourThirdInclusion X) = finiteKernelOperator X :=
  ContinuousLinearMap.extend_eq finiteKernelFourThirdOperatorCore
    kernelSchattenFourThirdCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourThirdCoreToCompletion_dense kernelSchattenFourThirdCoreToCompletion.isometry.isUniformInducing
    (finiteKernelSchattenFourThirdLinearEquiv.symm X)

theorem kernelSchattenFourThirdOperator_norm_le (Z : KernelSchattenFourThirdCompletion I) :
    ‖kernelSchattenFourThirdOperator Z‖ ≤ ‖Z‖ := by
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_le kernelSchattenFourThirdOperator.continuous.norm continuous_norm) _ Z
  intro X
  change ‖kernelSchattenFourThirdOperator
    (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))‖ ≤ _
  rw [kernelSchattenFourThirdOperator_inclusion, kernelSchattenFourThirdCoreToCompletion.norm_map]
  exact finiteKernelOperator_fourThird_norm_le (finiteKernelSchattenFourThirdLinearEquiv X)

theorem kernelSchattenFourThirdOperator_opNorm_le :
    ‖kernelSchattenFourThirdOperator (I := I)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  simpa only [one_mul] using kernelSchattenFourThirdOperator_norm_le Z

theorem kernelSchattenFourThirdOperator_isCompact (Z : KernelSchattenFourThirdCompletion I) :
    IsCompactOperator (kernelSchattenFourThirdOperator Z) := by
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_setOf_isCompactOperator.preimage kernelSchattenFourThirdOperator.continuous) _ Z
  intro X
  change IsCompactOperator (kernelSchattenFourThirdOperator
    (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X)))
  rw [kernelSchattenFourThirdOperator_inclusion]
  exact finiteKernelOperator_isCompact _

/-- Coordinate evaluation on the completed kernel space. -/
def kernelSchattenFourThirdCoefficient (i j : I) : KernelSchattenFourThirdCompletion I →L[ℂ] ℂ :=
  (kernelOperatorCoefficient i j).comp kernelSchattenFourThirdOperator

@[simp] theorem kernelSchattenFourThirdCoefficient_inclusion (i j : I) (X : FiniteKernel I) :
    kernelSchattenFourThirdCoefficient i j (kernelSchattenFourThirdInclusion X) = X (i, j) := by
  change kernelOperatorCoefficient i j
    (kernelSchattenFourThirdOperator (kernelSchattenFourThirdInclusion X)) = _
  rw [kernelSchattenFourThirdOperator_inclusion, finiteKernelOperator_coefficient]

theorem kernelSchattenFourThirdCoefficient_norm_le (i j : I) (Z : KernelSchattenFourThirdCompletion I) :
    ‖kernelSchattenFourThirdCoefficient i j Z‖ ≤ ‖Z‖ :=
  (kernelOperatorCoefficient_norm_bound i j _).trans (kernelSchattenFourThirdOperator_norm_le Z)

def schattenFourThirdEntry {A : Type*} [Fintype A] (i j : A) : SchattenFourThirdSpace A →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => schattenFourThirdSpaceLinearEquiv X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Finite matrix restriction and ambient operator coefficients agree after completion. -/
theorem kernelSchattenFourThirdOperator_compression_entry (s : Finset I)
    (Z : KernelSchattenFourThirdCompletion I) (i j : s) :
    kernelOperatorCoefficient (i : I) (j : I) (kernelSchattenFourThirdOperator Z) =
      schattenFourThirdSpaceLinearEquiv (kernelSchattenFourThirdCompression s Z) i j := by
  change ((kernelOperatorCoefficient (i : I) (j : I)).comp kernelSchattenFourThirdOperator) Z =
    ((schattenFourThirdEntry i j).comp (kernelSchattenFourThirdCompression s)) Z
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_eq ((kernelOperatorCoefficient (i : I) (j : I)).comp
      kernelSchattenFourThirdOperator).continuous
      ((schattenFourThirdEntry i j).comp (kernelSchattenFourThirdCompression s)).continuous) _ Z
  intro X
  change kernelOperatorCoefficient (i : I) (j : I)
      (kernelSchattenFourThirdOperator (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))) =
    schattenFourThirdSpaceLinearEquiv
      (kernelSchattenFourThirdCompression s
        (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))) i j
  rw [kernelSchattenFourThirdOperator_inclusion, kernelSchattenFourThirdCompression_inclusion,
    finiteKernelOperator_coefficient]
  rfl

theorem kernelSchattenFourThirdOperator_compression (s : Finset I) (Z : KernelSchattenFourThirdCompletion I) :
    finiteCompressionMatrix (Subtype.val : s → I) Subtype.val_injective
      (kernelSchattenFourThirdOperator Z) =
        schattenFourThirdSpaceLinearEquiv (kernelSchattenFourThirdCompression s Z) := by
  ext i j
  rw [finiteCompressionMatrix_apply, ← kernelOperatorCoefficient_apply]
  exact kernelSchattenFourThirdOperator_compression_entry s Z i j

theorem kernelSchattenFourThirdOperator_eq_zero_iff (Z : KernelSchattenFourThirdCompletion I) :
    kernelSchattenFourThirdOperator Z = 0 ↔ Z = 0 := by
  constructor
  · intro hZ
    apply kernelSchattenFourThird_eq_zero_of_compressions Z
    intro s
    apply schattenFourThirdSpaceLinearEquiv.injective
    ext i j
    change schattenFourThirdSpaceLinearEquiv (kernelSchattenFourThirdCompression s Z) i j = 0
    rw [← kernelSchattenFourThirdOperator_compression_entry, hZ, map_zero]
  · rintro rfl
    exact map_zero _

theorem kernelSchattenFourThirdOperator_injective :
    Function.Injective (kernelSchattenFourThirdOperator (I := I)) := by
  intro Z W h
  apply sub_eq_zero.mp
  apply (kernelSchattenFourThirdOperator_eq_zero_iff (Z - W)).mp
  rw [map_sub, h, sub_self]

/-- The completed norm is the least uniform S4/3 bound on its actual finite compressions. -/
theorem kernelSchattenFourThird_norm_le_of_operator_compressions (Z : KernelSchattenFourThirdCompletion I)
    (D : ℝ) (hD : ∀ s : Finset I,
      ‖schattenFourThirdSpaceLinearEquiv.symm
        (finiteCompressionMatrix (Subtype.val : s → I) Subtype.val_injective
          (kernelSchattenFourThirdOperator Z))‖ ≤ D) : ‖Z‖ ≤ D := by
  apply kernelSchattenFourThird_norm_le_of_compressions Z D
  intro s
  simpa only [kernelSchattenFourThirdOperator_compression] using hD s

theorem kernelSchattenFourThird_norm_le_of_fractional_compressions
    (Z : KernelSchattenFourThirdCompletion I) (D : ℝ)
    (hD : ∀ s : Finset I,
      schattenFourThird (finiteCompressionMatrix (Subtype.val : s → I) Subtype.val_injective
        (kernelSchattenFourThirdOperator Z)) ≤ D) : ‖Z‖ ≤ D := by
  apply kernelSchattenFourThird_norm_le_of_operator_compressions Z D
  intro s
  rw [schattenFourThirdSpace_norm_formula]
  exact hD s

end Parcet.Recovery
