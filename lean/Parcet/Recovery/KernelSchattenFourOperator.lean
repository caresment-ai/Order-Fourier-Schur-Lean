import Parcet.Recovery.FiniteKernelOperator
import Parcet.Recovery.KernelSchattenFourCompression

/-!
# A compact-operator realization of the kernel S4 completion

The literal action of finite kernels extends contractively to bounded
operators on ell2. Every resulting operator is compact. Finite coordinate
compressions agree with the independent S4 compression maps, which recover
the completed norm and prove injectivity. No surjectivity onto an
independently defined infinite Schatten ideal is asserted.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.GroupTrace
open scoped Matrix Matrix.L2OpNorm

attribute [local instance] Classical.propDecidable

variable {I : Type*}

def finiteKernelOperatorCore : FiniteKernelSchattenFour I →L[ℂ] GroupOperator I :=
  (finiteKernelOperator.comp finiteKernelSchattenFourLinearEquiv.toLinearMap).mkContinuous 1
    (fun X => by simpa only [one_mul] using
      finiteKernelOperator_norm_le (finiteKernelSchattenFourLinearEquiv X))

/-- The actual bounded Hilbert operator represented by an element of the S4 completion. -/
def kernelSchattenFourOperator : KernelSchattenFourCompletion I →L[ℂ] GroupOperator I :=
  finiteKernelOperatorCore.extend kernelSchattenFourCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourCoreToCompletion_dense kernelSchattenFourCoreToCompletion.isometry.isUniformInducing

@[simp] theorem kernelSchattenFourOperator_inclusion (X : FiniteKernel I) :
    kernelSchattenFourOperator (kernelSchattenFourInclusion X) = finiteKernelOperator X :=
  ContinuousLinearMap.extend_eq finiteKernelOperatorCore
    kernelSchattenFourCoreToCompletion.toContinuousLinearMap
    kernelSchattenFourCoreToCompletion_dense kernelSchattenFourCoreToCompletion.isometry.isUniformInducing
    (finiteKernelSchattenFourLinearEquiv.symm X)

theorem kernelSchattenFourOperator_norm_le (Z : KernelSchattenFourCompletion I) :
    ‖kernelSchattenFourOperator Z‖ ≤ ‖Z‖ := by
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_le kernelSchattenFourOperator.continuous.norm continuous_norm) _ Z
  intro X
  change ‖kernelSchattenFourOperator
    (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))‖ ≤ _
  rw [kernelSchattenFourOperator_inclusion, kernelSchattenFourCoreToCompletion.norm_map]
  exact finiteKernelOperator_norm_le (finiteKernelSchattenFourLinearEquiv X)

theorem kernelSchattenFourOperator_opNorm_le :
    ‖kernelSchattenFourOperator (I := I)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  simpa only [one_mul] using kernelSchattenFourOperator_norm_le Z

theorem kernelSchattenFourOperator_isCompact (Z : KernelSchattenFourCompletion I) :
    IsCompactOperator (kernelSchattenFourOperator Z) := by
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_setOf_isCompactOperator.preimage kernelSchattenFourOperator.continuous) _ Z
  intro X
  change IsCompactOperator (kernelSchattenFourOperator
    (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X)))
  rw [kernelSchattenFourOperator_inclusion]
  exact finiteKernelOperator_isCompact _

/-- Coordinate evaluation on the completed kernel space. -/
def kernelSchattenFourCoefficient (i j : I) : KernelSchattenFourCompletion I →L[ℂ] ℂ :=
  (kernelOperatorCoefficient i j).comp kernelSchattenFourOperator

@[simp] theorem kernelSchattenFourCoefficient_inclusion (i j : I) (X : FiniteKernel I) :
    kernelSchattenFourCoefficient i j (kernelSchattenFourInclusion X) = X (i, j) := by
  change kernelOperatorCoefficient i j
    (kernelSchattenFourOperator (kernelSchattenFourInclusion X)) = _
  rw [kernelSchattenFourOperator_inclusion, finiteKernelOperator_coefficient]

theorem kernelSchattenFourCoefficient_norm_le (i j : I) (Z : KernelSchattenFourCompletion I) :
    ‖kernelSchattenFourCoefficient i j Z‖ ≤ ‖Z‖ :=
  (kernelOperatorCoefficient_norm_bound i j _).trans (kernelSchattenFourOperator_norm_le Z)

def schattenFourEntry {A : Type*} [Fintype A] (i j : A) : SchattenFourSpace A A →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => schattenFourSpaceLinearEquiv X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Finite matrix restriction and ambient operator coefficients agree after completion. -/
theorem kernelSchattenFourOperator_compression_entry (s : Finset I)
    (Z : KernelSchattenFourCompletion I) (i j : s) :
    kernelOperatorCoefficient (i : I) (j : I) (kernelSchattenFourOperator Z) =
      schattenFourSpaceLinearEquiv (kernelSchattenFourCompression s Z) i j := by
  change ((kernelOperatorCoefficient (i : I) (j : I)).comp kernelSchattenFourOperator) Z =
    ((schattenFourEntry i j).comp (kernelSchattenFourCompression s)) Z
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_eq ((kernelOperatorCoefficient (i : I) (j : I)).comp
      kernelSchattenFourOperator).continuous
      ((schattenFourEntry i j).comp (kernelSchattenFourCompression s)).continuous) _ Z
  intro X
  change kernelOperatorCoefficient (i : I) (j : I)
      (kernelSchattenFourOperator (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))) =
    schattenFourSpaceLinearEquiv
      (kernelSchattenFourCompression s
        (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))) i j
  rw [kernelSchattenFourOperator_inclusion, kernelSchattenFourCompression_inclusion,
    finiteKernelOperator_coefficient]
  rfl

theorem kernelSchattenFourOperator_compression (s : Finset I) (Z : KernelSchattenFourCompletion I) :
    finiteCompressionMatrix (Subtype.val : s → I) Subtype.val_injective
      (kernelSchattenFourOperator Z) =
        schattenFourSpaceLinearEquiv (kernelSchattenFourCompression s Z) := by
  ext i j
  rw [finiteCompressionMatrix_apply, ← kernelOperatorCoefficient_apply]
  exact kernelSchattenFourOperator_compression_entry s Z i j

theorem kernelSchattenFourOperator_eq_zero_iff (Z : KernelSchattenFourCompletion I) :
    kernelSchattenFourOperator Z = 0 ↔ Z = 0 := by
  constructor
  · intro hZ
    apply kernelSchattenFour_eq_zero_of_compressions Z
    intro s
    apply schattenFourSpaceLinearEquiv.injective
    ext i j
    change schattenFourSpaceLinearEquiv (kernelSchattenFourCompression s Z) i j = 0
    rw [← kernelSchattenFourOperator_compression_entry, hZ, map_zero]
  · rintro rfl
    exact map_zero _

theorem kernelSchattenFourOperator_injective :
    Function.Injective (kernelSchattenFourOperator (I := I)) := by
  intro Z W h
  apply sub_eq_zero.mp
  apply (kernelSchattenFourOperator_eq_zero_iff (Z - W)).mp
  rw [map_sub, h, sub_self]

/-- The completed norm is the least uniform S4 bound on its actual finite compressions. -/
theorem kernelSchattenFour_norm_le_of_operator_compressions (Z : KernelSchattenFourCompletion I)
    (D : ℝ) (hD : ∀ s : Finset I,
      schattenFour (finiteCompressionMatrix (Subtype.val : s → I) Subtype.val_injective
        (kernelSchattenFourOperator Z)) ≤ D) : ‖Z‖ ≤ D := by
  apply kernelSchattenFour_norm_le_of_compressions Z D
  intro s
  simpa only [kernelSchattenFourOperator_compression] using hD s

end Parcet.Recovery
