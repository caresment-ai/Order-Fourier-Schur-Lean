import Parcet.Recovery.KernelSchattenFourOperator
import Parcet.Recovery.KernelSchattenFourThirdOperator

/-!
# Entrywise Schur action on the realized compact operators

The bounded multipliers on the two kernel completions act on every
actual Hilbert matrix coefficient by the prescribed Schur symbol.
This follows from the literal finite-kernel action and continuity.
-/

noncomputable section

namespace Parcet.Recovery

variable {I G : Type*} [Group G]

theorem kernelSchur_realized_coefficient (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (Z : KernelSchattenFourCompletion I) (i j : I) :
    kernelOperatorCoefficient i j (kernelSchattenFourOperator (kernelSchur w a hne Z)) =
      a (w i * (w j)⁻¹) * kernelOperatorCoefficient i j (kernelSchattenFourOperator Z) := by
  change kernelSchattenFourCoefficient i j (kernelSchur w a hne Z) =
    a (w i * (w j)⁻¹) * kernelSchattenFourCoefficient i j Z
  apply isClosed_property (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_eq ((kernelSchattenFourCoefficient i j).continuous.comp
      (kernelSchur w a hne).continuous)
      (continuous_const.mul (kernelSchattenFourCoefficient i j).continuous)) _ Z
  intro X
  change kernelSchattenFourCoefficient i j
      (kernelSchur w a hne (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))) =
    a (w i * (w j)⁻¹) *
      kernelSchattenFourCoefficient i j (kernelSchattenFourInclusion (finiteKernelSchattenFourLinearEquiv X))
  rw [kernelSchur_inclusion, kernelSchattenFourCoefficient_inclusion,
    kernelSchattenFourCoefficient_inclusion]
  rfl

theorem kernelFourThirdSchur_realized_coefficient (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (Z : KernelSchattenFourThirdCompletion I) (i j : I) :
    kernelOperatorCoefficient i j (kernelSchattenFourThirdOperator (kernelFourThirdSchur w a hne Z)) =
      a (w i * (w j)⁻¹) * kernelOperatorCoefficient i j (kernelSchattenFourThirdOperator Z) := by
  change kernelSchattenFourThirdCoefficient i j (kernelFourThirdSchur w a hne Z) =
    a (w i * (w j)⁻¹) * kernelSchattenFourThirdCoefficient i j Z
  apply isClosed_property (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_eq ((kernelSchattenFourThirdCoefficient i j).continuous.comp
      (kernelFourThirdSchur w a hne).continuous)
      (continuous_const.mul (kernelSchattenFourThirdCoefficient i j).continuous)) _ Z
  intro X
  change kernelSchattenFourThirdCoefficient i j
      (kernelFourThirdSchur w a hne
        (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))) =
    a (w i * (w j)⁻¹) * kernelSchattenFourThirdCoefficient i j
      (kernelSchattenFourThirdInclusion (finiteKernelSchattenFourThirdLinearEquiv X))
  rw [kernelFourThirdSchur_inclusion, kernelSchattenFourThirdCoefficient_inclusion,
    kernelSchattenFourThirdCoefficient_inclusion]
  rfl

end Parcet.Recovery
