import Parcet.Recovery.OperatorSchattenFourThirdSpace
import Parcet.Recovery.KernelSchurOperatorRealization
import Parcet.Recovery.GlobalKernelFourThirdSchurNorm

/-!
# Actual Schur multipliers on the independent global four-thirds operator model

The proved surjective isometry transports the continuous multiplier to the
finite-compression operator class. Its action is literal on every Hilbert
matrix coefficient, and both the individual and amplified operator norms
are unchanged.
-/

noncomputable section

namespace Parcet.Recovery

variable {I G : Type*} [Group G]

def operatorSchattenFourThirdSchur (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    OperatorSchattenFourThird I →L[ℂ] OperatorSchattenFourThird I :=
  (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kernelFourThirdSchur w a hne).comp
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem operatorSchattenFourThirdSchur_intertwining (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (Z : KernelSchattenFourThirdCompletion I) :
    operatorSchattenFourThirdSchur w a hne (kernelSchattenFourThirdOperatorLinearIsometryEquiv Z) =
      kernelSchattenFourThirdOperatorLinearIsometryEquiv (kernelFourThirdSchur w a hne Z) := by
  simp only [operatorSchattenFourThirdSchur, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply]

theorem operatorSchattenFourThirdSchur_coefficient (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (T : OperatorSchattenFourThird I) (i j : I) :
    kernelOperatorCoefficient i j
        (operatorSchattenFourThirdCarrierEquiv (operatorSchattenFourThirdSchur w a hne T)).val =
      a (w i * (w j)⁻¹) * kernelOperatorCoefficient i j
        (operatorSchattenFourThirdCarrierEquiv T).val := by
  obtain ⟨Z, rfl⟩ := (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).surjective T
  rw [operatorSchattenFourThirdSchur_intertwining]
  exact kernelFourThirdSchur_realized_coefficient w a hne Z i j

theorem operatorSchattenFourThirdSchur_opNorm_eq (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    ‖operatorSchattenFourThirdSchur w a hne‖ = ‖kernelFourThirdSchur w a hne‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro T
    obtain ⟨Z, rfl⟩ := (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).surjective T
    rw [operatorSchattenFourThirdSchur_intertwining,
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).norm_map,
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).norm_map]
    exact (kernelFourThirdSchur w a hne).le_opNorm Z
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro Z
    have h := (operatorSchattenFourThirdSchur w a hne).le_opNorm
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv Z)
    simpa only [operatorSchattenFourThirdSchur_intertwining,
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).norm_map] using h

def operatorSchattenFourThirdSchurAmplification (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (k : ℕ) :
    OperatorSchattenFourThird (G × Fin k) →L[ℂ] OperatorSchattenFourThird (G × Fin k) :=
  operatorSchattenFourThirdSchur Prod.fst a hne

def operatorSchattenFourThirdSchurAmplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖operatorSchattenFourThirdSchurAmplification a hne k‖))

theorem operatorSchattenFourThirdSchurAmplifiedNorm_eq_kernel (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    operatorSchattenFourThirdSchurAmplifiedNorm a hne = kernelFourThirdSchurAmplifiedNorm a hne := by
  unfold operatorSchattenFourThirdSchurAmplifiedNorm kernelFourThirdSchurAmplifiedNorm
  simp only [operatorSchattenFourThirdSchurAmplification, kernelFourThirdSchurAmplification,
    operatorSchattenFourThirdSchur_opNorm_eq]

/-- The global Schur norm on the independent actual operator model is exact. -/
theorem operatorSchattenFourThirdSchurAmplifiedNorm_eq_finiteSchurFourThirdTestNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    operatorSchattenFourThirdSchurAmplifiedNorm a hne = finiteSchurFourThirdTestNorm a := by
  rw [operatorSchattenFourThirdSchurAmplifiedNorm_eq_kernel,
    kernelFourThirdSchurAmplifiedNorm_eq_finiteSchurFourThirdTestNorm]

end Parcet.Recovery
