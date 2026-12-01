import Parcet.Recovery.OperatorSchattenFourSpace
import Parcet.Recovery.KernelSchurOperatorRealization
import Parcet.Recovery.GlobalKernelSchurNorm

/-!
# Actual Schur multipliers on the independent global operator model

The proved surjective isometry transports the continuous multiplier to the
finite-compression operator class. Its action is literal on every Hilbert
matrix coefficient, and both the individual and amplified operator norms
are unchanged.
-/

noncomputable section

namespace Parcet.Recovery

variable {I G : Type*} [Group G]

def operatorSchattenFourSchur (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    OperatorSchattenFour I →L[ℂ] OperatorSchattenFour I :=
  (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kernelSchur w a hne).comp
      (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem operatorSchattenFourSchur_intertwining (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (Z : KernelSchattenFourCompletion I) :
    operatorSchattenFourSchur w a hne (kernelSchattenFourOperatorLinearIsometryEquiv Z) =
      kernelSchattenFourOperatorLinearIsometryEquiv (kernelSchur w a hne Z) := by
  simp only [operatorSchattenFourSchur, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply]

theorem operatorSchattenFourSchur_coefficient (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (T : OperatorSchattenFour I) (i j : I) :
    kernelOperatorCoefficient i j
        (operatorSchattenFourCarrierEquiv (operatorSchattenFourSchur w a hne T)).val =
      a (w i * (w j)⁻¹) * kernelOperatorCoefficient i j
        (operatorSchattenFourCarrierEquiv T).val := by
  obtain ⟨Z, rfl⟩ := (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).surjective T
  rw [operatorSchattenFourSchur_intertwining]
  exact kernelSchur_realized_coefficient w a hne Z i j

theorem operatorSchattenFourSchur_opNorm_eq (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    ‖operatorSchattenFourSchur w a hne‖ = ‖kernelSchur w a hne‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro T
    obtain ⟨Z, rfl⟩ := (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).surjective T
    rw [operatorSchattenFourSchur_intertwining,
      (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).norm_map,
      (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).norm_map]
    exact (kernelSchur w a hne).le_opNorm Z
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro Z
    have h := (operatorSchattenFourSchur w a hne).le_opNorm
      (kernelSchattenFourOperatorLinearIsometryEquiv Z)
    simpa only [operatorSchattenFourSchur_intertwining,
      (kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).norm_map] using h

def operatorSchattenFourSchurAmplification (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (k : ℕ) :
    OperatorSchattenFour (G × Fin k) →L[ℂ] OperatorSchattenFour (G × Fin k) :=
  operatorSchattenFourSchur Prod.fst a hne

def operatorSchattenFourSchurAmplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖operatorSchattenFourSchurAmplification a hne k‖))

theorem operatorSchattenFourSchurAmplifiedNorm_eq_kernel (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    operatorSchattenFourSchurAmplifiedNorm a hne = kernelSchurAmplifiedNorm a hne := by
  unfold operatorSchattenFourSchurAmplifiedNorm kernelSchurAmplifiedNorm
  simp only [operatorSchattenFourSchurAmplification, kernelSchurAmplification,
    operatorSchattenFourSchur_opNorm_eq]

/-- The global Schur norm on the independent actual operator model is exact. -/
theorem operatorSchattenFourSchurAmplifiedNorm_eq_finiteSchurTestNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    operatorSchattenFourSchurAmplifiedNorm a hne = finiteSchurTestNorm a := by
  rw [operatorSchattenFourSchurAmplifiedNorm_eq_kernel,
    kernelSchurAmplifiedNorm_eq_finiteSchurTestNorm]

end Parcet.Recovery
