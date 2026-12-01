import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.StrongTopology
import Mathlib.Analysis.Complex.Basic

/-!
# Transport of duals and closed core ranges through a genuine isometry

Precomposition by the inverse of a surjective linear isometry gives a
linear isometry of the full Banach duals. This elementary transport
preserves the closure of every specified linear core; it does not assert
that any particular trace core is dense in the full dual.
-/

noncomputable section
namespace Parcet.Analysis

variable {E F X A Z : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [AddCommGroup A] [Module ℂ A]
variable [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem operatorTransport_norm (e : E ≃ₗᵢ[ℂ] F) (f : E →L[ℂ] Z) :
    ‖f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro y
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
      e.symm.norm_map] using f.le_opNorm (e.symm y)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e x)
    change ‖f (e.symm (e x))‖ ≤
      ‖f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖e x‖ at h
    rw [e.symm_apply_apply, e.norm_map] at h
    exact h

/-- Literal precomposition with the inverse isometry, for arbitrary normed targets. -/
def isometricOperatorTransport (e : E ≃ₗᵢ[ℂ] F) :
    (E →L[ℂ] Z) ≃ₗᵢ[ℂ] (F →L[ℂ] Z) where
  toLinearEquiv :=
    (e.toContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℂ Z)).toLinearEquiv
  norm_map' f := operatorTransport_norm e f

@[simp] theorem isometricOperatorTransport_apply (e : E ≃ₗᵢ[ℂ] F)
    (f : E →L[ℂ] Z) (y : F) :
    isometricOperatorTransport e f y = f (e.symm y) := rfl

/-- The dual transport is defined by literal precomposition with the inverse isometry. -/
def isometricDualTransport (e : E ≃ₗᵢ[ℂ] F) :
    (E →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (F →L[ℂ] ℂ) := isometricOperatorTransport e

@[simp] theorem isometricDualTransport_apply (e : E ≃ₗᵢ[ℂ] F)
    (f : E →L[ℂ] ℂ) (y : F) :
    isometricDualTransport e f y = f (e.symm y) := rfl

/-- A genuine isometric equivalence transports the precise closed range of a core. -/
theorem isometricTransport_core_range (e : E ≃ₗᵢ[ℂ] F)
    (L : A →ₗ[ℂ] E) (u : X →ₗᵢ[ℂ] E)
    (hu : Set.range u = closure (Set.range L)) :
    Set.range (e.toLinearIsometry.comp u) =
      closure (Set.range (e.toLinearEquiv.toLinearMap.comp L)) := by
  change Set.range ((e : E → F) ∘ (u : X → E)) =
    closure (Set.range ((e : E → F) ∘ (L : A → E)))
  rw [Set.range_comp, hu, Set.range_comp]
  exact e.toHomeomorph.image_closure _

end Parcet.Analysis
