import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.Equiv

/-! # A norm given by an explicit function and two proved comparison bounds -/

noncomputable section
namespace Parcet.Analysis

universe u
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Mathematical data for an equivalent norm; no inequality is built into the carrier by fiat. -/
structure EquivalentFunctionNorm where
  value : E → ℝ
  nonneg : ∀ x, 0 ≤ value x
  add_le : ∀ x y, value (x + y) ≤ value x + value y
  smul_eq : ∀ (c : ℂ) x, value (c • x) = ‖c‖ * value x
  eq_zero_iff : ∀ x, value x = 0 ↔ x = 0
  bound_to : ℝ
  bound_from : ℝ
  norm_le : ∀ x, ‖x‖ ≤ bound_to * value x
  le_norm : ∀ x, value x ≤ bound_from * ‖x‖

variable {E}

/-- A type copy carrying the specified, proved norm. -/
def FunctionNormSpace (_d : EquivalentFunctionNorm E) := WithLp 0 E

instance functionNormSpaceAddCommGroup (d : EquivalentFunctionNorm E) :
    AddCommGroup (FunctionNormSpace d) := inferInstanceAs (AddCommGroup (WithLp 0 E))

instance functionNormSpaceModule (d : EquivalentFunctionNorm E) :
    Module ℂ (FunctionNormSpace d) := inferInstanceAs (Module ℂ (WithLp 0 E))

instance functionNormSpaceNorm (d : EquivalentFunctionNorm E) : Norm (FunctionNormSpace d) where
  norm x := d.value ((WithLp.equiv 0 E) x)

private def functionNormSpaceCore (d : EquivalentFunctionNorm E) :
    NormedSpace.Core ℂ (FunctionNormSpace d) where
  norm_nonneg x := d.nonneg ((WithLp.equiv 0 E) x)
  norm_triangle x y := d.add_le ((WithLp.equiv 0 E) x) ((WithLp.equiv 0 E) y)
  norm_smul c x := d.smul_eq c ((WithLp.equiv 0 E) x)
  norm_eq_zero_iff x := d.eq_zero_iff ((WithLp.equiv 0 E) x)

instance functionNormSpaceNormedAddCommGroup (d : EquivalentFunctionNorm E) :
    NormedAddCommGroup (FunctionNormSpace d) := NormedAddCommGroup.ofCore (functionNormSpaceCore d)

instance functionNormSpaceNormedSpace (d : EquivalentFunctionNorm E) :
    NormedSpace ℂ (FunctionNormSpace d) := NormedSpace.ofCore (functionNormSpaceCore d)

def functionNormSpaceLinearEquiv (d : EquivalentFunctionNorm E) :
    FunctionNormSpace d ≃ₗ[ℂ] E := WithLp.linearEquiv 0 ℂ E

theorem functionNormSpace_norm (d : EquivalentFunctionNorm E) (x : FunctionNormSpace d) :
    ‖x‖ = d.value (functionNormSpaceLinearEquiv d x) := rfl

def functionNormSpaceEquiv (d : EquivalentFunctionNorm E) :
    FunctionNormSpace d ≃L[ℂ] E :=
  (functionNormSpaceLinearEquiv d).toContinuousLinearEquivOfBounds d.bound_to d.bound_from
    (fun x => d.norm_le (functionNormSpaceLinearEquiv d x)) (fun x => d.le_norm x)

theorem functionNormSpaceEquiv_norm (d : EquivalentFunctionNorm E) (x : FunctionNormSpace d) :
    ‖x‖ = d.value (functionNormSpaceEquiv d x) := rfl

instance functionNormSpaceCompleteSpace (d : EquivalentFunctionNorm E) [CompleteSpace E] :
    CompleteSpace (FunctionNormSpace d) := by
  let e := functionNormSpaceEquiv d
  let u : FunctionNormSpace d ≃ᵤ E :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

theorem equivalentFunctionNorm_continuous (d : EquivalentFunctionNorm E) : Continuous d.value := by
  change Continuous (fun x : E => ‖(functionNormSpaceEquiv d).symm x‖)
  exact (functionNormSpaceEquiv d).symm.continuous.norm

end Parcet.Analysis
