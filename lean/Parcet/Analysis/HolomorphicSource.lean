import Parcet.Analysis.HadamardMidpoint
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Entire source family and scalar regularization limit for D025

The source family is defined in the original bounded Banach algebra,
not in its tracial completion. The CFC logarithm agrees with the
exponential inverse under the explicitly stated positive-spectrum
condition. This file does not yet prove that the actual regularized
Gram has that spectrum, the two source boundary bounds, or the matrix
test-family estimates.
-/

noncomputable section

namespace Parcet.Analysis

open Filter Set
open scoped Topology

section Source

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The source family, parameterized by its logarithm. -/
def sourceFamily (F L : A) (z : ℂ) : A :=
  F * NormedSpace.exp ℂ ((z - (1 / 2 : ℂ)) • L)

/-- The family is entire, even when the algebra is noncommutative. -/
theorem sourceFamily_differentiable (F L : A) :
    Differentiable ℂ (sourceFamily F L) := by
  have he : Differentiable ℂ (NormedSpace.exp ℂ : A → A) :=
    fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  have harg : Differentiable ℂ (fun z : ℂ => (z - (1 / 2 : ℂ)) • L) :=
    (differentiable_id.sub_const (1 / 2 : ℂ)).smul_const L
  have hf : Differentiable ℂ (fun _ : ℂ => F) := differentiable_const F
  exact hf.mul (he.comp harg)

omit [CompleteSpace A] in
/-- The value at the center is exactly the original bounded element. -/
@[simp] theorem sourceFamily_midpoint (F L : A) :
    sourceFamily F L (1 / 2 : ℂ) = F := by
  simp [sourceFamily, NormedSpace.exp_zero]

/-- Continuous linear maps preserve holomorphy of the family. -/
theorem sourceFamily_map_differentiable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : A →L[ℂ] E) (F L : A) :
    Differentiable ℂ (fun z : ℂ => e (sourceFamily F L z)) :=
  e.differentiable.comp (sourceFamily_differentiable F L)

end Source

section Logarithm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable [StarRing A] [NormedAlgebra ℝ A]
variable [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Use the actual CFC logarithm on a self-adjoint element of positive spectrum. -/
theorem complex_exp_cfc_log (R : A) (hR : IsSelfAdjoint R)
    (hpos : ∀ x ∈ spectrum ℝ R, 0 < x) :
    NormedSpace.exp ℂ (CFC.log R) = R := by
  rw [NormedSpace.exp_eq_exp ℂ ℝ A]
  exact CFC.exp_log R hpos hR

end Logarithm

/-- Remove the positive regularization in the scalar fourth-root estimate.
No assumption about the existence of the operator families is made. -/
theorem fourth_moment_remove_regularization (a b m n c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      c ≤ Real.sqrt (a * b) * Real.sqrt (Real.sqrt (m + ε * n))) :
    c ≤ Real.sqrt (a * b) * Real.sqrt (Real.sqrt m) := by
  have hc : Continuous (fun ε : ℝ =>
      Real.sqrt (a * b) * Real.sqrt (Real.sqrt (m + ε * n))) := by
    fun_prop
  have ht : Tendsto (fun ε : ℝ =>
      Real.sqrt (a * b) * Real.sqrt (Real.sqrt (m + ε * n)))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (Real.sqrt (a * b) * Real.sqrt (Real.sqrt m))) := by
    simpa only [ContinuousWithinAt, zero_mul, add_zero] using
      (hc.continuousAt.continuousWithinAt :
        ContinuousWithinAt (fun ε : ℝ =>
          Real.sqrt (a * b) * Real.sqrt (Real.sqrt (m + ε * n)))
          (Set.Ioi (0 : ℝ)) 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

end Parcet.Analysis
