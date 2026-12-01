import Parcet.Analysis.HolomorphicSource
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Imaginary-direction invariance and strip boundedness

The following results concern the actual source family in a complex
C-star algebra. No commutativity of the algebra is assumed. The
logarithm is represented by a self-adjoint element L. The real-axis
family is continuous, so compactness on [0,1] provides a uniform
bound on the entire closed vertical strip.
-/

noncomputable section

namespace Parcet.Analysis

open Set

variable {A : Type*} [CStarAlgebra A]

/-- Exponentials of imaginary multiples of self-adjoint elements are unitary. -/
theorem imaginary_exp_mem_unitary (L : A) (hL : IsSelfAdjoint L) (t : ℝ) :
    NormedSpace.exp ℂ (((t : ℂ) * Complex.I) • L) ∈ unitary A := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, hL.star_eq, star_mul]
  simp [neg_smul, mul_comm Complex.I]

/-- Scalar multiples of the same element commute. -/
theorem source_smul_commute (L : A) (a b : ℂ) :
    Commute (a • L) (b • L) := by
  show (a • L) * (b • L) = (b • L) * (a • L)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm a b]

/-- Splitting the complex argument into its real and imaginary parts. -/
theorem sourceFamily_real_imag (F L : A) (z : ℂ) :
    sourceFamily F L z =
      sourceFamily F L (z.re : ℂ) *
        NormedSpace.exp ℂ (((z.im : ℂ) * Complex.I) • L) := by
  have hz : z - (1 / 2 : ℂ) =
      ((z.re : ℂ) - (1 / 2 : ℂ)) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  unfold sourceFamily
  rw [hz, add_smul, NormedSpace.exp_add_of_commute (source_smul_commute L _ _),
    mul_assoc]

/-- The norm is independent of the imaginary coordinate. -/
theorem sourceFamily_norm_real (F L : A) (hL : IsSelfAdjoint L) (z : ℂ) :
    ‖sourceFamily F L z‖ = ‖sourceFamily F L (z.re : ℂ)‖ := by
  rw [sourceFamily_real_imag]
  exact CStarRing.norm_mul_mem_unitary _ (imaginary_exp_mem_unitary L hL z.im)

/-- A uniform bound on the whole closed vertical strip follows from
compactness of the real interval; no bound on the imaginary coordinate
is required. -/
theorem sourceFamily_uniform_bound (F L : A) (hL : IsSelfAdjoint L) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖sourceFamily F L z‖ ≤ M := by
  have hc : Continuous (fun x : ℝ => ‖sourceFamily F L (x : ℂ)‖) :=
    ((sourceFamily_differentiable F L).continuous.comp Complex.continuous_ofReal).norm
  have hk : IsCompact ((fun x : ℝ => ‖sourceFamily F L (x : ℂ)‖) ''
      Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hc
  obtain ⟨M, hM⟩ := hk.bddAbove
  refine ⟨M, fun z hz0 hz1 => ?_⟩
  rw [sourceFamily_norm_real F L hL]
  exact hM ⟨z.re, ⟨hz0, hz1⟩, rfl⟩

end Parcet.Analysis
