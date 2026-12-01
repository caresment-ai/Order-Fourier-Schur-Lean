import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The regularized right-boundary Gram has an exact algebraic expansion. -/
theorem rightGram_expand (F : A) (ε : ℝ) :
    (star F * F) * regularizedGram F ε =
      (star F * F) * (star F * F) + (ε : ℂ) • (star F * F) := by
  have hs : algebraMap ℝ A ε = (ε : ℂ) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (IsScalarTower.algebraMap_smul ℂ ε (1 : A)).symm
  rw [regularizedGram, hs, mul_add, mul_smul_comm, mul_one, add_comm]

/-- The real part of any complex linear trace on the regularized Gram
is the original fourth moment plus epsilon times the second moment.
No positivity, cyclicity or continuity of the trace is needed here. -/
theorem rightGram_trace_re (τ : A →ₗ[ℂ] ℂ) (F : A) (ε : ℝ) :
    (τ ((star F * F) * regularizedGram F ε)).re =
      (τ ((star F * F) * (star F * F))).re +
        ε * (τ (star F * F)).re := by
  rw [rightGram_expand, map_add, map_smul]
  simp [Complex.mul_re]

/-- Bridge from any verified right-boundary Gram identity to the
actual trace moment calculation. -/
theorem rightBoundary_trace_re (τ : A →ₗ[ℂ] ℂ) (F B : A) (ε : ℝ)
    (hB : star B * B = (star F * F) * regularizedGram F ε) :
    (τ (star B * B)).re =
      (τ ((star F * F) * (star F * F))).re +
        ε * (τ (star F * F)).re := by
  rw [hB, rightGram_trace_re]

end Parcet.Analysis
