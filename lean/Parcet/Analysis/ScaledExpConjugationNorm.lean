import Parcet.Analysis.RelativeWeightFamily

/-!
# Imaginary phase invariance of scalar exponential congruences

Self-adjoint logarithms produce unitary imaginary factors. Left and
right quadratic congruences therefore have exactly their real-axis
operator norms, for arbitrary middle elements.
-/

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

theorem scaledExpFamily_rowCongruence_norm (L : A) (hL : IsSelfAdjoint L)
    (c : ℝ) (z : ℂ) (X : A) :
    ‖scaledExpFamily L c z * X * star (scaledExpFamily L c z)‖ =
      ‖scaledExpFamily L c (z.re : ℂ) * X * star (scaledExpFamily L c (z.re : ℂ))‖ := by
  let u := scaledExpFamily L c ((z.im : ℂ) * Complex.I)
  let v := scaledExpFamily L c (z.re : ℂ)
  have hu : u ∈ unitary A := scaledExpFamily_left_unitary L hL c _ (by simp)
  have he : scaledExpFamily L c z = u * v := by
    rw [← scaledExpFamily_add]
    congr 1
    apply Complex.ext <;> simp
  rw [he, star_mul]
  calc
    ‖u * v * X * (star v * star u)‖ = ‖u * (v * X * star v) * star u‖ := by
      congr 1
      simp only [mul_assoc]
    _ = ‖v * X * star v‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (unitary.star_mem hu),
        CStarRing.norm_mem_unitary_mul _ hu]

theorem scaledExpFamily_colCongruence_norm (L : A) (hL : IsSelfAdjoint L)
    (c : ℝ) (z : ℂ) (X : A) :
    ‖star (scaledExpFamily L c z) * X * scaledExpFamily L c z‖ =
      ‖star (scaledExpFamily L c (z.re : ℂ)) * X * scaledExpFamily L c (z.re : ℂ)‖ := by
  let u := scaledExpFamily L c ((z.im : ℂ) * Complex.I)
  let v := scaledExpFamily L c (z.re : ℂ)
  have hu : u ∈ unitary A := scaledExpFamily_left_unitary L hL c _ (by simp)
  have he : scaledExpFamily L c z = v * u := by
    rw [← scaledExpFamily_add]
    congr 1
    apply Complex.ext <;> simp
  rw [he, star_mul]
  calc
    ‖star u * star v * X * (v * u)‖ = ‖star u * (star v * X * v) * u‖ := by
      congr 1
      simp only [mul_assoc]
    _ = ‖star v * X * v‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ hu,
        CStarRing.norm_mem_unitary_mul _ (unitary.star_mem hu)]

end Parcet.Analysis
