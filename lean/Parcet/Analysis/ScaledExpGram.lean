import Parcet.Analysis.RelativeWeightFamily

/-!
# Exact Gram identities for the relative exponential weights

The identities depend only on powers of one self-adjoint logarithm.
They include the imaginary boundary phases, which cancel exactly in
the weighted Gram.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

theorem scaledExpFamily_star (L : A) (hL : IsSelfAdjoint L) (c : ℝ) (z : ℂ) :
    star (scaledExpFamily L c z) = scaledExpFamily L c (star z) := by
  simp only [scaledExpFamily, NormedSpace.star_exp, star_smul, hL.star_eq,
    star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem scaledExpFamily_weighted_rowGram
    (L : A) (hL : IsSelfAdjoint L) (c d : ℝ) (z : ℂ) :
    scaledExpFamily L c z * NormedSpace.exp ℂ ((d : ℂ) • L) *
        star (scaledExpFamily L c z) =
      NormedSpace.exp ℂ (((2 * c * z.re + d : ℝ) : ℂ) • L) := by
  rw [scaledExpFamily_star L hL]
  unfold scaledExpFamily
  rw [← NormedSpace.exp_add_of_commute (source_smul_commute L _ _), ← add_smul,
    ← NormedSpace.exp_add_of_commute (source_smul_commute L _ _), ← add_smul]
  congr 2
  apply Complex.ext <;> simp
  ring

theorem scaledExpFamily_weighted_colGram
    (L : A) (hL : IsSelfAdjoint L) (c d : ℝ) (z : ℂ) :
    star (scaledExpFamily L c z) * NormedSpace.exp ℂ ((d : ℂ) • L) *
        scaledExpFamily L c z =
      NormedSpace.exp ℂ (((2 * c * z.re + d : ℝ) : ℂ) • L) := by
  simpa only [scaledExpFamily_star L hL, star_star, Complex.star_def, Complex.conj_re,
    Complex.conj_conj] using
    scaledExpFamily_weighted_rowGram L hL c d (star z)

theorem scaledExpFamily_rowGram (L : A) (hL : IsSelfAdjoint L) (c : ℝ) (z : ℂ) :
    scaledExpFamily L c z * star (scaledExpFamily L c z) =
      NormedSpace.exp ℂ (((2 * c * z.re : ℝ) : ℂ) • L) := by
  simpa using scaledExpFamily_weighted_rowGram L hL c 0 z

theorem scaledExpFamily_colGram (L : A) (hL : IsSelfAdjoint L) (c : ℝ) (z : ℂ) :
    star (scaledExpFamily L c z) * scaledExpFamily L c z =
      NormedSpace.exp ℂ (((2 * c * z.re : ℝ) : ℂ) • L) := by
  simpa using scaledExpFamily_weighted_colGram L hL c 0 z

theorem scaledExpFamily_cancel_eighth_rowGram
    (L : A) (hL : IsSelfAdjoint L) (z : ℂ) (hz : z.re = 1) :
    scaledExpFamily L (-4) z * NormedSpace.exp ℂ ((8 : ℂ) • L) *
        star (scaledExpFamily L (-4) z) = 1 := by
  have h := scaledExpFamily_weighted_rowGram L hL (-4) 8 z
  norm_num [hz] at h
  exact h

theorem scaledExpFamily_cancel_eighth_colGram
    (L : A) (hL : IsSelfAdjoint L) (z : ℂ) (hz : z.re = 1) :
    star (scaledExpFamily L (-4) z) * NormedSpace.exp ℂ ((8 : ℂ) • L) *
        scaledExpFamily L (-4) z = 1 := by
  have h := scaledExpFamily_weighted_colGram L hL (-4) 8 z
  norm_num [hz] at h
  exact h

end Parcet.Analysis
