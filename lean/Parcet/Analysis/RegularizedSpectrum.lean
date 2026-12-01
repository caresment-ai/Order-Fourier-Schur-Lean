import Parcet.Analysis.HolomorphicSource
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Spectrum of the regularized Gram in D025

The real spectrum of a positive Gram translated by a positive scalar
lies in the interval needed to apply the already certified CFC logarithm
lemma. No assumptions on invertibility of the original element are made.
The nontriviality assumption is used for the norm-one spectral bound.
-/

noncomputable section

namespace Parcet.Analysis

open Set

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Regularization by a scalar multiple of the algebra unit. -/
def regularizedGram (F : A) (ε : ℝ) : A :=
  algebraMap ℝ A ε + star F * F

/-- Every real spectral value of the regularized Gram belongs to the
closed positive interval with the exact C-star norm bound. -/
theorem regularizedGram_spectrum_subset (F : A) (ε : ℝ) :
    spectrum ℝ (regularizedGram F ε) ⊆ Set.Icc ε (‖F‖ ^ 2 + ε) := by
  intro x hx
  have hx' : (x - ε) + ε ∈ spectrum ℝ (algebraMap ℝ A ε + star F * F) := by
    simpa only [sub_add_cancel] using hx
  have hy : x - ε ∈ spectrum ℝ (star F * F) :=
    spectrum.add_mem_add_iff.mp hx'
  have hnonneg : 0 ≤ x - ε :=
    spectrum_nonneg_of_nonneg (star_mul_self_nonneg F) hy
  have hnorm : ‖x - ε‖ ≤ ‖star F * F‖ :=
    spectrum.norm_le_norm_of_mem hy
  rw [Real.norm_of_nonneg hnonneg, CStarRing.norm_star_mul_self, ← pow_two] at hnorm
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the spectrum for every positive regularization. -/
theorem regularizedGram_spectrum_pos (F : A) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) (hx : x ∈ spectrum ℝ (regularizedGram F ε)) : 0 < x :=
  hε.trans_le (regularizedGram_spectrum_subset F ε hx).1

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
/-- The regularized Gram is self-adjoint. -/
theorem regularizedGram_selfAdjoint (F : A) (ε : ℝ) :
    IsSelfAdjoint (regularizedGram F ε) := by
  change star (algebraMap ℝ A ε + star F * F) =
    algebraMap ℝ A ε + star F * F
  simp [star_add, star_mul, Algebra.algebraMap_eq_smul_one]

/-- The actual CFC logarithm of the regularized Gram exponentiates
back to that Gram, with no spectral hypothesis left to supply. -/
theorem regularizedGram_exp_log (F : A) {ε : ℝ} (hε : 0 < ε) :
    NormedSpace.exp ℂ (CFC.log (regularizedGram F ε)) =
      regularizedGram F ε :=
  complex_exp_cfc_log _ (regularizedGram_selfAdjoint F ε)
    (regularizedGram_spectrum_pos F hε)

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
/-- The actual logarithm is self-adjoint. -/
theorem regularizedGram_log_selfAdjoint (F : A) (ε : ℝ) :
    IsSelfAdjoint (CFC.log (regularizedGram F ε)) :=
  IsSelfAdjoint.log (a := regularizedGram F ε)

end Parcet.Analysis
