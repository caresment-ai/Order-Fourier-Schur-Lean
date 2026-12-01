import Parcet.Analysis.ScaledLogExponential

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

omit [Nontrivial A] in
/-- Translate the spectral function from the regularized Gram to the
original Gram, for every real exponent. -/
theorem regularizedGram_cfc_translate (G : A) (ε t : ℝ) (hε : 0 < ε) :
    cfc (fun x : ℝ => x ^ t) (regularizedGram G ε) =
      cfc (fun x : ℝ => (ε + x) ^ t) (star G * G) := by
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg hG
  have hs : ContinuousOn (fun x : ℝ => ε + x) (spectrum ℝ (star G * G)) :=
    (continuous_const.add continuous_id).continuousOn
  have hp : ContinuousOn (fun x : ℝ => x ^ t)
      ((fun x : ℝ => ε + x) '' spectrum ℝ (star G * G)) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hG hx
    change ε + x = y at hxy
    have hy0 : 0 < y := by linarith
    exact (Real.continuousAt_rpow_const y t (Or.inl (ne_of_gt hy0))).continuousWithinAt
  have hshift : cfc (fun x : ℝ => ε + x) (star G * G) =
      regularizedGram G ε := by
    calc
      _ = algebraMap ℝ A ε + cfc (id : ℝ → ℝ) (star G * G) :=
        cfc_const_add ε id (star G * G) continuous_id.continuousOn hsa
      _ = regularizedGram G ε := by
        rw [cfc_id ℝ (star G * G) hsa]
        rfl
  calc
    _ = cfc (fun x : ℝ => x ^ t)
        (cfc (fun x : ℝ => ε + x) (star G * G)) := by rw [hshift]
    _ = _ := (cfc_comp' (fun x : ℝ => x ^ t) (fun x : ℝ => ε + x)
      (star G * G) hp hs hsa).symm

/-- The actual scaled logarithm exponential on the original Gram spectrum. -/
theorem regularizedGram_scaled_exp_original (G : A) (ε t : ℝ) (hε : 0 < ε) :
    NormedSpace.exp ℂ ((t : ℂ) • CFC.log (regularizedGram G ε)) =
      cfc (fun x : ℝ => (ε + x) ^ t) (star G * G) := by
  rw [regularizedGram_scaled_exp_cfc G ε t hε,
    regularizedGram_cfc_translate G ε t hε]

end Parcet.Analysis
