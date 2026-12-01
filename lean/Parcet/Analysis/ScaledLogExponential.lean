import Parcet.Analysis.DualSpectralOrder
import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Scaled exponential of the actual regularized logarithm, expressed
as a real continuous spectral function. -/
theorem regularizedGram_scaled_exp_cfc (G : A) (ε t : ℝ) (hε : 0 < ε) :
    NormedSpace.exp ℂ ((t : ℂ) • CFC.log (regularizedGram G ε)) =
      cfc (fun x : ℝ => x ^ t) (regularizedGram G ε) := by
  let R := regularizedGram G ε
  have hR : IsSelfAdjoint R := regularizedGram_selfAdjoint G ε
  have hpos : ∀ x ∈ spectrum ℝ R, 0 < x := regularizedGram_spectrum_pos G hε
  have hlog : ContinuousOn Real.log (spectrum ℝ R) := by
    have : ∀ x ∈ spectrum ℝ R, x ≠ 0 := fun x hx => ne_of_gt (hpos x hx)
    fun_prop (disch := assumption)
  change NormedSpace.exp ℂ ((t : ℂ) • CFC.log R) = _
  have hsmul : (t : ℂ) • CFC.log R = t • CFC.log R :=
    IsScalarTower.algebraMap_smul ℂ t _
  rw [hsmul, NormedSpace.exp_eq_exp ℂ ℝ A]
  rw [← CFC.real_exp_eq_normedSpace_exp]
  rw [CFC.log, ← cfc_smul _ _ _ hlog]
  rw [← cfc_comp' Real.exp (fun x : ℝ => t • Real.log x) R
    Real.continuous_exp.continuousOn (continuousOn_const.smul hlog)]
  apply cfc_congr
  intro x hx
  change Real.exp (t * Real.log x) = x ^ t
  rw [Real.rpow_def_of_pos (hpos x hx), mul_comm]

end Parcet.Analysis
