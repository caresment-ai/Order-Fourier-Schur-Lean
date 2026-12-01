import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- Dual test family for the S^(4/3) midpoint, with regularized logarithm.
The affine parameter gives powers 4/3 and 2/3 of the unregularized
absolute value at the left and right endpoints, respectively. -/
def dualTestFamily (G L : A) (z : ℂ) : A :=
  sourceFamily G L ((2 - z) / 3)

/-- Entire dependence on the interpolation parameter. -/
theorem dualTestFamily_differentiable (G L : A) :
    Differentiable ℂ (dualTestFamily G L) := by
  have h : Differentiable ℂ (fun z : ℂ => (2 - z) / 3) :=
    ((differentiable_const (2 : ℂ)).sub differentiable_id).div_const 3
  exact (sourceFamily_differentiable G L).comp h

/-- Exact midpoint, including for singular test matrices. -/
@[simp] theorem dualTestFamily_midpoint (G L : A) :
    dualTestFamily G L (1 / 2 : ℂ) = G := by
  unfold dualTestFamily
  rw [show (2 - (1 / 2 : ℂ)) / 3 = 1 / 2 by norm_num]
  exact sourceFamily_midpoint G L

/-- Real parts of the reparameterization at the two boundaries. -/
theorem dualTestFamily_parameter_re (z : ℂ) :
    (((2 - z) / 3 : ℂ)).re = (2 - z.re) / 3 := by
  norm_num [Complex.div_re, Complex.normSq]

end Parcet.Analysis
