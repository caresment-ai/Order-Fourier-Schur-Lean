import Parcet.GroupTrace.TracialFourthTriangle

/-!
# Continuity of the tracial L2 norm and trace pairings in the fourth norm

A fixed finite matrix level admits an L4-to-L2 bound from the already
audited tracial Holder inequality, by using the unit as its second factor.
No completed L4 space, canonical operator space structure, or interpolation
theorem is assumed. The constant is expressed as the square root of the
L2 coefficient norm of the unit; its fourth power is the trace mass.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance fourthL2SpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance fourthL2StarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

/-- Holder with the unit, in squared form. -/
theorem representedL2_sq_le_fourthRoot_sq_mul_unit
    (T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert T‖ ^ 2 ≤
      representedTracialFourthRoot T ^ 2 *
        ‖representedCoefficientHilbert
          (1 : matrixActionRange (G := G) (ι := ι))‖ := by
  have h := representedHolder_product_symmetric_sq T
    (1 : matrixActionRange (G := G) (ι := ι))
  simp only [star_one, mul_one] at h
  rw [← representedFourthRoot_sq_eq_gram T] at h
  exact h

/-- The actual L2 coefficient norm is bounded in the tracial fourth norm. -/
theorem representedL2_le_fourthRoot_mul_unit
    (T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert T‖ ≤
      representedTracialFourthRoot T *
        Real.sqrt ‖representedCoefficientHilbert
          (1 : matrixActionRange (G := G) (ι := ι))‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (representedTracialFourthRoot_nonneg T)
      (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact representedL2_sq_le_fourthRoot_sq_mul_unit T

/-- The fourth power of the continuity constant is the actual trace mass. -/
theorem representedL2_unit_constant_fourth :
    (Real.sqrt ‖representedCoefficientHilbert
      (1 : matrixActionRange (G := G) (ι := ι))‖) ^ 4 =
      (representedTrace (1 : matrixActionRange (G := G) (ι := ι))).re := by
  calc
    _ = ‖representedCoefficientHilbert
          (1 : matrixActionRange (G := G) (ι := ι))‖ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        Real.sq_sqrt (norm_nonneg _)]
    _ = _ := by
      simpa only [star_one, mul_one] using
        (representedCoefficientHilbert_norm_sq
          (1 : matrixActionRange (G := G) (ι := ι)))

/-- Every fixed bounded trace pairing satisfies a fourth-norm estimate.
This is a precursor to extending Fourier coefficients by continuity. -/
theorem representedTrace_pair_le_fourthRoot
    (V T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (star V * T)‖ ≤
      ‖representedCoefficientHilbert V‖ *
        (representedTracialFourthRoot T *
          Real.sqrt ‖representedCoefficientHilbert
            (1 : matrixActionRange (G := G) (ι := ι))‖) := by
  rw [← representedCoefficientHilbert_inner V T]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (representedL2_le_fourthRoot_mul_unit T)
      (norm_nonneg _))

end Parcet.GroupTrace
