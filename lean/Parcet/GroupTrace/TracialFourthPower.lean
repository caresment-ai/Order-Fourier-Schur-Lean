import Parcet.GroupTrace.TracialL2Core

/-!
# The fourth tracial moment on the concrete represented C-star algebra

This file defines the real fourth tracial power and its positive fourth root,
using only the faithful unnormalized trace and the verified tracial L2
coefficient realization. The fourth power is exactly the squared Hilbert norm
of the right Gram coefficient operator, and vanishes only at zero.

This file does NOT assert a triangle inequality for the fourth root and
therefore does NOT install a normed-space instance or construct a completed
noncommutative L4 space. Those are separate analytical obligations.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G] {ι : Type uι}
  [Fintype ι] [DecidableEq ι]

local instance fourthPowerSpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance fourthPowerStarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- The unnormalized fourth trace power on the actual represented algebra. -/
def representedTracialFourthPower
    (T : matrixActionRange (G := G) (ι := ι)) : ℝ :=
  (representedTrace ((T * star T) * (T * star T))).re

/-- The fourth trace power is exactly the Hilbert coefficient energy of
the noncommutative right Gram matrix; matrix order is not commuted. -/
theorem representedTracialFourthPower_eq_energy [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthPower T =
      matrixCoefficientEnergy
        (representedMatrix T * (representedMatrix T).conjTranspose) :=
  representedTrace_fourth_moment T

/-- It is the *squared* norm in the concrete tracial L2 Hilbert core. -/
theorem representedTracialFourthPower_eq_L2Gram_norm_sq [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthPower T =
      ‖matrixCoefficientHilbert
        (representedMatrix T * (representedMatrix T).conjTranspose)‖ ^ 2 := by
  calc
    representedTracialFourthPower T =
        matrixCoefficientEnergy
          (representedMatrix T * (representedMatrix T).conjTranspose) :=
      representedTracialFourthPower_eq_energy T
    _ = ‖matrixCoefficientHilbert
          (representedMatrix T * (representedMatrix T).conjTranspose)‖ ^ 2 :=
      (matrixCoefficientHilbert_norm_sq _).symm

/-- Unlike an arbitrary complex fourth moment, the unnormalized tracial
fourth moment is real. We prove the stronger complex-valued identity. -/
theorem representedTrace_fourth_eq_complex_energy [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTrace ((T * star T) * (T * star T)) =
      (matrixCoefficientEnergy
        (representedMatrix T * (representedMatrix T).conjTranspose) : ℂ) := by
  have h := representedTrace_star_mul_self (T * star T)
  have hself : star (T * star T) = T * star T := by
    simp only [star_mul, star_star]
  rw [hself] at h
  simpa only [representedMatrix_mul, representedMatrix_star,
    Matrix.star_eq_conjTranspose] using h

theorem representedTracialFourthPower_nonneg [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ representedTracialFourthPower T := by
  rw [representedTracialFourthPower_eq_energy]
  exact matrixCoefficientEnergy_nonneg _

/-- The full Fourier-coefficient Gram energy is the fourth moment, with
summability already justified by the existing Plancherel theorem. -/
theorem representedTracialFourthPower_eq_fourierGram [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthPower T =
      ∑' g : G, ∑ i : ι, ∑ j : ι,
        ‖matrixFourierCoefficient
          (representedMatrix T * (representedMatrix T).conjTranspose)
          g i j‖ ^ 2 := by
  rw [representedTracialFourthPower_eq_energy, matrixCoefficientEnergy_eq_tsum]

/-- Faithfulness: fourth trace power zero iff the represented operator is zero. -/
theorem representedTracialFourthPower_eq_zero_iff [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthPower T = 0 ↔ T = 0 := by
  rw [representedTracialFourthPower_eq_energy,
    matrixCoefficientEnergy_eq_zero_iff]
  have hmatrix :
      representedMatrix T * (representedMatrix T).conjTranspose =
        representedMatrix (T * star T) := by
    simp only [representedMatrix_mul, representedMatrix_star,
      Matrix.star_eq_conjTranspose]
  rw [hmatrix]
  constructor
  · intro h
    have hT : T * star T = 0 := by
      apply representedMatrix_injective
      simpa only [representedMatrix_zero] using h
    exact (CStarRing.mul_star_self_eq_zero_iff T).mp hT
  · rintro rfl
    simp

/-- The fourth tracial size is the positive fourth root of the fourth
moment. A triangle inequality has NOT been asserted or proved. -/
def representedTracialFourthRoot
    (T : matrixActionRange (G := G) (ι := ι)) : ℝ :=
  Real.sqrt (Real.sqrt (representedTracialFourthPower T))

theorem representedTracialFourthRoot_nonneg
    (T : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ representedTracialFourthRoot T :=
  Real.sqrt_nonneg _

/-- The chosen fourth root has the exact requested fourth power. -/
theorem representedTracialFourthRoot_pow_four [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot T ^ 4 = representedTracialFourthPower T := by
  unfold representedTracialFourthRoot
  calc
    (Real.sqrt (Real.sqrt (representedTracialFourthPower T))) ^ 4 =
        ((Real.sqrt (Real.sqrt (representedTracialFourthPower T))) ^ 2) ^ 2 := by
      ring
    _ = (Real.sqrt (representedTracialFourthPower T)) ^ 2 := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = representedTracialFourthPower T :=
      Real.sq_sqrt (representedTracialFourthPower_nonneg T)

/-- Square of the fourth root is precisely the L2 norm of the right Gram
coefficient vector, not a formal Schatten-class symbol. -/
theorem representedTracialFourthRoot_sq_eq_L2Gram_norm [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot T ^ 2 =
      ‖matrixCoefficientHilbert
        (representedMatrix T * (representedMatrix T).conjTranspose)‖ := by
  unfold representedTracialFourthRoot
  rw [Real.sq_sqrt (Real.sqrt_nonneg _),
    representedTracialFourthPower_eq_L2Gram_norm_sq]
  exact Real.sqrt_sq (norm_nonneg _)

/-- The fourth root is nondegenerate even before proving a triangle
inequality; this is NOT a declaration of a normed-space structure. -/
theorem representedTracialFourthRoot_eq_zero_iff [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot T = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply (representedTracialFourthPower_eq_zero_iff T).mp
    calc
      representedTracialFourthPower T =
          representedTracialFourthRoot T ^ 4 :=
        (representedTracialFourthRoot_pow_four T).symm
      _ = 0 := by rw [h]; norm_num
  · intro h
    unfold representedTracialFourthRoot
    rw [(representedTracialFourthPower_eq_zero_iff T).mpr h]
    simp

end Parcet.GroupTrace
