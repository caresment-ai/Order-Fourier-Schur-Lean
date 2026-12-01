import Parcet.Recovery.SchattenFourThirdFormula

/-!
# Comparison of the concrete four and four-thirds Schatten norms

The trace functional evaluated at its own matrix gives the comparison.
The fractional norm on the right is the proved CFC trace root, with no
dimension factor or nonempty-index assumption.
-/

noncomputable section

namespace Parcet.Recovery

variable {A B : Type*} [Fintype A] [Fintype B]

theorem schattenFour_sq_le_frobeniusSq (Y : Matrix A B ℂ) :
    schattenFour Y ^ 2 ≤ frobeniusSq Y := by
  have h := frobeniusSq_mul_le Y Y.conjTranspose
  rw [frobeniusSq_conjTranspose] at h
  have hm : fourthMoment Y ≤ frobeniusSq Y * frobeniusSq Y := by
    simpa only [fourthMoment_eq_frobeniusSq, rowGram] using h
  rw [schattenFour_sq]
  simpa only [Real.sqrt_mul_self (frobeniusSq_nonneg Y)] using Real.sqrt_le_sqrt hm

theorem schattenFour_le_traceFunctional_norm (Y : Matrix A A ℂ) :
    schattenFour Y ≤ ‖schattenFourTraceFunctional Y‖ := by
  have hself : frobeniusSq Y ≤ ‖schattenFourTraceFunctional Y‖ * schattenFour Y := by
    calc
      frobeniusSq Y = (Matrix.trace (Y * Y.conjTranspose)).re := frobeniusSq_eq_trace Y
      _ ≤ ‖Matrix.trace (Y * Y.conjTranspose)‖ := Complex.re_le_norm _
      _ ≤ ‖schattenFourTraceFunctional Y‖ * schattenFour Y :=
        (schattenFourTraceFunctional Y).le_opNorm
          ((schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm Y)
  by_cases hzero : schattenFour Y = 0
  · rw [hzero]
    exact norm_nonneg _
  · have hpos : 0 < schattenFour Y :=
      lt_of_le_of_ne (schattenFour_nonneg Y) (Ne.symm hzero)
    apply (mul_le_mul_right hpos).mp
    simpa only [pow_two] using (schattenFour_sq_le_frobeniusSq Y).trans hself

theorem schattenFour_le_schattenFourThird [DecidableEq A] (Y : Matrix A A ℂ) :
    schattenFour Y ≤ schattenFourThird Y := by
  rw [← schattenFourTraceFunctional_norm]
  exact schattenFour_le_traceFunctional_norm Y

end Parcet.Recovery
