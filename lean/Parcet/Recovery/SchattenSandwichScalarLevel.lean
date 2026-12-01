import Parcet.Recovery.SchattenFourSandwich

/-!
# The scalar level of the finite sandwich family

At matrix level one the S8 scalar tests are just complex numbers with
their ordinary absolute value. Consequently the sandwich norm is exactly
the already constructed Schatten-four norm. This fixes the base norm of
the matrix family independently of any canonical interpolation claim.
-/

noncomputable section

namespace Parcet.Recovery

@[simp] theorem schattenEight_one_finOne :
    schattenEight (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  norm_num [schattenEight, schattenFour, fourthMoment, rowGram,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem schattenEight_finOne (L : Matrix (Fin 1) (Fin 1) ℂ) :
    schattenEight L = ‖L 0 0‖ := by
  have hL : L = L 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  conv_lhs => rw [hL]
  rw [schattenEight_smul, schattenEight_one_finOne, mul_one]

variable {A : Type*} [Fintype A]

omit [Fintype A] in
theorem scalarBlockSandwich_finOne
    (L R : Matrix (Fin 1) (Fin 1) ℂ)
    (X : Matrix (A × Fin 1) (A × Fin 1) ℂ) :
    scalarBlockSandwich L R X = (L 0 0 * R 0 0) • X := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases i
  fin_cases j
  simp only [scalarBlockSandwich, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul]
  change L 0 0 * X (a, 0) (b, 0) * R 0 0 = L 0 0 * R 0 0 * X (a, 0) (b, 0)
  ring

/-- The matrix level one is precisely the genuine S4 norm. -/
theorem schattenFourSandwichNorm_finOne
    (X : Matrix (A × Fin 1) (A × Fin 1) ℂ) :
    schattenFourSandwichNorm X = schattenFour X := by
  apply le_antisymm
  · apply schattenFourSandwichNorm_le X _ (schattenFour_nonneg X)
    intro L R
    rw [scalarBlockSandwich_finOne, schattenFour_smul, norm_mul,
      schattenEight_finOne, schattenEight_finOne]
    exact le_of_eq (by ring)
  · simpa only [scalarBlockSandwich_one, schattenEight_one_finOne, mul_one] using
      schattenFourSandwichNorm_bound X (1 : Matrix (Fin 1) (Fin 1) ℂ) 1

end Parcet.Recovery
