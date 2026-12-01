import Parcet.Recovery.SchattenEightThirdBasic

/-!
# Adjoint invariance of the square eight-thirds scalar weights

A positive square root transfers the two Gram squares to a single
matrix and its adjoint. The already proved S4/3 adjoint isometry then
identifies the row and column weights. No spectral diagonalization or
transpose isometry of operator-valued matrices is used.
-/

noncomputable section
namespace Parcet.Recovery

open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem schattenFourThird_eq_of_rowGram_eq (X Y : Matrix ι ι ℂ)
    (h : X * X.conjTranspose = Y * Y.conjTranspose) :
    schattenFourThird X = schattenFourThird Y := by
  rw [schattenFourThird_eq_rpow, schattenFourThird_eq_rpow,
    schattenFourThirdMoment_eq_cfc, schattenFourThirdMoment_eq_cfc, h]

/-- The actual row and column Gram matrices have the same four-thirds norm. -/
theorem schattenFourThird_columnGram_eq_rowGram (X : Matrix ι ι ℂ) :
    schattenFourThird (X.conjTranspose * X) =
      schattenFourThird (X * X.conjTranspose) := by
  let hP := Matrix.posSemidef_conjTranspose_mul_self X
  let S := hP.sqrt
  have hS : S.conjTranspose = S := hP.posSemidef_sqrt.isHermitian.eq
  have hSq : S * S = X.conjTranspose * X := hP.sqrt_mul_self
  have hrow : (X * S) * (X * S).conjTranspose =
      (X * X.conjTranspose) * (X * X.conjTranspose).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
    calc
      X * S * (S * X.conjTranspose) = X * (S * S) * X.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSq]; simp only [Matrix.mul_assoc]
  have hcol : (X * S).conjTranspose * (X * S).conjTranspose.conjTranspose =
      (X.conjTranspose * X) * (X.conjTranspose * X).conjTranspose := by
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hS]
    calc
      S * X.conjTranspose * (X * S) = S * (X.conjTranspose * X) * S := by
        simp only [Matrix.mul_assoc]
      _ = (X.conjTranspose * X) * (X.conjTranspose * X) := by
        rw [← hSq]
        simp only [Matrix.mul_assoc]
  calc
    _ = schattenFourThird (X * S).conjTranspose :=
      (schattenFourThird_eq_of_rowGram_eq _ _ hcol).symm
    _ = schattenFourThird (X * S) := schattenFourThird_conjTranspose _
    _ = _ := schattenFourThird_eq_of_rowGram_eq _ _ hrow

@[simp] theorem schattenEightThird_conjTranspose (X : Matrix ι ι ℂ) :
    schattenEightThird X.conjTranspose = schattenEightThird X := by
  simp only [schattenEightThird, Matrix.conjTranspose_conjTranspose]
  rw [schattenFourThird_columnGram_eq_rowGram]

/-- Holder in the reverse order, for a square eight-thirds weight. -/
theorem sqrt_frobeniusSq_mul_le_eight_eightThird
    (X : Matrix κ ι ℂ) (Y : Matrix ι ι ℂ) :
    Real.sqrt (frobeniusSq (X * Y)) ≤ schattenEight X * schattenEightThird Y := by
  have h := sqrt_frobeniusSq_mul_le_eightThird_eight Y.conjTranspose X.conjTranspose
  rw [← Matrix.conjTranspose_mul, frobeniusSq_conjTranspose,
    schattenEightThird_conjTranspose, schattenEight_conjTranspose] at h
  exact h.trans_eq (mul_comm _ _)

end Parcet.Recovery
