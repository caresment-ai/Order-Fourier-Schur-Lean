import Parcet.Recovery.FiniteFullDualMatrixSandwich

/-!
# Compatible finite corners for the actual q matrix norm

Compression acts on the base matrix algebra and leaves the scalar matrix
level unchanged. It is contractive for the literal S8/3--S4/3 supremum;
extension by zero is isometric. Both facts use the already proved
fractional Schatten corner identities, with no dimension constants.
-/

noncomputable section
namespace Parcet.Recovery

variable {A B ι : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- Base compression is contractive at each actual q matrix level. -/
theorem finiteFourThirdSandwichNorm_base_submatrix
    (e : A ↪ B) (X : Matrix (B × ι) (B × ι) ℂ) :
    finiteFourThirdSandwichNorm
        (X.submatrix (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι))) ≤ finiteFourThirdSandwichNorm X := by
  apply finiteFourThirdSandwichNorm_le _ _ (finiteFourThirdSandwichNorm_nonneg X)
  intro L R
  rw [scalarBlockSandwich_base_submatrix]
  exact (schattenFourThird_submatrix_le (e.prodMap (Function.Embedding.refl ι))
    (scalarBlockSandwich L R X)).trans (finiteFourThirdSandwichNorm_bound X L R)

theorem finiteFourThirdSandwichNorm_base_zeroExtend_le
    (e : A ↪ B) (X : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm
        (schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι)) X) ≤ finiteFourThirdSandwichNorm X := by
  apply finiteFourThirdSandwichNorm_le _ _ (finiteFourThirdSandwichNorm_nonneg X)
  intro L R
  rw [scalarBlockSandwich_base_zeroExtend, schattenFourThird_schattenZeroExtend]
  exact finiteFourThirdSandwichNorm_bound X L R

/-- Extension by zero preserves the exact matrix norm, including empty bases and levels. -/
theorem finiteFourThirdSandwichNorm_base_zeroExtend
    (e : A ↪ B) (X : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm
        (schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι)) X) = finiteFourThirdSandwichNorm X := by
  apply le_antisymm (finiteFourThirdSandwichNorm_base_zeroExtend_le e X)
  have h := finiteFourThirdSandwichNorm_base_submatrix e
    (schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
      (e.prodMap (Function.Embedding.refl ι)) X)
  simpa only [schattenZeroExtend_submatrix] using h

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype ι] [DecidableEq ι] in
@[simp] theorem schattenEightThird_one_finOne :
    schattenEightThird (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  rw [schattenEightThird, Matrix.conjTranspose_one, Matrix.one_mul,
    schattenFourThird_eq_column_rpow, Matrix.conjTranspose_one, Matrix.one_mul]
  simp

omit [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] in
/-- The scalar matrix level has exactly the independently proved fractional norm. -/
theorem finiteFourThirdSandwichNorm_finOne
    (X : Matrix (A × Fin 1) (A × Fin 1) ℂ) :
    finiteFourThirdSandwichNorm X = schattenFourThird X := by
  apply le_antisymm (finiteFourThirdSandwichNorm_le_schattenFourThird X)
  simpa only [schattenEightThird_one_finOne, one_pow, mul_one] using
    schattenFourThird_le_finiteFourThirdSandwichNorm X

end Parcet.Recovery
