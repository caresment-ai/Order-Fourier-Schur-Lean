import Parcet.Recovery.FiniteCalderonIdentification
import Parcet.Recovery.OperatorSchattenFourSpace
import Parcet.Recovery.SchattenOperatorComparison

/-!
# Finite corners of the canonical matrix norm

Scalar amplification commutes with coordinate compression and extension by
zero on the base Hilbert space.  Consequently the independently identified
finite Calderón norm is compatible with every finite corner.  The estimates
comparing the two matrix-level norms depend only on the amplification size.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm

section Algebra
variable {A B ι κ : Type*} [Fintype ι]

theorem scalarBlockSandwich_base_submatrix (e : A ↪ B)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (B × ι) (B × ι) ℂ) :
    scalarBlockSandwich L R
        (X.submatrix (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι))) =
      (scalarBlockSandwich L R X).submatrix
        (e.prodMap (Function.Embedding.refl κ)) (e.prodMap (Function.Embedding.refl κ)) := rfl

theorem scalarBlockSandwich_base_zeroExtend (e : A ↪ B)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich L R
        (schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι)) X) =
      schattenZeroExtend (e.prodMap (Function.Embedding.refl κ))
        (e.prodMap (Function.Embedding.refl κ)) (scalarBlockSandwich L R X) := by
  ext ⟨b, k⟩ ⟨c, l⟩
  by_cases hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb
    by_cases hc : ∃ d, e d = c
    · obtain ⟨d, rfl⟩ := hc
      change (∑ i, ∑ j, L k i *
        schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι)) X
          ((e.prodMap (Function.Embedding.refl ι)) (a, i))
          ((e.prodMap (Function.Embedding.refl ι)) (d, j)) * R j l) =
        schattenZeroExtend (e.prodMap (Function.Embedding.refl κ))
          (e.prodMap (Function.Embedding.refl κ)) (scalarBlockSandwich L R X)
          ((e.prodMap (Function.Embedding.refl κ)) (a, k))
          ((e.prodMap (Function.Embedding.refl κ)) (d, l))
      simp only [schattenZeroExtend_apply, scalarBlockSandwich]
    · have hι (j : ι) : ¬ ∃ d : A × ι,
          (e.prodMap (Function.Embedding.refl ι)) d = (c, j) := by
        rintro ⟨d, hd⟩
        exact hc ⟨d.1, congrArg Prod.fst hd⟩
      have hκ : ¬ ∃ d : A × κ,
          (e.prodMap (Function.Embedding.refl κ)) d = (c, l) := by
        rintro ⟨d, hd⟩
        exact hc ⟨d.1, congrArg Prod.fst hd⟩
      simp only [scalarBlockSandwich,
        schattenZeroExtend_zero_off_column _ _ _ _ _ (hι _),
        schattenZeroExtend_zero_off_column _ _ _ _ _ hκ,
        mul_zero, zero_mul, Finset.sum_const_zero]
  · have hι (i : ι) : ¬ ∃ a : A × ι,
        (e.prodMap (Function.Embedding.refl ι)) a = (b, i) := by
      rintro ⟨a, ha⟩
      exact hb ⟨a.1, congrArg Prod.fst ha⟩
    have hκ : ¬ ∃ a : A × κ,
        (e.prodMap (Function.Embedding.refl κ)) a = (b, k) := by
      rintro ⟨a, ha⟩
      exact hb ⟨a.1, congrArg Prod.fst ha⟩
    simp only [scalarBlockSandwich,
      schattenZeroExtend_zero_off_row _ _ _ _ (hι _) _,
      schattenZeroExtend_zero_off_row _ _ _ _ hκ _,
      mul_zero, zero_mul, Finset.sum_const_zero]

end Algebra

section FiniteNorms
variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]

theorem scalarBlockLift_opNorm_le [DecidableEq A] [DecidableEq ι]
    (L : Matrix ι ι ℂ) : ‖scalarBlockLift (A := A) L‖ ≤ ‖L‖ := by
  letI := finiteMatrixCStarAlgebra (σ := ι)
  letI := finiteMatrixCStarAlgebra (σ := A × ι)
  exact NonUnitalStarAlgHom.norm_apply_le (scalarBlockLiftStarAlgHom (A := A) (ι := ι)) L

theorem schattenFourSandwichNorm_le_schattenFour
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm X ≤ schattenFour X := by
  classical
  apply schattenFourSandwichNorm_le X _ (schattenFour_nonneg X)
  intro L R
  rw [scalarBlockSandwich_eq_lift_mul]
  calc
    _ ≤ ‖scalarBlockLift (A := A) L‖ * schattenFour X *
        ‖scalarBlockLift (A := A) R‖ := schattenFour_mul_mul_le_opNorm _ _ _
    _ ≤ schattenEight L * schattenFour X * schattenEight R := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_right
          ((scalarBlockLift_opNorm_le (A := A) L).trans (matrix_opNorm_le_schattenEight L))
          (schattenFour_nonneg X))
        ((scalarBlockLift_opNorm_le (A := A) R).trans (matrix_opNorm_le_schattenEight R))
        (norm_nonneg (scalarBlockLift (A := A) R))
      exact mul_nonneg (schattenEight_nonneg L) (schattenFour_nonneg X)
    _ = schattenFour X * schattenEight L * schattenEight R := by ring

theorem schattenFour_le_sandwich_identity_weights [DecidableEq ι]
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFour X ≤ schattenFourSandwichNorm X *
      schattenEight (1 : Matrix ι ι ℂ) * schattenEight (1 : Matrix ι ι ℂ) := by
  simpa only [scalarBlockSandwich_one] using schattenFourSandwichNorm_bound X 1 1

theorem schattenFourSandwichNorm_base_submatrix_le (e : A ↪ B)
    (X : Matrix (B × ι) (B × ι) ℂ) :
    schattenFourSandwichNorm
        (X.submatrix (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι))) ≤ schattenFourSandwichNorm X := by
  apply schattenFourSandwichNorm_le _ _ (schattenFourSandwichNorm_nonneg X)
  intro L R
  rw [scalarBlockSandwich_base_submatrix]
  exact (schattenFour_submatrix_le _ _ _).trans (schattenFourSandwichNorm_bound X L R)

theorem schattenFourSandwichNorm_base_zeroExtend (e : A ↪ B)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm
        (schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
          (e.prodMap (Function.Embedding.refl ι)) X) = schattenFourSandwichNorm X := by
  apply le_antisymm
  · apply schattenFourSandwichNorm_le _ _ (schattenFourSandwichNorm_nonneg X)
    intro L R
    rw [scalarBlockSandwich_base_zeroExtend, schattenFour_schattenZeroExtend]
    exact schattenFourSandwichNorm_bound X L R
  · have h := schattenFourSandwichNorm_base_submatrix_le e
      (schattenZeroExtend (e.prodMap (Function.Embedding.refl ι))
        (e.prodMap (Function.Embedding.refl ι)) X)
    simpa only [schattenZeroExtend_submatrix] using h

end FiniteNorms

section OperatorCorners
variable {I A : Type*} [Fintype A]

/-- The actual Hilbert-matrix corner, with no range definition of the carrier. -/
def operatorSchattenFourFiniteMatrix (e : A ↪ I) :
    OperatorSchattenFour I →ₗ[ℂ] Matrix A A ℂ where
  toFun T i j := kernelOperatorCoefficient (e i) (e j)
    (operatorSchattenFourCarrierEquiv T).val
  map_add' T U := by
    ext i j
    exact map_add (kernelOperatorCoefficient (e i) (e j)) _ _
  map_smul' c T := by
    ext i j
    exact map_smul (kernelOperatorCoefficient (e i) (e j)) c _

theorem operatorSchattenFourFiniteMatrix_norm_le (e : A ↪ I)
    (T : OperatorSchattenFour I) :
    schattenFour (operatorSchattenFourFiniteMatrix e T) ≤ ‖T‖ := by
  let s := finiteKernelMatrixRange e
  have he := schattenFour_equiv_reindex (finiteKernelMatrixRangeEquiv e)
    (kernelOperatorMatrix s (operatorSchattenFourCarrierEquiv T).val)
  have hm : (fun i j => kernelOperatorMatrix s (operatorSchattenFourCarrierEquiv T).val
      (finiteKernelMatrixRangeEquiv e i) (finiteKernelMatrixRangeEquiv e j)) =
      operatorSchattenFourFiniteMatrix e T := rfl
  rw [hm] at he
  rw [he]
  exact schattenFour_kernelOperatorMatrix_le (operatorSchattenFourCarrierEquiv T).property s

end OperatorCorners
end Parcet.Recovery
