import Parcet.Recovery.CanonicalSchurFourThirdSpace
import Parcet.Recovery.CanonicalSchurFourThirdOperatorEmbedding

/-! # Isometric finite q matrix-dual corners inside the full global matrix space -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] Classical.propDecidable

variable {I A : Type*} [Fintype A] [DecidableEq A]

theorem canonicalSchurFourThirdMatrixNorm_embedding (e : A ↪ I) (n : ℕ)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    canonicalSchurFourThirdMatrixNorm n
        (operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n))) X) =
      finiteFourThirdSandwichNorm X := by
  apply le_antisymm
  · apply canonicalSchurFourThirdMatrixNorm_le
    intro s
    rw [canonicalSchurFourThirdDualCorner_norm]
    exact finiteFourThirdSandwichNorm_operatorFiniteMatrix_embedding_le e
      (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) X
  · let s := finiteKernelMatrixRange e
    let e' : A ↪ s := (finiteKernelMatrixRangeEquiv e).toEmbedding
    let T := operatorSchattenFourThirdMatrixEmbedding
      (e.prodMap (Function.Embedding.refl (Fin n))) X
    let Y := operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n) T
    have hY : Y.submatrix (e'.prodMap (Function.Embedding.refl (Fin n)))
        (e'.prodMap (Function.Embedding.refl (Fin n))) = X := by
      ext ⟨a, i⟩ ⟨b, j⟩
      change kernelOperatorCoefficient (e a, i) (e b, j)
        (operatorSchattenFourThirdCarrierEquiv T).val = X (a, i) (b, j)
      rw [operatorSchattenFourThirdMatrixEmbedding_coefficient]
      exact schattenZeroExtend_apply
        (e.prodMap (Function.Embedding.refl (Fin n)))
        (e.prodMap (Function.Embedding.refl (Fin n))) X (a, i) (b, j)
    calc
      finiteFourThirdSandwichNorm X = finiteFourThirdSandwichNorm
          (Y.submatrix (e'.prodMap (Function.Embedding.refl (Fin n)))
            (e'.prodMap (Function.Embedding.refl (Fin n)))) := by rw [hY]
      _ ≤ finiteFourThirdSandwichNorm Y := finiteFourThirdSandwichNorm_base_submatrix e' Y
      _ = ‖canonicalSchurFourThirdDualCorner n s T‖ := (canonicalSchurFourThirdDualCorner_norm n s T).symm
      _ ≤ canonicalSchurFourThirdMatrixNorm n T := canonicalSchurFourThirdDualCorner_le n s T

/-- A finite canonical matrix embeds by its literal Hilbert-space zero extension. -/
def canonicalSchurFourThirdFiniteEmbedding (e : A ↪ I) (n : ℕ) :
    FiniteFourThirdSandwichSpace A n →ₗᵢ[ℂ] CanonicalSchurFourThirdMatrixSpace I n where
  toLinearMap := (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).symm.toLinearMap.comp
    ((operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n)))).comp
      (finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n)).toLinearMap)
  norm_map' X := canonicalSchurFourThirdMatrixNorm_embedding e n
    (finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n) X)

theorem canonicalSchurFourThirdFiniteEmbedding_operator (e : A ↪ I) (n : ℕ)
    (X : FiniteFourThirdSandwichSpace A n) :
    canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n (canonicalSchurFourThirdFiniteEmbedding e n X) =
      operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n)))
        (finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n) X) := rfl

/-- Every matrix of full scalar functionals embeds, with the canonical dual norm preserved. -/
def canonicalSchurFourThirdFullDualEmbedding (e : A ↪ I) (n : ℕ) :
    FiniteFullDualMatrixSpace A n →ₗᵢ[ℂ] CanonicalSchurFourThirdMatrixSpace I n :=
  (canonicalSchurFourThirdFiniteEmbedding e n).comp
    (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).symm.toLinearIsometry

end Parcet.Recovery
