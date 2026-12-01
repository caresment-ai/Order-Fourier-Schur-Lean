import Parcet.Recovery.CanonicalSchurSpace
import Parcet.Recovery.CanonicalSchurOperatorEmbedding

/-! # Isometric finite Calderón corners inside the full global matrix space -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] Classical.propDecidable

variable {I A : Type*} [Fintype A]

theorem canonicalSchurMatrixNorm_embedding (e : A ↪ I) (n : ℕ)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    canonicalSchurMatrixNorm n
        (operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n))) X) =
      schattenFourSandwichNorm X := by
  apply le_antisymm
  · apply canonicalSchurMatrixNorm_le
    intro s
    rw [canonicalSchurCalderonCorner_norm]
    exact schattenFourSandwichNorm_operatorFiniteMatrix_embedding_le e
      (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) X
  · let s := finiteKernelMatrixRange e
    let e' : A ↪ s := (finiteKernelMatrixRangeEquiv e).toEmbedding
    let T := operatorSchattenFourMatrixEmbedding
      (e.prodMap (Function.Embedding.refl (Fin n))) X
    let Y := operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T
    have hY : Y.submatrix (e'.prodMap (Function.Embedding.refl (Fin n)))
        (e'.prodMap (Function.Embedding.refl (Fin n))) = X := by
      ext ⟨a, i⟩ ⟨b, j⟩
      change kernelOperatorCoefficient (e a, i) (e b, j)
        (operatorSchattenFourCarrierEquiv T).val = X (a, i) (b, j)
      rw [operatorSchattenFourMatrixEmbedding_coefficient]
      exact schattenZeroExtend_apply
        (e.prodMap (Function.Embedding.refl (Fin n)))
        (e.prodMap (Function.Embedding.refl (Fin n))) X (a, i) (b, j)
    calc
      schattenFourSandwichNorm X = schattenFourSandwichNorm
          (Y.submatrix (e'.prodMap (Function.Embedding.refl (Fin n)))
            (e'.prodMap (Function.Embedding.refl (Fin n)))) := by rw [hY]
      _ ≤ schattenFourSandwichNorm Y := schattenFourSandwichNorm_base_submatrix_le e' Y
      _ = ‖canonicalSchurCalderonCorner n s T‖ := (canonicalSchurCalderonCorner_norm n s T).symm
      _ ≤ canonicalSchurMatrixNorm n T := canonicalSchurCalderonCorner_le n s T

/-- A finite canonical matrix embeds by its literal Hilbert-space zero extension. -/
def canonicalSchurFiniteEmbedding (e : A ↪ I) (n : ℕ) :
    SchattenFourSandwichSpace A (Fin n) →ₗᵢ[ℂ] CanonicalSchurMatrixSpace I n where
  toLinearMap := (canonicalSchurMatrixSpaceLinearEquiv (I := I) n).symm.toLinearMap.comp
    ((operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n)))).comp
      (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).toLinearMap)
  norm_map' X := canonicalSchurMatrixNorm_embedding e n
    (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n) X)

theorem canonicalSchurFiniteEmbedding_operator (e : A ↪ I) (n : ℕ)
    (X : SchattenFourSandwichSpace A (Fin n)) :
    canonicalSchurMatrixSpaceLinearEquiv (I := I) n (canonicalSchurFiniteEmbedding e n X) =
      operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n)))
        (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n) X) := rfl

/-- This embeds the whole finite quotient isometrically, including empty corners. -/
def canonicalSchurCalderonEmbedding [DecidableEq A] (e : A ↪ I) (n : ℕ) :
    finiteSchattenFourCalderonSpace A n →ₗᵢ[ℂ] CanonicalSchurMatrixSpace I n :=
  (canonicalSchurFiniteEmbedding e n).comp
    (finiteSchattenFourCalderonEquiv (A := A) n).symm.toLinearIsometry

end Parcet.Recovery
