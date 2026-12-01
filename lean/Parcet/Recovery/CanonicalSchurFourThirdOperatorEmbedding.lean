import Parcet.Recovery.CanonicalSchurFourThirdSpace
import Parcet.Recovery.CanonicalSchurOperatorEmbedding

/-! # Actual finite q matrix embeddings and their amplified corner naturality -/

noncomputable section
namespace Parcet.Recovery

attribute [local instance] Classical.propDecidable

variable {I A B : Type*} [Fintype A] [Fintype B]

/-- Extension by zero as a linear map into all actual S4/3 operators. -/
def operatorSchattenFourThirdMatrixEmbedding (e : A ↪ I) :
    Matrix A A ℂ →ₗ[ℂ] OperatorSchattenFourThird I :=
  ((kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).toLinearMap.comp
    (kernelSchattenFourThirdFiniteEmbedding e).toLinearMap).comp
      (schattenFourThirdSpaceLinearEquiv (A := A)).symm.toLinearMap

theorem operatorSchattenFourThirdMatrixEmbedding_norm [DecidableEq A]
    (e : A ↪ I) (X : Matrix A A ℂ) :
    ‖operatorSchattenFourThirdMatrixEmbedding e X‖ = schattenFourThird X := by
  change ‖kernelSchattenFourThirdOperatorLinearIsometryEquiv
    (kernelSchattenFourThirdFiniteEmbedding e (schattenFourThirdSpaceLinearEquiv.symm X))‖ = _
  rw [(kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I)).norm_map,
    (kernelSchattenFourThirdFiniteEmbedding e).norm_map, schattenFourThirdSpace_norm_formula]
  rfl

theorem operatorSchattenFourThirdMatrixEmbedding_coefficient (e : A ↪ I)
    (X : Matrix A A ℂ) (i j : I) :
    kernelOperatorCoefficient i j
        (operatorSchattenFourThirdCarrierEquiv (operatorSchattenFourThirdMatrixEmbedding e X)).val =
      schattenZeroExtend e e X i j := by
  change kernelSchattenFourThirdCoefficient i j
    (kernelSchattenFourThirdInclusion (finiteKernelFromMatrix e X)) = _
  rw [kernelSchattenFourThirdCoefficient_inclusion, finiteKernelFromMatrix_eq_schattenZeroExtend]

omit [Fintype B] in
theorem operatorSchattenFourThirdFiniteMatrix_embedding (e : A ↪ I) (f : B ↪ I)
    (X : Matrix A A ℂ) :
    operatorSchattenFourThirdFiniteMatrix f (operatorSchattenFourThirdMatrixEmbedding e X) =
      (schattenZeroExtend e e X).submatrix f f := by
  ext i j
  exact operatorSchattenFourThirdMatrixEmbedding_coefficient e X (f i) (f j)

section Amplification
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype B] in
theorem scalarBlockSandwich_operatorFourThirdFiniteMatrix_embedding (e : A ↪ I) (f : B ↪ I)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich L R
        (operatorSchattenFourThirdFiniteMatrix (f.prodMap (Function.Embedding.refl ι))
          (operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl ι)) X)) =
      operatorSchattenFourThirdFiniteMatrix (f.prodMap (Function.Embedding.refl κ))
        (operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl κ))
          (scalarBlockSandwich L R X)) := by
  rw [operatorSchattenFourThirdFiniteMatrix_embedding, operatorSchattenFourThirdFiniteMatrix_embedding,
    scalarBlockSandwich_base_submatrix, scalarBlockSandwich_base_zeroExtend]

theorem finiteFourThirdSandwichNorm_operatorFiniteMatrix_embedding_le
    [DecidableEq ι] (e : A ↪ I) (f : B ↪ I) (X : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourThirdSandwichNorm
        (operatorSchattenFourThirdFiniteMatrix (f.prodMap (Function.Embedding.refl ι))
          (operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl ι)) X)) ≤
      finiteFourThirdSandwichNorm X := by
  apply finiteFourThirdSandwichNorm_le _ _ (finiteFourThirdSandwichNorm_nonneg X)
  intro L R
  rw [scalarBlockSandwich_operatorFourThirdFiniteMatrix_embedding]
  exact (operatorSchattenFourThirdFiniteMatrix_norm_le _ _).trans
    ((operatorSchattenFourThirdMatrixEmbedding_norm _ _).le.trans
      (finiteFourThirdSandwichNorm_bound X L R))

end Amplification
end Parcet.Recovery
