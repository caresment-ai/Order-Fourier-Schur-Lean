import Parcet.Recovery.CanonicalSchurFiniteCorners

/-! # Actual finite matrix embeddings and their amplified corner naturality -/

noncomputable section
namespace Parcet.Recovery

variable {I A B : Type*} [Fintype A] [Fintype B]

theorem finiteKernelFromMatrix_eq_schattenZeroExtend (e : A ↪ I)
    (X : Matrix A A ℂ) (i j : I) :
    finiteKernelFromMatrix e X (i, j) = schattenZeroExtend e e X i j := by
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ b, e b = j
    · obtain ⟨b, rfl⟩ := hj
      rw [finiteKernelFromMatrix_apply, schattenZeroExtend_apply]
    · rw [schattenZeroExtend_zero_off_column e e X (e a) j hj]
      apply finiteKernelFromMatrix_zero_off
      rintro ⟨⟨b, c⟩, h⟩
      exact hj ⟨c, congrArg Prod.snd h⟩
  · rw [schattenZeroExtend_zero_off_row e e X i hi j]
    apply finiteKernelFromMatrix_zero_off
    rintro ⟨⟨a, b⟩, h⟩
    exact hi ⟨a, congrArg Prod.fst h⟩

/-- Extension by zero as a linear map into all actual S4 operators. -/
def operatorSchattenFourMatrixEmbedding (e : A ↪ I) :
    Matrix A A ℂ →ₗ[ℂ] OperatorSchattenFour I :=
  ((kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).toLinearMap.comp
    (kernelSchattenFourFiniteEmbedding e).toLinearMap).comp
      (schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm.toLinearMap

theorem operatorSchattenFourMatrixEmbedding_norm (e : A ↪ I) (X : Matrix A A ℂ) :
    ‖operatorSchattenFourMatrixEmbedding e X‖ = schattenFour X := by
  change ‖kernelSchattenFourOperatorLinearIsometryEquiv
    (kernelSchattenFourFiniteEmbedding e (schattenFourSpaceLinearEquiv.symm X))‖ = _
  rw [(kernelSchattenFourOperatorLinearIsometryEquiv (I := I)).norm_map,
    (kernelSchattenFourFiniteEmbedding e).norm_map]
  rfl

theorem operatorSchattenFourMatrixEmbedding_coefficient (e : A ↪ I)
    (X : Matrix A A ℂ) (i j : I) :
    kernelOperatorCoefficient i j
        (operatorSchattenFourCarrierEquiv (operatorSchattenFourMatrixEmbedding e X)).val =
      schattenZeroExtend e e X i j := by
  change kernelSchattenFourCoefficient i j
    (kernelSchattenFourInclusion (finiteKernelFromMatrix e X)) = _
  rw [kernelSchattenFourCoefficient_inclusion, finiteKernelFromMatrix_eq_schattenZeroExtend]

omit [Fintype B] in
theorem operatorSchattenFourFiniteMatrix_embedding (e : A ↪ I) (f : B ↪ I)
    (X : Matrix A A ℂ) :
    operatorSchattenFourFiniteMatrix f (operatorSchattenFourMatrixEmbedding e X) =
      (schattenZeroExtend e e X).submatrix f f := by
  ext i j
  exact operatorSchattenFourMatrixEmbedding_coefficient e X (f i) (f j)

section Amplification
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype B] in
theorem scalarBlockSandwich_operatorFiniteMatrix_embedding (e : A ↪ I) (f : B ↪ I)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich L R
        (operatorSchattenFourFiniteMatrix (f.prodMap (Function.Embedding.refl ι))
          (operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl ι)) X)) =
      operatorSchattenFourFiniteMatrix (f.prodMap (Function.Embedding.refl κ))
        (operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl κ))
          (scalarBlockSandwich L R X)) := by
  rw [operatorSchattenFourFiniteMatrix_embedding, operatorSchattenFourFiniteMatrix_embedding,
    scalarBlockSandwich_base_submatrix, scalarBlockSandwich_base_zeroExtend]

theorem schattenFourSandwichNorm_operatorFiniteMatrix_embedding_le
    (e : A ↪ I) (f : B ↪ I) (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm
        (operatorSchattenFourFiniteMatrix (f.prodMap (Function.Embedding.refl ι))
          (operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl ι)) X)) ≤
      schattenFourSandwichNorm X := by
  apply schattenFourSandwichNorm_le _ _ (schattenFourSandwichNorm_nonneg X)
  intro L R
  rw [scalarBlockSandwich_operatorFiniteMatrix_embedding]
  exact (operatorSchattenFourFiniteMatrix_norm_le _ _).trans
    ((operatorSchattenFourMatrixEmbedding_norm _ _).le.trans
      (schattenFourSandwichNorm_bound X L R))

end Amplification
end Parcet.Recovery
