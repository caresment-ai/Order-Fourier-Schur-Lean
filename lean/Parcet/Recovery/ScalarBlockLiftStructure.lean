import Parcet.Recovery.PinchedSchattenWeights
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Sum

/-!
# Scalar amplification and the product/sum block identification

Scalar amplification is an actual unital star-algebra homomorphism. It
preserves positive definiteness, powers and inverses of invertible
matrices, including empty base spaces. Reindexing distributes the base
product over a two-block sum, so normalized scalar Gram blocks become
normalized Gram blocks on the full matrix algebra used by interpolation.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix ComplexOrder

section Lift

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [Fintype κ]
  [DecidableEq A] [DecidableEq ι]

omit [Fintype A] [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp] theorem scalarBlockLift_zero :
    scalarBlockLift (A := A) (0 : Matrix κ ι ℂ) = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [scalarBlockLift_apply, Matrix.zero_apply, ite_self]

omit [Fintype A] [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp] theorem scalarBlockLift_add (L R : Matrix κ ι ℂ) :
    scalarBlockLift (A := A) (L + R) = scalarBlockLift L + scalarBlockLift R := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [scalarBlockLift_apply, hab]

omit [Fintype A] [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp] theorem scalarBlockLift_smul (c : ℂ) (L : Matrix κ ι ℂ) :
    scalarBlockLift (A := A) (c • L) = c • scalarBlockLift L := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [scalarBlockLift_apply, hab]

omit [Fintype A] [Fintype ι] [Fintype κ] in
@[simp] theorem scalarBlockLift_one :
    scalarBlockLift (A := A) (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [scalarBlockLift_apply, Matrix.one_apply, hab, hij]

/-- Scalar amplification as a genuine unital complex star-algebra map. -/
def scalarBlockLiftStarAlgHom :
    Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (A × ι) (A × ι) ℂ where
  toFun := scalarBlockLift
  map_zero' := scalarBlockLift_zero
  map_add' := scalarBlockLift_add
  map_one' := scalarBlockLift_one
  map_mul' := scalarBlockLift_mul
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      scalarBlockLift_smul, scalarBlockLift_one]
  map_star' L := (scalarBlockLift_conjTranspose L).symm

@[simp] theorem scalarBlockLiftStarAlgHom_apply (L : Matrix ι ι ℂ) :
    scalarBlockLiftStarAlgHom (A := A) L = scalarBlockLift L := rfl

theorem scalarBlockLift_pow (L : Matrix ι ι ℂ) (n : ℕ) :
    scalarBlockLift (A := A) (L ^ n) = scalarBlockLift L ^ n :=
  map_pow (scalarBlockLiftStarAlgHom (A := A)) L n

theorem scalarBlockLift_isUnit (L : Matrix ι ι ℂ) (hL : IsUnit L) :
    IsUnit (scalarBlockLift (A := A) L) :=
  hL.map (scalarBlockLiftStarAlgHom (A := A))

theorem scalarBlockLift_inv (L : Matrix ι ι ℂ) (hL : IsUnit L) :
    scalarBlockLift (A := A) L⁻¹ = (scalarBlockLift L)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← scalarBlockLift_mul,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hL), scalarBlockLift_one]

theorem scalarBlockLift_posSemidef (L : Matrix ι ι ℂ) (hL : L.PosSemidef) :
    (scalarBlockLift (A := A) L).PosSemidef := by
  apply Matrix.posSemidef_iff_eq_transpose_mul_self.mpr
  refine ⟨scalarBlockLift hL.sqrt, ?_⟩
  rw [scalarBlockLift_conjTranspose, ← scalarBlockLift_mul,
    hL.posSemidef_sqrt.isHermitian.eq, hL.sqrt_mul_self]

theorem scalarBlockLift_posDef (L : Matrix ι ι ℂ) (hL : L.PosDef) :
    (scalarBlockLift (A := A) L).PosDef :=
  matrix_posDef_of_posSemidef_isUnit (scalarBlockLift_posSemidef L hL.posSemidef)
    (scalarBlockLift_isUnit L hL.isUnit)

end Lift

section Reindex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The matrix reindexing algebra equivalence also preserves the star. -/
def matrixReindexStarAlgEquiv (e : ι ≃ κ) : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix κ κ ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem matrixReindexStarAlgEquiv_apply (e : ι ≃ κ) (L : Matrix ι ι ℂ) :
    matrixReindexStarAlgEquiv e L = L.submatrix e.symm e.symm := rfl

theorem matrixReindexStarAlgEquiv_posDef (e : ι ≃ κ) (L : Matrix ι ι ℂ) (hL : L.PosDef) :
    (matrixReindexStarAlgEquiv e L).PosDef :=
  matrix_posDef_of_posSemidef_isUnit (hL.posSemidef.submatrix e.symm)
    (hL.isUnit.map (matrixReindexStarAlgEquiv e))

theorem matrixReindexStarAlgEquiv_schattenFour (e : ι ≃ κ) (L : Matrix ι ι ℂ) :
    schattenFour (matrixReindexStarAlgEquiv e L) = schattenFour L := by
  apply le_antisymm
  · exact schattenFour_submatrix_le e.symm.toEmbedding e.symm.toEmbedding L
  · have h := schattenFour_submatrix_le e.toEmbedding e.toEmbedding
      (L.submatrix e.symm e.symm)
    simpa only [Matrix.submatrix_submatrix, Equiv.coe_toEmbedding,
      Equiv.symm_comp_self, Matrix.submatrix_id_id] using h

end Reindex

section ProductSum

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [Fintype κ]
  [DecidableEq A] [DecidableEq ι] [DecidableEq κ]

/-- Distribute the base index over the two scalar blocks. -/
def scalarBlockSumReindex :
    Matrix (A × (ι ⊕ κ)) (A × (ι ⊕ κ)) ℂ ≃⋆ₐ[ℂ]
      Matrix ((A × ι) ⊕ (A × κ)) ((A × ι) ⊕ (A × κ)) ℂ :=
  matrixReindexStarAlgEquiv (Equiv.prodSumDistrib A ι κ)

theorem scalarBlockSumReindex_directSum
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    scalarBlockSumReindex (scalarBlockDirectSum X Y) = Matrix.fromBlocks X 0 0 Y := by
  ext u v
  rcases u with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases v with ⟨b, j⟩ | ⟨b, j⟩ <;> rfl

theorem scalarBlockSumReindex_schattenFour
    (X : Matrix (A × (ι ⊕ κ)) (A × (ι ⊕ κ)) ℂ) :
    schattenFour (scalarBlockSumReindex X) = schattenFour X :=
  matrixReindexStarAlgEquiv_schattenFour _ _

/-- The scalar amplification expressed in the standard two-block indexing. -/
def scalarBlockSumLiftStarAlgHom :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ →⋆ₐ[ℂ]
      Matrix ((A × ι) ⊕ (A × κ)) ((A × ι) ⊕ (A × κ)) ℂ :=
  (StarAlgHomClass.toStarAlgHom (scalarBlockSumReindex (A := A) (ι := ι) (κ := κ))).comp
    scalarBlockLiftStarAlgHom

@[simp] theorem scalarBlockSumLiftStarAlgHom_apply (L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    scalarBlockSumLiftStarAlgHom (A := A) L = scalarBlockSumReindex (scalarBlockLift L) := rfl

theorem scalarBlockSumLift_conjTranspose (L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    scalarBlockSumLiftStarAlgHom (A := A) L.conjTranspose =
      (scalarBlockSumLiftStarAlgHom L).conjTranspose :=
  map_star (scalarBlockSumLiftStarAlgHom (A := A)) L

theorem scalarBlockSumLift_posDef (L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (hL : L.PosDef) :
    (scalarBlockSumLiftStarAlgHom (A := A) L).PosDef :=
  matrixReindexStarAlgEquiv_posDef _ _ (scalarBlockLift_posDef L hL)

theorem scalarBlockSumLift_inv (L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (hL : IsUnit L) :
    scalarBlockSumLiftStarAlgHom (A := A) L⁻¹ =
      (scalarBlockSumLiftStarAlgHom L)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hL), map_one]

theorem scalarBlockSumLift_fromBlocks
    (P : Matrix ι ι ℂ) (Q : Matrix ι κ ℂ)
    (R : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) :
    scalarBlockSumLiftStarAlgHom (A := A) (Matrix.fromBlocks P Q R S) =
      Matrix.fromBlocks (scalarBlockLift P) (scalarBlockLift Q)
        (scalarBlockLift R) (scalarBlockLift S) := by
  ext u v
  rcases u with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases v with ⟨b, j⟩ | ⟨b, j⟩ <;> rfl

theorem scalarBlockSumLift_pinching (L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    scalarBlockPinching (scalarBlockSumLiftStarAlgHom (A := A) L) =
      scalarBlockSumLiftStarAlgHom (scalarBlockPinching L) := by
  simp only [scalarBlockPinching, scalarBlockSumLift_fromBlocks, scalarBlockLift_zero]
  rfl

/-- Reindexing intertwines scalar sandwiching with actual multiplication
by the amplified scalar matrices. -/
theorem scalarBlockSumReindex_sandwich (L R : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (X : Matrix (A × (ι ⊕ κ)) (A × (ι ⊕ κ)) ℂ) :
    scalarBlockSumReindex (scalarBlockSandwich L R X) =
      scalarBlockSumLiftStarAlgHom L * scalarBlockSumReindex X * scalarBlockSumLiftStarAlgHom R := by
  rw [scalarBlockSandwich_eq_lift_mul, map_mul, map_mul]
  rfl

theorem scalarBlockSumLift_left_diagonal_gram
    (V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hV : scalarBlockPinching (V.conjTranspose * V) = 1) :
    scalarBlockPinching ((scalarBlockSumLiftStarAlgHom (A := A) V).conjTranspose *
      scalarBlockSumLiftStarAlgHom V) = 1 := by
  have h := congrArg (scalarBlockSumLiftStarAlgHom (A := A)) hV
  simpa only [← scalarBlockSumLift_pinching, map_mul, scalarBlockSumLift_conjTranspose,
    map_one] using h

theorem scalarBlockSumLift_right_diagonal_gram
    (W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hW : scalarBlockPinching (W * W.conjTranspose) = 1) :
    scalarBlockPinching (scalarBlockSumLiftStarAlgHom (A := A) W *
      (scalarBlockSumLiftStarAlgHom W).conjTranspose) = 1 := by
  have h := congrArg (scalarBlockSumLiftStarAlgHom (A := A)) hW
  simpa only [← scalarBlockSumLift_pinching, map_mul, scalarBlockSumLift_conjTranspose,
    map_one] using h

theorem scalarBlockSumLift_cols₁_gram (V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hV : scalarBlockPinching (V.conjTranspose * V) = 1) :
    (scalarBlockSumLiftStarAlgHom (A := A) V).toCols₁.conjTranspose *
      (scalarBlockSumLiftStarAlgHom (A := A) V).toCols₁ = 1 :=
  scalarBlockPinching_left_gram_inl _ (scalarBlockSumLift_left_diagonal_gram V hV)

theorem scalarBlockSumLift_cols₂_gram (V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hV : scalarBlockPinching (V.conjTranspose * V) = 1) :
    (scalarBlockSumLiftStarAlgHom (A := A) V).toCols₂.conjTranspose *
      (scalarBlockSumLiftStarAlgHom (A := A) V).toCols₂ = 1 :=
  scalarBlockPinching_left_gram_inr _ (scalarBlockSumLift_left_diagonal_gram V hV)

theorem scalarBlockSumLift_rows₁_gram (W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hW : scalarBlockPinching (W * W.conjTranspose) = 1) :
    (scalarBlockSumLiftStarAlgHom (A := A) W).toRows₁ *
      (scalarBlockSumLiftStarAlgHom (A := A) W).toRows₁.conjTranspose = 1 :=
  scalarBlockPinching_right_gram_inl _ (scalarBlockSumLift_right_diagonal_gram W hW)

theorem scalarBlockSumLift_rows₂_gram (W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hW : scalarBlockPinching (W * W.conjTranspose) = 1) :
    (scalarBlockSumLiftStarAlgHom (A := A) W).toRows₂ *
      (scalarBlockSumLiftStarAlgHom (A := A) W).toRows₂.conjTranspose = 1 :=
  scalarBlockPinching_right_gram_inr _ (scalarBlockSumLift_right_diagonal_gram W hW)

theorem scalarBlockSumLift_pinchedEighthRoot
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    scalarBlockSumLiftStarAlgHom (A := A) (pinchedEighthRoot ha) =
      Matrix.fromBlocks (scalarBlockLift (pinchedEighthRootLeft ha)) 0 0
        (scalarBlockLift (pinchedEighthRootRight ha)) := by
  rw [pinchedEighthRoot, scalarBlockSumLift_fromBlocks, scalarBlockLift_zero,
    scalarBlockLift_zero]

theorem scalarBlockSumLift_pinchedLeftFourthWeight
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    scalarBlockSumLiftStarAlgHom (A := A) (pinchedLeftFourthWeight ha.posSemidef) =
      scalarBlockSumLiftStarAlgHom a ^ 4 *
        (scalarBlockSumLiftStarAlgHom (pinchedEighthRoot ha.posSemidef) ^ 4)⁻¹ := by
  rw [pinchedLeftFourthWeight, map_mul,
    scalarBlockSumLift_inv _ ((pinchedEighthRoot_posDef ha).isUnit.pow 4), map_pow, map_pow]

theorem scalarBlockSumLift_pinchedRightFourthWeight
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    scalarBlockSumLiftStarAlgHom (A := A) (pinchedRightFourthWeight ha.posSemidef) =
      (scalarBlockSumLiftStarAlgHom (pinchedEighthRoot ha.posSemidef) ^ 4)⁻¹ *
        scalarBlockSumLiftStarAlgHom a ^ 4 := by
  rw [pinchedRightFourthWeight, map_mul,
    scalarBlockSumLift_inv _ ((pinchedEighthRoot_posDef ha).isUnit.pow 4), map_pow, map_pow]

theorem scalarBlockSumLift_pinchedLeftRelativeWeight
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    scalarBlockSumLiftStarAlgHom (A := A) (pinchedLeftRelativeWeight ha.posSemidef) =
      scalarBlockSumLiftStarAlgHom a *
        (scalarBlockSumLiftStarAlgHom (pinchedEighthRoot ha.posSemidef))⁻¹ := by
  rw [pinchedLeftRelativeWeight, map_mul,
    scalarBlockSumLift_inv _ (pinchedEighthRoot_posDef ha).isUnit]

theorem scalarBlockSumLift_pinchedRightRelativeWeight
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    scalarBlockSumLiftStarAlgHom (A := A) (pinchedRightRelativeWeight ha.posSemidef) =
      (scalarBlockSumLiftStarAlgHom (pinchedEighthRoot ha.posSemidef))⁻¹ *
        scalarBlockSumLiftStarAlgHom a := by
  rw [pinchedRightRelativeWeight, map_mul,
    scalarBlockSumLift_inv _ (pinchedEighthRoot_posDef ha).isUnit]

/-- The first block column of the actual amplified relative fourth
weight is an isometry. -/
theorem liftedPinchedLeftFourthWeight_cols₁_gram
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    let V := scalarBlockSumLiftStarAlgHom (A := A) a ^ 4 *
      (scalarBlockSumLiftStarAlgHom (pinchedEighthRoot ha.posSemidef) ^ 4)⁻¹
    V.toCols₁.conjTranspose * V.toCols₁ = 1 := by
  simpa only [scalarBlockSumLift_pinchedLeftFourthWeight (A := A) ha] using
    scalarBlockSumLift_cols₁_gram (A := A) _ (pinchedLeftFourthWeight_diagonal_gram ha)

theorem liftedPinchedLeftFourthWeight_cols₂_gram
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    let V := scalarBlockSumLiftStarAlgHom (A := A) a ^ 4 *
      (scalarBlockSumLiftStarAlgHom (pinchedEighthRoot ha.posSemidef) ^ 4)⁻¹
    V.toCols₂.conjTranspose * V.toCols₂ = 1 := by
  simpa only [scalarBlockSumLift_pinchedLeftFourthWeight (A := A) ha] using
    scalarBlockSumLift_cols₂_gram (A := A) _ (pinchedLeftFourthWeight_diagonal_gram ha)

theorem liftedPinchedRightFourthWeight_rows₁_gram
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    let W := (scalarBlockSumLiftStarAlgHom (A := A) (pinchedEighthRoot ha.posSemidef) ^ 4)⁻¹ *
      scalarBlockSumLiftStarAlgHom a ^ 4
    W.toRows₁ * W.toRows₁.conjTranspose = 1 := by
  simpa only [scalarBlockSumLift_pinchedRightFourthWeight (A := A) ha] using
    scalarBlockSumLift_rows₁_gram (A := A) _ (pinchedRightFourthWeight_diagonal_gram ha)

theorem liftedPinchedRightFourthWeight_rows₂_gram
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    let W := (scalarBlockSumLiftStarAlgHom (A := A) (pinchedEighthRoot ha.posSemidef) ^ 4)⁻¹ *
      scalarBlockSumLiftStarAlgHom a ^ 4
    W.toRows₂ * W.toRows₂.conjTranspose = 1 := by
  simpa only [scalarBlockSumLift_pinchedRightFourthWeight (A := A) ha] using
    scalarBlockSumLift_rows₂_gram (A := A) _ (pinchedRightFourthWeight_diagonal_gram ha)

end ProductSum

end Parcet.Recovery
