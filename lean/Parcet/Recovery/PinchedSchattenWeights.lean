import Parcet.Recovery.SchattenSandwichBlockWeights

/-!
# Positive weights for two-block relative interpolation

The pinched eighth power of a positive scalar matrix has a positive
block-diagonal eighth root with the same Schatten-eight norm. For a
positive definite input, the associated relative fourth-power weights
have identity diagonal Gram blocks. These are concrete algebraic
identities for the boundary of the interpolation family; no contraction
of that family, and no direct-sum matrix-norm axiom, is asserted here.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix ComplexOrder

section PositiveRoots

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_posDef_of_posSemidef_isUnit {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hunit : IsUnit X) : X.PosDef := by
  refine ⟨hX.isHermitian, fun x hx => ?_⟩
  apply lt_of_le_of_ne (hX.2 x)
  intro hzero
  have hkernel := (hX.dotProduct_mulVec_zero_iff x).mp hzero.symm
  exact hx ((Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (hkernel.trans (Matrix.mulVec_zero X).symm))

theorem matrix_posDef_pow {X : Matrix ι ι ℂ} (hX : X.PosDef) (n : ℕ) :
    (X ^ n).PosDef :=
  matrix_posDef_of_posSemidef_isUnit (hX.posSemidef.pow n) (hX.isUnit.pow n)

/-- Three successive positive square roots, with no choice of eigenvectors
in the statement of its algebraic specification. -/
def matrixPositiveEighthRoot {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    Matrix ι ι ℂ := hX.posSemidef_sqrt.posSemidef_sqrt.sqrt

theorem matrixPositiveEighthRoot_posSemidef {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : (matrixPositiveEighthRoot hX).PosSemidef :=
  hX.posSemidef_sqrt.posSemidef_sqrt.posSemidef_sqrt

theorem matrixPositiveEighthRoot_pow_eight {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : matrixPositiveEighthRoot hX ^ 8 = X := by
  calc
    _ = ((matrixPositiveEighthRoot hX ^ 2) ^ 2) ^ 2 := by
      simp only [← pow_mul]
    _ = X := by simp only [matrixPositiveEighthRoot, Matrix.PosSemidef.sq_sqrt]

theorem matrixPositiveEighthRoot_posDef {X : Matrix ι ι ℂ}
    (hX : X.PosDef) : (matrixPositiveEighthRoot hX.posSemidef).PosDef := by
  apply matrix_posDef_of_posSemidef_isUnit (matrixPositiveEighthRoot_posSemidef _)
  apply (isUnit_pow_iff (by decide : (8 : ℕ) ≠ 0)).mp
  rw [matrixPositiveEighthRoot_pow_eight]
  exact hX.isUnit

end PositiveRoots

section Blocks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The conditional expectation retaining the two diagonal scalar blocks. -/
def scalarBlockPinching (X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem scalarBlockPinching_fromBlocks
    (P : Matrix ι ι ℂ) (Q : Matrix ι κ ℂ)
    (R : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) :
    scalarBlockPinching (Matrix.fromBlocks P Q R S) = Matrix.fromBlocks P 0 0 S := by
  simp only [scalarBlockPinching, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₂₂]

omit [Fintype ι] [Fintype κ] in
@[simp] theorem scalarBlockPinching_one :
    scalarBlockPinching (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) = 1 := by
  rw [← Matrix.fromBlocks_one (l := ι) (m := κ), scalarBlockPinching_fromBlocks]

omit [DecidableEq ι] [DecidableEq κ] in
theorem scalarBlockPinching_trace (X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    Matrix.trace (scalarBlockPinching X) = Matrix.trace X := by
  simp [scalarBlockPinching, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

theorem matrix_fromBlocks_zero_pow (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) (n : ℕ) :
    Matrix.fromBlocks P 0 0 Q ^ n = Matrix.fromBlocks (P ^ n) 0 0 (Q ^ n) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ]

theorem matrix_posSemidef_fromBlocks_zero {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self
    (Matrix.fromBlocks hP.sqrt 0 0 hQ.sqrt)
  simpa only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    hP.posSemidef_sqrt.isHermitian.eq, hQ.posSemidef_sqrt.isHermitian.eq,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hP.sqrt_mul_self, hQ.sqrt_mul_self] using h

theorem matrix_isUnit_fromBlocks_zero {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : IsUnit P) (hQ : IsUnit Q) : IsUnit (Matrix.fromBlocks P 0 0 Q) := by
  refine isUnit_iff_exists.mpr ⟨Matrix.fromBlocks P⁻¹ 0 0 Q⁻¹, ?_, ?_⟩ <;>
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP),
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ),
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP),
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ),
      Matrix.fromBlocks_one]

theorem matrix_posDef_fromBlocks_zero {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) : (Matrix.fromBlocks P 0 0 Q).PosDef :=
  matrix_posDef_of_posSemidef_isUnit
    (matrix_posSemidef_fromBlocks_zero hP.posSemidef hQ.posSemidef)
    (matrix_isUnit_fromBlocks_zero hP.isUnit hQ.isUnit)

theorem matrix_inv_fromBlocks_zero {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : IsUnit P) (hQ : IsUnit Q) :
    (Matrix.fromBlocks P 0 0 Q)⁻¹ = Matrix.fromBlocks P⁻¹ 0 0 Q⁻¹ := by
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP),
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ),
    Matrix.fromBlocks_one]

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrix_posDef_toBlocks₁₁ {X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hX : X.PosDef) :
    X.toBlocks₁₁.PosDef := by
  refine ⟨hX.isHermitian.submatrix Sum.inl, fun x hx => ?_⟩
  have hn : Sum.elim x (0 : κ → ℂ) ≠ 0 := by
    intro heq
    exact hx (funext fun i => congrFun heq (Sum.inl i))
  simpa [Matrix.toBlocks₁₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    using hX.2 (Sum.elim x 0) hn

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrix_posDef_toBlocks₂₂ {X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hX : X.PosDef) :
    X.toBlocks₂₂.PosDef := by
  refine ⟨hX.isHermitian.submatrix Sum.inr, fun x hx => ?_⟩
  have hn : Sum.elim (0 : ι → ℂ) x ≠ 0 := by
    intro heq
    exact hx (funext fun i => congrFun heq (Sum.inr i))
  simpa [Matrix.toBlocks₂₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    using hX.2 (Sum.elim 0 x) hn

omit [DecidableEq ι] [DecidableEq κ] in
theorem scalarBlockPinching_block_bimodule (X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (L₁ R₁ : Matrix ι ι ℂ) (L₂ R₂ : Matrix κ κ ℂ) :
    scalarBlockPinching (Matrix.fromBlocks L₁ 0 0 L₂ * X * Matrix.fromBlocks R₁ 0 0 R₂) =
      Matrix.fromBlocks L₁ 0 0 L₂ * scalarBlockPinching X * Matrix.fromBlocks R₁ 0 0 R₂ := by
  conv_lhs => arg 1; rw [← Matrix.fromBlocks_toBlocks X]
  simp only [scalarBlockPinching, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₂₂]

end Blocks

section Weights

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The first diagonal block of the eighth-root pinched weight. -/
def pinchedEighthRootLeft {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix ι ι ℂ := matrixPositiveEighthRoot ((ha.pow 8).submatrix Sum.inl)

/-- The second diagonal block of the eighth-root pinched weight. -/
def pinchedEighthRootRight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix κ κ ℂ := matrixPositiveEighthRoot ((ha.pow 8).submatrix Sum.inr)

/-- The positive block-diagonal eighth root of the pinched eighth power. -/
def pinchedEighthRoot {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  Matrix.fromBlocks (pinchedEighthRootLeft ha) 0 0 (pinchedEighthRootRight ha)

theorem pinchedEighthRoot_posSemidef {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (ha : a.PosSemidef) : (pinchedEighthRoot ha).PosSemidef :=
  matrix_posSemidef_fromBlocks_zero
    (matrixPositiveEighthRoot_posSemidef _) (matrixPositiveEighthRoot_posSemidef _)

theorem pinchedEighthRoot_pow_eight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (ha : a.PosSemidef) : pinchedEighthRoot ha ^ 8 = scalarBlockPinching (a ^ 8) := by
  simp only [pinchedEighthRoot, matrix_fromBlocks_zero_pow, pinchedEighthRootLeft,
    pinchedEighthRootRight, matrixPositiveEighthRoot_pow_eight, scalarBlockPinching]
  rfl

theorem pinchedEighthRootLeft_posDef {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (ha : a.PosDef) : (pinchedEighthRootLeft ha.posSemidef).PosDef :=
  matrixPositiveEighthRoot_posDef (matrix_posDef_toBlocks₁₁ (matrix_posDef_pow ha 8))

theorem pinchedEighthRootRight_posDef {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (ha : a.PosDef) : (pinchedEighthRootRight ha.posSemidef).PosDef :=
  matrixPositiveEighthRoot_posDef (matrix_posDef_toBlocks₂₂ (matrix_posDef_pow ha 8))

theorem pinchedEighthRoot_posDef {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (ha : a.PosDef) : (pinchedEighthRoot ha.posSemidef).PosDef :=
  matrix_posDef_fromBlocks_zero (pinchedEighthRootLeft_posDef ha)
    (pinchedEighthRootRight_posDef ha)

theorem schattenEight_pow_eight_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (a : Matrix n n ℂ) (ha : a.IsHermitian) :
    schattenEight a ^ 8 = (Matrix.trace (a ^ 8)).re := by
  rw [schattenEight_pow_eight, fourthMoment_eq_trace]
  have hrow : rowGram a = a ^ 2 := by rw [rowGram, ha.eq, pow_two]
  have hrowrow : rowGram (rowGram a) = a ^ 4 := by
    rw [rowGram, rowGram_conjTranspose, hrow, ← pow_add]
  rw [hrowrow, ← pow_add]

theorem pinchedEighthRoot_schattenEight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (ha : a.PosSemidef) : schattenEight (pinchedEighthRoot ha) = schattenEight a := by
  apply (pow_left_inj₀ (schattenEight_nonneg _) (schattenEight_nonneg _)
    (by decide : (8 : ℕ) ≠ 0)).mp
  rw [schattenEight_pow_eight_of_isHermitian _ (pinchedEighthRoot_posSemidef ha).isHermitian,
    pinchedEighthRoot_pow_eight, scalarBlockPinching_trace,
    schattenEight_pow_eight_of_isHermitian _ ha.isHermitian]

/-- The left relative fourth-power weight at the trace boundary. -/
def pinchedLeftFourthWeight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := a ^ 4 * (pinchedEighthRoot ha ^ 4)⁻¹

/-- The right relative fourth-power weight at the trace boundary. -/
def pinchedRightFourthWeight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := (pinchedEighthRoot ha ^ 4)⁻¹ * a ^ 4

theorem pinchedRightFourthWeight_eq_conjTranspose
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    pinchedRightFourthWeight ha = (pinchedLeftFourthWeight ha).conjTranspose := by
  rw [pinchedLeftFourthWeight, Matrix.conjTranspose_mul,
    ((pinchedEighthRoot_posSemidef ha).pow 4).inv.isHermitian.eq,
    (ha.pow 4).isHermitian.eq]
  rfl

theorem pinchedLeftFourthWeight_diagonal_gram
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    scalarBlockPinching ((pinchedLeftFourthWeight ha.posSemidef).conjTranspose *
      pinchedLeftFourthWeight ha.posSemidef) = 1 := by
  let A := pinchedEighthRoot ha.posSemidef
  let C := A ^ 4
  have hA : A.PosDef := pinchedEighthRoot_posDef ha
  have hC : C.PosDef := matrix_posDef_pow hA 4
  have hCinv : C⁻¹ = Matrix.fromBlocks
      (pinchedEighthRootLeft ha.posSemidef ^ 4)⁻¹ 0 0
      (pinchedEighthRootRight ha.posSemidef ^ 4)⁻¹ := by
    dsimp only [C, A, pinchedEighthRoot]
    rw [matrix_fromBlocks_zero_pow]
    exact matrix_inv_fromBlocks_zero
      ((pinchedEighthRootLeft_posDef ha).isUnit.pow 4)
      ((pinchedEighthRootRight_posDef ha).isUnit.pow 4)
  have hgram : (pinchedLeftFourthWeight ha.posSemidef).conjTranspose *
      pinchedLeftFourthWeight ha.posSemidef = C⁻¹ * a ^ 8 * C⁻¹ := by
    change (a ^ 4 * C⁻¹).conjTranspose * (a ^ 4 * C⁻¹) = _
    rw [Matrix.conjTranspose_mul, hC.inv.isHermitian.eq,
      (matrix_posDef_pow ha 4).isHermitian.eq]
    calc
      _ = C⁻¹ * (a ^ 4 * a ^ 4) * C⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← pow_add]
  have hA8 : A ^ 8 = C * C := by dsimp only [C]; rw [← pow_add]
  calc
    _ = scalarBlockPinching (C⁻¹ * a ^ 8 * C⁻¹) := congrArg scalarBlockPinching hgram
    _ = C⁻¹ * scalarBlockPinching (a ^ 8) * C⁻¹ := by
      rw [hCinv, scalarBlockPinching_block_bimodule]
    _ = C⁻¹ * A ^ 8 * C⁻¹ := by rw [pinchedEighthRoot_pow_eight]
    _ = (C⁻¹ * C) * (C * C⁻¹) := by rw [hA8]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hC.isUnit),
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hC.isUnit),
        Matrix.one_mul]

theorem pinchedRightFourthWeight_diagonal_gram
    {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) :
    scalarBlockPinching (pinchedRightFourthWeight ha.posSemidef *
      (pinchedRightFourthWeight ha.posSemidef).conjTranspose) = 1 := by
  rw [pinchedRightFourthWeight_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact pinchedLeftFourthWeight_diagonal_gram ha

/-- Identity diagonal Gram blocks mean that the first block column is
an isometry. This statement also includes an empty block. -/
theorem scalarBlockPinching_left_gram_inl (V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hV : scalarBlockPinching (V.conjTranspose * V) = 1) :
    (V.submatrix id Sum.inl).conjTranspose * V.submatrix id Sum.inl = 1 := by
  ext i j
  have h := congrFun (congrFun hV (Sum.inl i)) (Sum.inl j)
  simpa only [scalarBlockPinching, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁,
    Matrix.submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq,
    Matrix.one_apply, Sum.inl.injEq] using h

theorem scalarBlockPinching_left_gram_inr (V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hV : scalarBlockPinching (V.conjTranspose * V) = 1) :
    (V.submatrix id Sum.inr).conjTranspose * V.submatrix id Sum.inr = 1 := by
  ext i j
  have h := congrFun (congrFun hV (Sum.inr i)) (Sum.inr j)
  simpa only [scalarBlockPinching, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂,
    Matrix.submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq,
    Matrix.one_apply, Sum.inr.injEq] using h

theorem scalarBlockPinching_right_gram_inl (W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hW : scalarBlockPinching (W * W.conjTranspose) = 1) :
    W.submatrix Sum.inl id * (W.submatrix Sum.inl id).conjTranspose = 1 := by
  ext i j
  have h := congrFun (congrFun hW (Sum.inl i)) (Sum.inl j)
  simpa only [scalarBlockPinching, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁,
    Matrix.submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq,
    Matrix.one_apply, Sum.inl.injEq] using h

theorem scalarBlockPinching_right_gram_inr (W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hW : scalarBlockPinching (W * W.conjTranspose) = 1) :
    W.submatrix Sum.inr id * (W.submatrix Sum.inr id).conjTranspose = 1 := by
  ext i j
  have h := congrFun (congrFun hW (Sum.inr i)) (Sum.inr j)
  simpa only [scalarBlockPinching, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂,
    Matrix.submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq,
    Matrix.one_apply, Sum.inr.injEq] using h

/-- The left relative weight at the interpolation point `1/4`. -/
def pinchedLeftRelativeWeight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := a * (pinchedEighthRoot ha)⁻¹

/-- The right relative weight at the interpolation point `1/4`. -/
def pinchedRightRelativeWeight {a : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := (pinchedEighthRoot ha)⁻¹ * a

/-- The pinched weighted input already satisfies the desired maximum
bound with the original scalar weight norms. -/
theorem pinchedWeightedDirectSum_schattenFour_le {A : Type*} [Fintype A]
    {a b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosSemidef) (hb : b.PosSemidef)
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFour (scalarBlockSandwich (pinchedEighthRoot ha) (pinchedEighthRoot hb)
        (scalarBlockDirectSum X Y)) ≤
      max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) *
        schattenEight a * schattenEight b := by
  calc
    _ ≤ max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) *
        schattenEight (pinchedEighthRoot ha) * schattenEight (pinchedEighthRoot hb) :=
      schattenFour_directSum_block_weights_le X Y _ _ _ _
    _ = _ := by rw [pinchedEighthRoot_schattenEight, pinchedEighthRoot_schattenEight]

/-- Exact cancellation at the desired interpolation point. The estimate
that the outer relative map contracts S4 is a separate analytic theorem. -/
theorem pinchedRelativeSandwich_cancel {A : Type*} [Fintype A]
    {a b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (Z : Matrix (A × (ι ⊕ κ)) (A × (ι ⊕ κ)) ℂ) :
    scalarBlockSandwich (pinchedLeftRelativeWeight ha.posSemidef)
        (pinchedRightRelativeWeight hb.posSemidef)
        (scalarBlockSandwich (pinchedEighthRoot ha.posSemidef)
          (pinchedEighthRoot hb.posSemidef) Z) = scalarBlockSandwich a b Z := by
  rw [scalarBlockSandwich_comp, pinchedLeftRelativeWeight, pinchedRightRelativeWeight,
    Matrix.nonsing_inv_mul_cancel_right _ _
      (Matrix.isUnit_iff_isUnit_det _ |>.mp (pinchedEighthRoot_posDef ha).isUnit),
    Matrix.mul_nonsing_inv_cancel_left _ _
      (Matrix.isUnit_iff_isUnit_det _ |>.mp (pinchedEighthRoot_posDef hb).isUnit)]

/-- The input to the relative S4 map is an actual block diagonal weighted
input, to which the already proved maximum estimate applies. -/
theorem pinchedRelativeSandwich_directSum {A : Type*} [Fintype A]
    {a b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    scalarBlockSandwich (pinchedLeftRelativeWeight ha.posSemidef)
        (pinchedRightRelativeWeight hb.posSemidef)
        (scalarBlockDirectSum
          (scalarBlockSandwich (pinchedEighthRootLeft ha.posSemidef)
            (pinchedEighthRootLeft hb.posSemidef) X)
          (scalarBlockSandwich (pinchedEighthRootRight ha.posSemidef)
            (pinchedEighthRootRight hb.posSemidef) Y)) =
      scalarBlockSandwich a b (scalarBlockDirectSum X Y) := by
  rw [← scalarBlockSandwich_directSum_weights]
  exact pinchedRelativeSandwich_cancel ha hb _

end Weights

end Parcet.Recovery
