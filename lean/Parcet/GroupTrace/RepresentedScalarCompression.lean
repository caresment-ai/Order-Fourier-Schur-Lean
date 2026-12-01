import Parcet.GroupTrace.RepresentedScalarStarHom
import Parcet.GroupTrace.RepresentedBlockAbsoluteTrace

/-!
# Scalar isometric compression of actual represented operators

A rectangular column isometry and row coisometry compress the concrete
represented operator norm contractively. The proof realizes the
rectangular factors as opposite corners in one larger represented
C-star algebra and uses its C-star norm identity. Cyclicity of the
actual amplified trace then gives the absolute-trace pairing endpoint.
-/

noncomputable section

namespace Parcet.GroupTrace

private theorem tracialCompression_cstar_one_norm_le {A : Type*} [CStarAlgebra A] :
    ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · have hzero : (1 : A) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact zero_le_one
  · exact (norm_one : ‖(1 : A)‖ = 1).le

private theorem tracialCompression_star_norm_le {A : Type*} [CStarAlgebra A]
    (X : A) (hX : ‖X‖ ≤ 1) : ‖star X‖ ≤ 1 := by
  simpa only [norm_star] using hX

universe uG uι uκ

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem represented_operator_one_norm_le :
    ‖(1 : matrixActionRange (G := G) (ι := ι))‖ ≤ 1 :=
  tracialCompression_cstar_one_norm_le

/-- The scalar rectangular matrix as the upper right corner of an actual operator. -/
def representedScalarUpperCorner (V : Matrix ι κ ℂ) :
    matrixActionRange (G := G) (ι := ι ⊕ κ) :=
  representedScalarMatrix (Matrix.fromBlocks 0 V 0 0)

theorem representedScalarUpperCorner_matrix (V : Matrix ι κ ℂ) :
    representedMatrix (representedScalarUpperCorner (G := G) V) =
      Matrix.fromBlocks 0 (scalarMatrixLift V) 0 0 := by
  rw [representedScalarUpperCorner, representedScalarMatrix_matrix,
    scalarMatrixLift_fromBlocks, scalarMatrixLift_zero, scalarMatrixLift_zero,
    scalarMatrixLift_zero]

/-- A normalized scalar column has the expected corner projection as its Gram operator. -/
theorem representedScalarUpperCorner_gram (V : Matrix ι κ ℂ)
    (hV : V.conjTranspose * V = 1) :
    star (representedScalarUpperCorner (G := G) V) * representedScalarUpperCorner V =
      representedBlockDiagonal (0 : matrixActionRange (G := G) (ι := ι))
        (1 : matrixActionRange (G := G) (ι := κ)) := by
  apply representedMatrix_injective
  simp only [representedMatrix_mul, representedMatrix_star, representedScalarUpperCorner_matrix,
    Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    representedBlockDiagonal_matrix, representedMatrix_zero, representedMatrix_one]
  rw [← scalarMatrixLift_conjTranspose, ← scalarMatrixLift_mul, hV, scalarMatrixLift_one]

/-- The upper corner of a scalar column isometry is an operator contraction. -/
theorem representedScalarUpperCorner_norm_le (V : Matrix ι κ ℂ)
    (hV : V.conjTranspose * V = 1) : ‖representedScalarUpperCorner (G := G) V‖ ≤ 1 := by
  have hsq : ‖representedScalarUpperCorner (G := G) V‖ *
      ‖representedScalarUpperCorner (G := G) V‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, representedScalarUpperCorner_gram V hV,
      representedBlockDiagonal_norm, norm_zero]
    exact max_le zero_le_one represented_operator_one_norm_le
  nlinarith [norm_nonneg (representedScalarUpperCorner (G := G) V)]

/-- The scalar rectangular matrix as the lower left corner of an actual operator. -/
def representedScalarLowerCorner (W : Matrix κ ι ℂ) :
    matrixActionRange (G := G) (ι := ι ⊕ κ) :=
  star (representedScalarUpperCorner W.conjTranspose)

theorem representedScalarLowerCorner_matrix (W : Matrix κ ι ℂ) :
    representedMatrix (representedScalarLowerCorner (G := G) W) =
      Matrix.fromBlocks 0 0 (scalarMatrixLift W) 0 := by
  rw [representedScalarLowerCorner, representedMatrix_star,
    representedScalarUpperCorner_matrix]
  simp only [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, scalarMatrixLift_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

theorem representedScalarLowerCorner_norm_le (W : Matrix κ ι ℂ)
    (hW : W * W.conjTranspose = 1) : ‖representedScalarLowerCorner (G := G) W‖ ≤ 1 := by
  apply tracialCompression_star_norm_le
  apply representedScalarUpperCorner_norm_le
  simpa only [Matrix.conjTranspose_conjTranspose] using hW

/-- A rectangular scalar compression is literally a product of two opposite corners. -/
theorem representedScalarSandwich_corner_identity
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedScalarLowerCorner W *
        representedBlockDiagonal Y (0 : matrixActionRange (G := G) (ι := κ)) *
        representedScalarUpperCorner V =
      representedBlockDiagonal (0 : matrixActionRange (G := G) (ι := ι))
        (representedScalarSandwich W V Y) := by
  apply representedMatrix_injective
  simp only [representedMatrix_mul, representedScalarLowerCorner_matrix,
    representedScalarUpperCorner_matrix, representedBlockDiagonal_matrix,
    representedMatrix_zero, representedScalarSandwich_matrix,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Actual operator norm contraction across different represented matrix levels. -/
theorem representedScalarSandwich_isometry_compression_norm
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (hV : V.conjTranspose * V = 1) (hW : W * W.conjTranspose = 1)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedScalarSandwich W V Y‖ ≤ ‖Y‖ := by
  let U := representedScalarUpperCorner (G := G) V
  let L := representedScalarLowerCorner (G := G) W
  let D := representedBlockDiagonal Y (0 : matrixActionRange (G := G) (ι := κ))
  have hU : ‖U‖ ≤ 1 := representedScalarUpperCorner_norm_le V hV
  have hL : ‖L‖ ≤ 1 := representedScalarLowerCorner_norm_le W hW
  have hD : ‖D‖ = ‖Y‖ := by
    rw [representedBlockDiagonal_norm, norm_zero, max_eq_left (norm_nonneg Y)]
  have hnorm : ‖L * D * U‖ = ‖representedScalarSandwich W V Y‖ := by
    rw [representedScalarSandwich_corner_identity, representedBlockDiagonal_norm,
      norm_zero, max_eq_right (norm_nonneg _)]
  rw [← hnorm]
  calc
    ‖L * D * U‖ ≤ ‖L * D‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ (‖L‖ * ‖D‖) * ‖U‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg U)
    _ ≤ (1 * ‖D‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg D)) hU
        (norm_nonneg U) (mul_nonneg zero_le_one (norm_nonneg D))
    _ = ‖Y‖ := by rw [one_mul, mul_one, hD]

theorem representedScalarSandwich_trace_transpose [DecidableEq G]
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (Y : matrixActionRange (G := G) (ι := ι))
    (Z : matrixActionRange (G := G) (ι := κ)) :
    representedTrace (Y * representedScalarSandwich V W Z) =
      representedTrace (representedScalarSandwich W V Y * Z) := by
  simp only [representedTrace, representedMatrix_mul, representedScalarSandwich_matrix]
  calc
    _ = matrixTrace ((representedMatrix Y * scalarMatrixLift (G := G) V * representedMatrix Z) *
        scalarMatrixLift (G := G) W) := by simp only [Matrix.mul_assoc]
    _ = matrixTrace (scalarMatrixLift (G := G) W *
        (representedMatrix Y * scalarMatrixLift (G := G) V * representedMatrix Z)) := matrixTrace_mul _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The trace endpoint for an arbitrary represented block under normalized scalar weights. -/
theorem representedScalarSandwich_isometry_trace_bound [DecidableEq G]
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ)
    (hV : V.conjTranspose * V = 1) (hW : W * W.conjTranspose = 1)
    (Y : matrixActionRange (G := G) (ι := ι))
    (Z : matrixActionRange (G := G) (ι := κ)) :
    ‖representedTrace (Y * representedScalarSandwich V W Z)‖ ≤
      ‖Y‖ * representedAbsoluteTrace Z := by
  rw [representedScalarSandwich_trace_transpose]
  exact (representedAbsoluteTrace_pairing (representedScalarSandwich W V Y) Z).trans
    (mul_le_mul_of_nonneg_right
      (representedScalarSandwich_isometry_compression_norm V W hV hW Y)
      (representedAbsoluteTrace_nonneg Z))

section TwoBlocks

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- A scalar sandwich of the actual block diagonal is the sum of its two block sandwiches. -/
theorem representedScalarSandwich_blockDiagonal
    (V : Matrix μ (ι ⊕ κ) ℂ) (W : Matrix (ι ⊕ κ) μ ℂ)
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    representedScalarSandwich V W (representedBlockDiagonal X Y) =
      representedScalarSandwich V.toCols₁ W.toRows₁ X +
        representedScalarSandwich V.toCols₂ W.toRows₂ Y := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedBlockDiagonal_matrix,
    representedMatrix_add]
  calc
    _ = Matrix.fromCols (scalarMatrixLift (G := G) V).toCols₁
          (scalarMatrixLift (G := G) V).toCols₂ *
        Matrix.fromBlocks (representedMatrix X) 0 0 (representedMatrix Y) *
        Matrix.fromRows (scalarMatrixLift (G := G) W).toRows₁
          (scalarMatrixLift (G := G) W).toRows₂ := by
      rw [Matrix.fromCols_toCols, Matrix.fromRows_toRows]
    _ = _ := by
      rw [Matrix.fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.fromCols_mul_fromRows]
      rfl

/-- The exact right trace endpoint for two arbitrary represented blocks. -/
theorem representedScalarSandwich_blockDiagonal_trace_bound [DecidableEq G]
    (V : Matrix μ (ι ⊕ κ) ℂ) (W : Matrix (ι ⊕ κ) μ ℂ)
    (hV₁ : V.toCols₁.conjTranspose * V.toCols₁ = 1)
    (hW₁ : W.toRows₁ * W.toRows₁.conjTranspose = 1)
    (hV₂ : V.toCols₂.conjTranspose * V.toCols₂ = 1)
    (hW₂ : W.toRows₂ * W.toRows₂.conjTranspose = 1)
    (C : matrixActionRange (G := G) (ι := μ))
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    ‖representedTrace (C * representedScalarSandwich V W (representedBlockDiagonal X Y))‖ ≤
      ‖C‖ * representedAbsoluteTrace (representedBlockDiagonal X Y) := by
  rw [representedScalarSandwich_blockDiagonal, mul_add, representedTrace_add,
    representedBlockDiagonal_absoluteTrace]
  calc
    _ ≤ ‖representedTrace (C * representedScalarSandwich V.toCols₁ W.toRows₁ X)‖ +
        ‖representedTrace (C * representedScalarSandwich V.toCols₂ W.toRows₂ Y)‖ :=
      norm_add_le _ _
    _ ≤ ‖C‖ * representedAbsoluteTrace X + ‖C‖ * representedAbsoluteTrace Y :=
      add_le_add
        (representedScalarSandwich_isometry_trace_bound V.toCols₁ W.toRows₁ hV₁ hW₁ C X)
        (representedScalarSandwich_isometry_trace_bound V.toCols₂ W.toRows₂ hV₂ hW₂ C Y)
    _ = _ := by ring

end TwoBlocks

end Parcet.GroupTrace
