import Parcet.GroupTrace.RepresentedScalarCompression
import Parcet.Recovery.SchattenOperatorComparison

/-!
# Actual operator bounds for rectangular scalar Hilbert--Schmidt weights

The rectangular scalar weights act through opposite corners of the actual
represented C-star algebra. Their operator norms are bounded by their
literal Hilbert--Schmidt roots, uniformly in the represented matrix level.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem scalarHS_star_norm_bound {D : Type*} [CStarAlgebra D]
    (X : D) (r : ℝ) (h : ‖X‖ ≤ r) : ‖star X‖ ≤ r := by
  simpa only [norm_star] using h

private theorem scalarHS_product_norm_bound {D : Type*} [CStarAlgebra D]
    (L X R : D) (a b : ℝ) (hL : ‖L‖ ≤ a) (hR : ‖R‖ ≤ b) :
    ‖L * X * R‖ ≤ a * b * ‖X‖ := by
  calc
    ‖L * X * R‖ ≤ ‖L‖ * ‖X‖ * ‖R‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg R))
    _ ≤ a * ‖X‖ * b :=
      mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg X)) hR
        (norm_nonneg R) (mul_nonneg ((norm_nonneg L).trans hL) (norm_nonneg X))
    _ = _ := by ring

theorem representedScalarUpperCorner_hilbertSchmidt_bound (V : Matrix ι κ ℂ) :
    ‖representedScalarUpperCorner (G := G) V‖ ≤ Real.sqrt (frobeniusSq V) := by
  have h := (representedScalarMatrix_norm_le (G := G)
    (Matrix.fromBlocks (0 : Matrix ι ι ℂ) V (0 : Matrix κ ι ℂ) (0 : Matrix κ κ ℂ))).trans
      (matrix_opNorm_le_sqrt_frobeniusSq _)
  simpa only [frobeniusSq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero, zero_add, add_zero] using h

theorem representedScalarLowerCorner_hilbertSchmidt_bound (W : Matrix κ ι ℂ) :
    ‖representedScalarLowerCorner (G := G) W‖ ≤ Real.sqrt (frobeniusSq W) := by
  exact scalarHS_star_norm_bound (representedScalarUpperCorner (G := G) W.conjTranspose) _
    (by simpa only [frobeniusSq_conjTranspose] using
      representedScalarUpperCorner_hilbertSchmidt_bound (G := G) W.conjTranspose)

theorem representedScalarSandwich_hilbertSchmidt_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (X : matrixActionRange (G := G) (ι := ι)) :
    ‖representedScalarSandwich A B X‖ ≤
      Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) * ‖X‖ := by
  let U := representedScalarUpperCorner (G := G) B
  let L := representedScalarLowerCorner (G := G) A
  let D := representedBlockDiagonal X (0 : matrixActionRange (G := G) (ι := κ))
  have hU : ‖U‖ ≤ Real.sqrt (frobeniusSq B) :=
    representedScalarUpperCorner_hilbertSchmidt_bound (G := G) B
  have hL : ‖L‖ ≤ Real.sqrt (frobeniusSq A) :=
    representedScalarLowerCorner_hilbertSchmidt_bound (G := G) A
  have hD : ‖D‖ = ‖X‖ := by
    rw [representedBlockDiagonal_norm, norm_zero, max_eq_left (norm_nonneg X)]
  have hnorm : ‖L * D * U‖ = ‖representedScalarSandwich A B X‖ := by
    rw [representedScalarSandwich_corner_identity, representedBlockDiagonal_norm,
      norm_zero, max_eq_right (norm_nonneg _)]
  have h := scalarHS_product_norm_bound L D U _ _ hL hU
  rwa [hnorm, hD] at h

/-- A genuine continuous linear map between the represented operator algebras. -/
def representedScalarSandwichOperator (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    matrixActionRange (G := G) (ι := ι) →L[ℂ] matrixActionRange (G := G) (ι := κ) :=
  (representedScalarSandwichLinear (G := G) A B).mkContinuous
    (Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B))
    (representedScalarSandwich_hilbertSchmidt_bound (G := G) A B)

@[simp] theorem representedScalarSandwichOperator_apply
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwichOperator (G := G) A B X =
      representedScalarSandwich (G := G) A B X := rfl

end Parcet.GroupTrace
