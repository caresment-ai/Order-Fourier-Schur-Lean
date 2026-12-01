import Parcet.Recovery.SchattenSandwichDirectSum
import Mathlib.Data.Matrix.Block

/-!
# The maximum bound for block-diagonal scalar weights

For a direct sum of matrix-valued inputs, every pair of block-diagonal
S8 weights satisfies the expected maximum estimate. The proof uses only
the exact fourth/eighth block moment identities and the scalar two-term
Cauchy inequality. Arbitrary weights with off-diagonal blocks are not
covered, so this file does not assert the remaining Ruan direct-sum axiom.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

section ScalarWeights

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rowGram_fromBlocks_zero (L : Matrix ι ι ℂ) (R : Matrix κ κ ℂ) :
    rowGram (Matrix.fromBlocks L 0 0 R) = Matrix.fromBlocks (rowGram L) 0 0 (rowGram R) := by
  ext i j
  cases i <;> cases j <;>
    simp [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks]

theorem frobeniusSq_fromBlocks_zero (L : Matrix ι ι ℂ) (R : Matrix κ κ ℂ) :
    frobeniusSq (Matrix.fromBlocks L 0 0 R) = frobeniusSq L + frobeniusSq R := by
  simp [frobeniusSq, Fintype.sum_sum_type, Matrix.fromBlocks]

theorem fourthMoment_fromBlocks_zero (L : Matrix ι ι ℂ) (R : Matrix κ κ ℂ) :
    fourthMoment (Matrix.fromBlocks L 0 0 R) = fourthMoment L + fourthMoment R := by
  rw [fourthMoment_eq_frobeniusSq, rowGram_fromBlocks_zero, frobeniusSq_fromBlocks_zero]
  rfl

theorem schattenEight_fromBlocks_zero_pow_eight (L : Matrix ι ι ℂ) (R : Matrix κ κ ℂ) :
    schattenEight (Matrix.fromBlocks L 0 0 R) ^ 8 = schattenEight L ^ 8 + schattenEight R ^ 8 := by
  simp only [schattenEight_pow_eight, rowGram_fromBlocks_zero, fourthMoment_fromBlocks_zero]

end ScalarWeights

section BlockInputs

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
theorem scalarBlockSandwich_directSum_weights
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ)
    (L₁ R₁ : Matrix ι ι ℂ) (L₂ R₂ : Matrix κ κ ℂ) :
    scalarBlockSandwich (Matrix.fromBlocks L₁ 0 0 L₂) (Matrix.fromBlocks R₁ 0 0 R₂)
        (scalarBlockDirectSum X Y) =
      scalarBlockDirectSum (scalarBlockSandwich L₁ R₁ X) (scalarBlockSandwich L₂ R₂ Y) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases i <;> cases j <;>
    simp [scalarBlockSandwich, scalarBlockDirectSum, Fintype.sum_sum_type, Matrix.fromBlocks]

private theorem block_weight_cauchy (a b c d : ℝ) :
    (a ^ 4 * b ^ 4 + c ^ 4 * d ^ 4) ^ 2 ≤ (a ^ 8 + c ^ 8) * (b ^ 8 + d ^ 8) := by
  nlinarith [sq_nonneg (a ^ 4 * d ^ 4 - c ^ 4 * b ^ 4)]

theorem schattenFour_directSum_block_weights_le
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ)
    (L₁ R₁ : Matrix ι ι ℂ) (L₂ R₂ : Matrix κ κ ℂ) :
    schattenFour (scalarBlockSandwich
        (Matrix.fromBlocks L₁ 0 0 L₂) (Matrix.fromBlocks R₁ 0 0 R₂)
        (scalarBlockDirectSum X Y)) ≤
      max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) *
        schattenEight (Matrix.fromBlocks L₁ 0 0 L₂) *
        schattenEight (Matrix.fromBlocks R₁ 0 0 R₂) := by
  let M := max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y)
  have hM : 0 ≤ M := (schattenFourSandwichNorm_nonneg X).trans (le_max_left _ _)
  have hX : schattenFour (scalarBlockSandwich L₁ R₁ X) ≤
      M * schattenEight L₁ * schattenEight R₁ := by
    exact (schattenFourSandwichNorm_bound X L₁ R₁).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (schattenEight_nonneg L₁))
        (schattenEight_nonneg R₁))
  have hY : schattenFour (scalarBlockSandwich L₂ R₂ Y) ≤
      M * schattenEight L₂ * schattenEight R₂ := by
    exact (schattenFourSandwichNorm_bound Y L₂ R₂).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (schattenEight_nonneg L₂))
        (schattenEight_nonneg R₂))
  have hfour : schattenFour (scalarBlockDirectSum
      (scalarBlockSandwich L₁ R₁ X) (scalarBlockSandwich L₂ R₂ Y)) ^ 4 ≤
      M ^ 4 * (schattenEight L₁ ^ 4 * schattenEight R₁ ^ 4 +
        schattenEight L₂ ^ 4 * schattenEight R₂ ^ 4) := by
    rw [schattenFour_scalarBlockDirectSum_pow_four]
    have hx := pow_le_pow_left₀ (schattenFour_nonneg _) hX 4
    have hy := pow_le_pow_left₀ (schattenFour_nonneg _) hY 4
    calc
      _ ≤ (M * schattenEight L₁ * schattenEight R₁) ^ 4 +
          (M * schattenEight L₂ * schattenEight R₂) ^ 4 := add_le_add hx hy
      _ = _ := by ring
  apply (pow_le_pow_iff_left₀ (schattenFour_nonneg _)
    (mul_nonneg (mul_nonneg hM (schattenEight_nonneg _)) (schattenEight_nonneg _))
    (by decide : (8 : ℕ) ≠ 0)).mp
  rw [scalarBlockSandwich_directSum_weights, mul_pow, mul_pow,
    schattenEight_fromBlocks_zero_pow_eight, schattenEight_fromBlocks_zero_pow_eight]
  have hfourSq := pow_le_pow_left₀ (pow_nonneg (schattenFour_nonneg _) 4) hfour 2
  have hCS := mul_le_mul_of_nonneg_left
    (block_weight_cauchy (schattenEight L₁) (schattenEight R₁)
      (schattenEight L₂) (schattenEight R₂)) (pow_nonneg hM 8)
  calc
    _ = (schattenFour (scalarBlockDirectSum
        (scalarBlockSandwich L₁ R₁ X) (scalarBlockSandwich L₂ R₂ Y)) ^ 4) ^ 2 := by ring
    _ ≤ (M ^ 4 * (schattenEight L₁ ^ 4 * schattenEight R₁ ^ 4 +
        schattenEight L₂ ^ 4 * schattenEight R₂ ^ 4)) ^ 2 := hfourSq
    _ = M ^ 8 * (schattenEight L₁ ^ 4 * schattenEight R₁ ^ 4 +
        schattenEight L₂ ^ 4 * schattenEight R₂ ^ 4) ^ 2 := by ring
    _ ≤ M ^ 8 * ((schattenEight L₁ ^ 8 + schattenEight L₂ ^ 8) *
        (schattenEight R₁ ^ 8 + schattenEight R₂ ^ 8)) := hCS
    _ = _ := by dsimp only [M]; ring

end BlockInputs

end Parcet.Recovery
