import Parcet.Recovery.PositiveBlockRelativeInterpolation
import Parcet.Recovery.ScalarBlockLiftStructure
import Parcet.Recovery.SchattenSandwichPositiveTests

/-!
# The actual Ruan direct-sum identity for the finite sandwich norm

The relative interpolation theorem is instantiated with the concrete
pinched eighth-root weights and their proved normalized Gram blocks.
This gives the maximum bound for arbitrary strictly positive scalar
tests. Positive Gram reduction and the proved S8/S4 regularization limit
then cover every scalar test. Consequently the finite sandwich family
satisfies the direct-sum axiom with no assumed interpolation, pinching,
factorization, or matrix-norm estimate in the hypotheses.

Identification with an independently constructed interpolation operator
space, and infinite or represented-level extensions, are separate claims.
-/

noncomputable section

namespace Parcet.Recovery

open scoped ComplexOrder

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [Fintype κ]

section PositiveWeights

variable [DecidableEq A] [DecidableEq ι] [DecidableEq κ]

/-- The concrete relative pinched weights contract S4 on a matrix-valued
block diagonal, at every finite base dimension. -/
theorem schattenFour_pinchedRelative_directSum_le
    {a b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFour (scalarBlockSandwich (pinchedLeftRelativeWeight ha.posSemidef)
        (pinchedRightRelativeWeight hb.posSemidef) (scalarBlockDirectSum X Y)) ≤
      schattenFour (scalarBlockDirectSum X Y) := by
  have hA₁ := scalarBlockLift_posDef (A := A) _ (pinchedEighthRootLeft_posDef ha)
  have hA₂ := scalarBlockLift_posDef (A := A) _ (pinchedEighthRootRight_posDef ha)
  have hB₁ := scalarBlockLift_posDef (A := A) _ (pinchedEighthRootLeft_posDef hb)
  have hB₂ := scalarBlockLift_posDef (A := A) _ (pinchedEighthRootRight_posDef hb)
  have hV₁ := liftedPinchedLeftFourthWeight_cols₁_gram (A := A) ha
  have hV₂ := liftedPinchedLeftFourthWeight_cols₂_gram (A := A) ha
  have hW₁ := liftedPinchedRightFourthWeight_rows₁_gram (A := A) hb
  have hW₂ := liftedPinchedRightFourthWeight_rows₂_gram (A := A) hb
  simp only [scalarBlockSumLift_pinchedEighthRoot] at hV₁ hV₂ hW₁ hW₂
  have h := positiveBlock_relative_schattenFour_le
    (scalarBlockSumLift_posDef (A := A) a ha) (scalarBlockSumLift_posDef (A := A) b hb)
    hA₁ hB₁ hA₂ hB₂ hV₁ hW₁ hV₂ hW₂ X Y
  calc
    _ = schattenFour (scalarBlockSumReindex
        (scalarBlockSandwich (pinchedLeftRelativeWeight ha.posSemidef)
          (pinchedRightRelativeWeight hb.posSemidef) (scalarBlockDirectSum X Y))) :=
      (scalarBlockSumReindex_schattenFour _).symm
    _ ≤ schattenFour (Matrix.fromBlocks X 0 0 Y) := by
      rw [scalarBlockSumReindex_sandwich, scalarBlockSumReindex_directSum,
        scalarBlockSumLift_pinchedLeftRelativeWeight ha,
        scalarBlockSumLift_pinchedRightRelativeWeight hb,
        scalarBlockSumLift_pinchedEighthRoot, scalarBlockSumLift_pinchedEighthRoot]
      simpa only [Matrix.mul_assoc] using h
    _ = schattenFour (scalarBlockDirectSum X Y) := by
      simpa only [scalarBlockSumReindex_directSum] using
        scalarBlockSumReindex_schattenFour (scalarBlockDirectSum X Y)

/-- The maximum estimate for arbitrary positive definite scalar weights,
including weights with nonzero off-diagonal blocks. -/
theorem schattenFour_directSum_posDef_weights_le
    {a b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFour (scalarBlockSandwich a b (scalarBlockDirectSum X Y)) ≤
      max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) *
        schattenEight a * schattenEight b := by
  have h := schattenFour_pinchedRelative_directSum_le ha hb
    (scalarBlockSandwich (pinchedEighthRootLeft ha.posSemidef)
      (pinchedEighthRootLeft hb.posSemidef) X)
    (scalarBlockSandwich (pinchedEighthRootRight ha.posSemidef)
      (pinchedEighthRootRight hb.posSemidef) Y)
  rw [pinchedRelativeSandwich_directSum ha hb X Y] at h
  calc
    _ ≤ schattenFour (scalarBlockDirectSum
        (scalarBlockSandwich (pinchedEighthRootLeft ha.posSemidef)
          (pinchedEighthRootLeft hb.posSemidef) X)
        (scalarBlockSandwich (pinchedEighthRootRight ha.posSemidef)
          (pinchedEighthRootRight hb.posSemidef) Y)) := h
    _ = schattenFour (scalarBlockSandwich (pinchedEighthRoot ha.posSemidef)
        (pinchedEighthRoot hb.posSemidef) (scalarBlockDirectSum X Y)) := by
      rw [pinchedEighthRoot, pinchedEighthRoot, scalarBlockSandwich_directSum_weights]
    _ ≤ _ := pinchedWeightedDirectSum_schattenFour_le ha.posSemidef hb.posSemidef X Y

end PositiveWeights

/-- The upper Ruan direct-sum inequality for the actual finite S8--S4
sandwich norm. No scalar test is restricted in the conclusion. -/
theorem schattenFourSandwichNorm_directSum_le_max
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm (scalarBlockDirectSum X Y) ≤
      max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) := by
  classical
  apply schattenFourSandwichNorm_le_of_posDef _ _
    ((schattenFourSandwichNorm_nonneg X).trans (le_max_left _ _))
  intro a b ha hb
  exact schattenFour_directSum_posDef_weights_le ha hb X Y

/-- The Ruan direct-sum axiom, proved for every pair of finite matrix
levels and every finite base, including all empty cases. -/
theorem schattenFourSandwichNorm_directSum_eq_max
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    schattenFourSandwichNorm (scalarBlockDirectSum X Y) =
      max (schattenFourSandwichNorm X) (schattenFourSandwichNorm Y) :=
  le_antisymm (schattenFourSandwichNorm_directSum_le_max X Y)
    (max_schattenFourSandwichNorm_le_directSum X Y)

end Parcet.Recovery
