import Parcet.Recovery.FiniteSchurCanonicalPairing

/-!
# Transfer from complete dual norming to literal Schur estimates

This auxiliary implication separates the elementary Schur algebra from
the independent complete bidual norming theorem. The final duality module
supplies that theorem and discharges the explicit norming premise.
-/

noncomputable section
namespace Parcet.Recovery

open scoped Matrix.L2OpNorm

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq A] {n : ℕ}

/-- The inverse-symbol matrix-dual action bounds the primal action whenever
    the full matrix dual is norming. -/
theorem finiteSectionSchur_sandwich_bound_of_complete_dual_norming
    (hnorming : ∀ (Z : Matrix (A × Fin n) (A × Fin n) ℂ) (K : ℝ),
      0 ≤ K →
      (∀ Y : Matrix (A × Fin n) (A × Fin n) ℂ,
        ‖finiteL1EntryAmplification Y Z‖ ≤ K * finiteFourThirdSandwichNorm Y) →
      schattenFourSandwichNorm Z ≤ K)
    (w : A → G) (a : G → ℂ) (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    schattenFourSandwichNorm (finiteSectionSchur (fun u : A × Fin n => w u.1) a X) ≤
      ‖finiteSectionSchurFourThirdSandwich w (fun g => a g⁻¹) n‖ *
        schattenFourSandwichNorm X := by
  apply hnorming _ _ (mul_nonneg (norm_nonneg _) (schattenFourSandwichNorm_nonneg X))
  intro Y
  rw [finiteL1EntryAmplification_schur]
  let Y' := finiteSectionSchur (fun u : A × Fin n => w u.1) (fun g => a g⁻¹) Y
  have hY : finiteFourThirdSandwichNorm Y' ≤
      ‖finiteSectionSchurFourThirdSandwich w (fun g => a g⁻¹) n‖ *
        finiteFourThirdSandwichNorm Y := by
    have h := (finiteSectionSchurFourThirdSandwich w (fun g => a g⁻¹) n).le_opNorm
      ((finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n)).symm Y)
    exact h
  calc
    _ ≤ finiteFourThirdSandwichNorm Y' * schattenFourSandwichNorm X :=
      finiteEntryPairingAmplification_bound_of_fourThirds_tests Y' _
        (finiteFourThirdSandwichNorm_nonneg Y') (finiteFourThirdSandwichNorm_bound Y') X
    _ ≤ (‖finiteSectionSchurFourThirdSandwich w (fun g => a g⁻¹) n‖ *
          finiteFourThirdSandwichNorm Y) * schattenFourSandwichNorm X :=
      mul_le_mul_of_nonneg_right hY (schattenFourSandwichNorm_nonneg X)
    _ = _ := by ring

theorem finiteSectionSchurFourThirdSandwich_opNorm_eq_of_complete_dual_norming
    (hnorming : ∀ (Z : Matrix (A × Fin n) (A × Fin n) ℂ) (K : ℝ),
      0 ≤ K →
      (∀ Y : Matrix (A × Fin n) (A × Fin n) ℂ,
        ‖finiteL1EntryAmplification Y Z‖ ≤ K * finiteFourThirdSandwichNorm Y) →
      schattenFourSandwichNorm Z ≤ K)
    (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurFourThirdSandwich w a n‖ =
      ‖localSchurAmplification w a (Fin n)‖ := by
  apply le_antisymm
  · exact (finiteSectionSchurFourThirdSandwich_opNorm_le w a n).trans_eq
      (localSchurFourThirdAmplification_opNorm_eq w a (Fin n))
  · have h : ‖finiteSectionSchurSandwichContinuous w (fun g => a g⁻¹) (Fin n)‖ ≤
        ‖finiteSectionSchurFourThirdSandwich w a n‖ := by
      apply (finiteSectionSchurSandwichContinuous_opNorm_le_iff
        w (fun g => a g⁻¹) (Fin n) (norm_nonneg _)).mpr
      intro X
      simpa only [inv_inv] using
        finiteSectionSchur_sandwich_bound_of_complete_dual_norming hnorming
          w (fun g => a g⁻¹) X
    rw [finiteSectionSchurSandwichContinuous_opNorm_eq_schattenFour,
      localSchurAmplification_inverse_opNorm] at h
    exact h

end Parcet.Recovery
