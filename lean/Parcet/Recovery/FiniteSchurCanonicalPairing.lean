import Parcet.Recovery.FiniteSchurCalderon
import Parcet.Recovery.FiniteFullDualMatrixSchur

/-!
# Literal opposite trace duality and inverse-symbol Schur symmetry

Only full scalar transposition occurs in the Schatten symmetry below.
The functional matrix coordinates retain their separate, explicitly
opposite convention in the amplification identity.
-/

noncomputable section
namespace Parcet.Recovery

open scoped Matrix.L2OpNorm

section Transpose
variable {I J : Type*} [Fintype I] [Fintype J]

theorem schattenFour_transpose (X : Matrix I J ℂ) :
    schattenFour X.transpose = schattenFour X := by
  have h := schattenFour_entrywiseConj X.conjTranspose
  simpa only [Matrix.conjTranspose_apply, star_star, Matrix.transpose_apply,
    schattenFour_conjTranspose] using h

end Transpose

variable {G A : Type*} [Group G] [Fintype A]

omit [Fintype A] in
theorem finiteSectionSchur_inverse_transpose (w : A → G) (a : G → ℂ)
    (X : Matrix A A ℂ) :
    finiteSectionSchur w (fun g => a g⁻¹) X =
      (finiteSectionSchur w a X.transpose).transpose := by
  ext i j
  simp only [finiteSectionSchur, Matrix.transpose_apply, mul_inv_rev, inv_inv]

theorem finiteSectionSchurContinuous_inverse_opNorm_le (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurContinuous w (fun g => a g⁻¹)‖ ≤
      ‖finiteSectionSchurContinuous w a‖ := by
  apply (finiteSectionSchurContinuous_opNorm_le_iff _ _ (norm_nonneg _)).mpr
  intro X
  rw [finiteSectionSchur_inverse_transpose, schattenFour_transpose]
  simpa only [schattenFour_transpose] using
    (finiteSectionSchurContinuous_opNorm_le_iff w a (norm_nonneg _)).mp le_rfl X.transpose

theorem finiteSectionSchurContinuous_inverse_opNorm (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurContinuous w (fun g => a g⁻¹)‖ =
      ‖finiteSectionSchurContinuous w a‖ := by
  apply le_antisymm (finiteSectionSchurContinuous_inverse_opNorm_le w a)
  simpa only [inv_inv] using
    finiteSectionSchurContinuous_inverse_opNorm_le w (fun g => a g⁻¹)

theorem localSchurAmplification_inverse_opNorm (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    ‖localSchurAmplification w (fun g => a g⁻¹) ι‖ =
      ‖localSchurAmplification w a ι‖ :=
  finiteSectionSchurContinuous_inverse_opNorm _ a

theorem finiteSectionSchurSandwichContinuous_inverse_opNorm
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖finiteSectionSchurSandwichContinuous w (fun g => a g⁻¹) ι‖ =
      ‖finiteSectionSchurSandwichContinuous w a ι‖ := by
  rw [finiteSectionSchurSandwichContinuous_opNorm_eq_schattenFour,
    finiteSectionSchurSandwichContinuous_opNorm_eq_schattenFour,
    localSchurAmplification_inverse_opNorm]

section Amplification
variable [DecidableEq A] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The inverse symbol is forced by the bilinear trace, entry by entry. -/
theorem finiteL1EntryAmplification_schur (w : A → G) (a : G → ℂ)
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ) :
    finiteL1EntryAmplification Y
        (finiteSectionSchur (fun u : A × κ => w u.1) a X) =
      finiteL1EntryAmplification
        (finiteSectionSchur (fun u : A × ι => w u.1) (fun g => a g⁻¹) Y) X := by
  ext u v
  simp only [finiteL1EntryAmplification_apply, finiteSectionSchur, mul_inv_rev, inv_inv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Amplification
end Parcet.Recovery
