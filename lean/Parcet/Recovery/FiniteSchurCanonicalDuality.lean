import Parcet.Recovery.FiniteSchurCanonicalNormingTransfer
import Parcet.Recovery.FiniteRuanDualNorming

/-!
# Exact Schur duality on the independent finite matrix spaces

The complete bidual norming theorem supplies the reverse inequality.
The trace forces the inverse symbol; full scalar transposition then
removes it at the Schatten operator-norm level. Every final equality
is unconditional and compares actual continuous linear maps.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq A]

theorem finiteSectionSchurSandwichContinuous_opNorm_le_fourThird_inverse
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSectionSchurSandwichContinuous w a (Fin n)‖ ≤
      ‖finiteSectionSchurFourThirdSandwich w (fun g => a g⁻¹) n‖ := by
  apply (finiteSectionSchurSandwichContinuous_opNorm_le_iff w a (Fin n)
    (norm_nonneg _)).mpr
  intro X
  exact finiteSectionSchur_sandwich_bound_of_complete_dual_norming
    (fun Z K hK hY =>
      finiteSchattenFourSandwich_norm_le_of_dual_amplifications Z K hK hY) w a X

/-- Complete dual norming proves the missing reverse bound at every matrix level. -/
theorem finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFour
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSectionSchurFourThirdSandwich w a n‖ =
      ‖localSchurAmplification w a (Fin n)‖ := by
  exact finiteSectionSchurFourThirdSandwich_opNorm_eq_of_complete_dual_norming
    (fun Z K hK hY =>
      finiteSchattenFourSandwich_norm_le_of_dual_amplifications Z K hK hY) w a

theorem finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFourThird
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSectionSchurFourThirdSandwich w a n‖ =
      ‖localSchurFourThirdAmplification w a (Fin n)‖ := by
  rw [finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFour,
    localSchurFourThirdAmplification_opNorm_eq]

theorem finiteFullDualMatrixSchur_opNorm_eq_schattenFourThird
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteFullDualMatrixSchur w a n‖ =
      ‖localSchurFourThirdAmplification w a (Fin n)‖ := by
  rw [finiteFullDualMatrixSchur_opNorm,
    finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFourThird]

theorem finiteSectionSchurFourThirdSandwich_opNorm_eq_calderon
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSectionSchurFourThirdSandwich w a n‖ =
      ‖finiteSchurCalderonAmplification w a n‖ := by
  rw [finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFour,
    finiteSchurCalderonAmplification_opNorm_eq_schattenFour]

theorem finiteFourThirdSchurCbNorm_eq_localSchurFourThirdAmplifiedNorm
    (w : A → G) (a : G → ℂ) :
    finiteFourThirdSchurCbNorm w a = localSchurFourThirdAmplifiedNorm w a := by
  unfold finiteFourThirdSchurCbNorm localSchurFourThirdAmplifiedNorm
  simp only [finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFourThird]

theorem finiteFullDualSchurCbNorm_eq_localSchurFourThirdAmplifiedNorm
    (w : A → G) (a : G → ℂ) :
    finiteFullDualSchurCbNorm w a = localSchurFourThirdAmplifiedNorm w a := by
  rw [finiteFullDualSchurCbNorm_eq,
    finiteFourThirdSchurCbNorm_eq_localSchurFourThirdAmplifiedNorm]

/-- Equality of the actual cb suprema on the independent quotient and its full dual. -/
theorem finiteFullDualSchurCbNorm_eq_calderon (w : A → G) (a : G → ℂ) :
    finiteFullDualSchurCbNorm w a = finiteSchurCalderonCbNorm w a := by
  rw [finiteFullDualSchurCbNorm_eq_localSchurFourThirdAmplifiedNorm,
    localSchurFourThirdAmplifiedNorm_eq, finiteSchurCalderonCbNorm_eq_localSchurAmplifiedNorm]

end Parcet.Recovery
