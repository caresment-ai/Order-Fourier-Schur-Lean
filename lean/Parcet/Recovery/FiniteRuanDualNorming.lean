import Parcet.Recovery.FiniteRuanStateDomination
import Parcet.Recovery.FiniteRuanNormingLimit

/-!
# Complete finite dual norming with the independent norms

A Hahn--Banach norming functional is dominated by two constructed matrix
states. Positive regularization turns its literal trace density into an
actual contractive matrix of full scalar dual functionals. Removing the
regularization recovers the original matrix norm, with constant one.

The proof uses the established Ruan inequalities and the independently
proved full-dual amplification formula. It assumes neither complete
bidual norming nor a Schur norm equality. The empty matrix level is included.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Tests by all actual full-dual matrices recover the entire p=4 matrix norm. -/
theorem finiteSchattenFourSandwich_norm_le_of_dual_amplifications
    {n : ℕ} (X : Matrix (A × Fin n) (A × Fin n) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (htest : ∀ Y : Matrix (A × Fin n) (A × Fin n) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤ K * finiteFourThirdSandwichNorm Y) :
    schattenFourSandwichNorm X ≤ K := by
  by_cases hn : n = 0
  · subst n
    have hX : X = 0 := Subsingleton.elim _ _
    simpa only [hX, schattenFourSandwichNorm_zero] using hK
  obtain ⟨F, hF, hFx⟩ := exists_dual_vector'' ℂ
    ((schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm X)
  obtain ⟨P, Q, hP, hQ, htrP, htrQ, hdom⟩ :=
    finiteRuan_exists_states n (Nat.pos_of_ne_zero hn) F hF
  have hf := finiteRuan_dualTest_bound_of_stateDomination F P Q hP hQ htrP htrQ
    (fun a b Z => hdom (Fin n) a b Z) X K hK htest
  rw [hFx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hf
  exact hf

end Parcet.Recovery
