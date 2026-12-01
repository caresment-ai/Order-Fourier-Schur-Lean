import Parcet.Recovery.FiniteCalderonIdentification
import Parcet.Recovery.LocalSchurSandwichEquality
import Parcet.Analysis.IsometricConjugation

/-!
# Schur multipliers on the independent finite Calderón quotient

The matrix-level map acts on the entire quotient, through the proved onto
identification.  Its value on every core matrix is the literal Schur product.
The equality of operator norms uses the marginal factorization theorem and
does not identify the matrix norm itself with the ordinary Schatten norm.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq A]

def finiteSchurCalderonAmplification (w : A → G) (a : G → ℂ) (n : ℕ) :
    finiteSchattenFourCalderonSpace A n →L[ℂ] finiteSchattenFourCalderonSpace A n :=
  isometricConjugate (finiteSchattenFourCalderonEquiv (A := A) n)
    (finiteSectionSchurSandwichContinuous w a (Fin n))

theorem finiteSchurCalderonAmplification_intertwining (w : A → G) (a : G → ℂ)
    (n : ℕ) (X : SchattenFourSandwichSpace A (Fin n)) :
    finiteSchurCalderonAmplification w a n (finiteSchattenFourCalderonEquiv (A := A) n X) =
      finiteSchattenFourCalderonEquiv (A := A) n
        (finiteSectionSchurSandwichContinuous w a (Fin n) X) := by
  exact isometricConjugate_apply_image (finiteSchattenFourCalderonEquiv (A := A) n)
    (finiteSectionSchurSandwichContinuous w a (Fin n)) X

theorem finiteSchurCalderonAmplification_core (w : A → G) (a : G → ℂ)
    (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    finiteSchurCalderonAmplification w a n
        (calderonCore (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ) X) =
      calderonCore (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)
        (finiteSectionSchur (fun u : A × Fin n => w u.1) a X) := by
  have h := finiteSchurCalderonAmplification_intertwining w a n
    ((schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm X)
  simpa only [finiteSchattenFourCalderonEquiv_apply, LinearEquiv.apply_symm_apply,
    finiteSectionSchurSandwichContinuous_matrix] using h

theorem finiteSchurCalderonAmplification_opNorm_eq_sandwich
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSchurCalderonAmplification w a n‖ =
      ‖finiteSectionSchurSandwichContinuous w a (Fin n)‖ :=
  isometricConjugate_norm (finiteSchattenFourCalderonEquiv (A := A) n)
    (finiteSectionSchurSandwichContinuous w a (Fin n))

/-- Equality of the operator norms, with the matrix spaces still distinct. -/
theorem finiteSchurCalderonAmplification_opNorm_eq_schattenFour
    (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSchurCalderonAmplification w a n‖ = ‖localSchurAmplification w a (Fin n)‖ := by
  rw [finiteSchurCalderonAmplification_opNorm_eq_sandwich,
    finiteSectionSchurSandwichContinuous_opNorm_eq_schattenFour]

/-- The supremum of actual multiplier norms on independent Calderón quotients. -/
def finiteSchurCalderonCbNorm (w : A → G) (a : G → ℂ) : ℝ :=
  sSup (Set.range (fun n : ℕ => ‖finiteSchurCalderonAmplification w a n‖))

theorem finiteSchurCalderonCbNorm_eq_localSchurAmplifiedNorm (w : A → G) (a : G → ℂ) :
    finiteSchurCalderonCbNorm w a = localSchurAmplifiedNorm w a := by
  unfold finiteSchurCalderonCbNorm localSchurAmplifiedNorm localSchurNormValues
  simp only [finiteSchurCalderonAmplification_opNorm_eq_schattenFour]

end Parcet.Recovery
