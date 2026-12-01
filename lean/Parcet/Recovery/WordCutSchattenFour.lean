import Parcet.Recovery.WordGramFreeGroup
import Parcet.Recovery.SchattenFour

/-!
# The finite word-cut recovery estimate in the Schatten-four matrix norm

The polynomial side remains an explicit coefficient moment. Its identification
with an analytic group-von-Neumann L4 norm is not assumed in this file.
The matrix side uses the actual finite Schatten-four norm whose triangle
inequality and homogeneity are proved in SchattenFour.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {α ι κ : Type*} [DecidableEq α] [Fintype α]
variable [Fintype ι] [Fintype κ]

theorem freeWordPolynomialFourthMoment_nonneg (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    0 ≤ freeWordPolynomialFourthMoment N C :=
  Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _

/-- Actual finite fourth-moment recovery in norm form, with no recovery hypothesis. -/
theorem freeWordGram_schattenFour_recovery (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ)
    (hC : ∀ g, N < g.toWord.length → C g = 0) :
    Real.sqrt (Real.sqrt (freeWordPolynomialFourthMoment N C)) ≤
      Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFour (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
          WordCutNoCancellation C) := by
  calc
    Real.sqrt (Real.sqrt (freeWordPolynomialFourthMoment N C)) ≤
        Real.sqrt (Real.sqrt (((N + 1 : ℕ) : ℝ) *
          fourthMoment (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
            WordCutNoCancellation C))) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (freeWordGram_fourthMoment_bound N C hC))
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
      rfl

/-- The ordinary amplified Schur action on the finite ball, using group differences. -/
def freeWordBallSchur (N : ℕ) (a : FreeGroup α → ℂ)
    (Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × κ) ℂ) :
    Matrix (FreeWordBall α N × ι) (FreeWordBall α N × κ) ℂ :=
  fun u t => a (u.1.val * t.1.val⁻¹) * Z u t

omit [Fintype α] [Fintype ι] [Fintype κ] in
/-- The complete flattened intertwining identity, valid for arbitrary input coefficients. -/
theorem freeWordCutMatrix_intertwining (N : ℕ) (a : FreeGroup α → ℂ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation (fun g => a g • C g) =
      freeWordBallSchur N a
        (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
          WordCutNoCancellation C) := by
  classical
  ext u t
  simp only [wordGramCutMatrix, freeWordBallSchur,
    wordGramCutBlock_intertwining, Matrix.smul_apply, smul_eq_mul]

end Parcet.Recovery
