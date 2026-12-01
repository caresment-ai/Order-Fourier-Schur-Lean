import Parcet.Recovery.SchattenEightThirdBasic
import Parcet.Recovery.SchattenFourThirdNormComparison
import Parcet.Recovery.SchattenOperatorComparison

/-!
# The actual eight-thirds weight dominates the operator norm

The S4/3 versus S4 comparison on the column Gram gives S8/3 versus S8.
The existing S8 operator-norm comparison then applies, including
rectangular matrices and empty indices.
-/

noncomputable section
namespace Parcet.Recovery

open scoped Matrix.L2OpNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem schattenEight_le_schattenEightThird (X : Matrix ι κ ℂ) :
    schattenEight X ≤ schattenEightThird X := by
  calc
    schattenEight X = schattenEight X.conjTranspose := (schattenEight_conjTranspose X).symm
    _ = Real.sqrt (schattenFour (X.conjTranspose * X)) := by
      simp only [schattenEight, rowGram, Matrix.conjTranspose_conjTranspose]
    _ ≤ schattenEightThird X :=
      Real.sqrt_le_sqrt (schattenFour_le_schattenFourThird (X.conjTranspose * X))

theorem matrix_opNorm_le_schattenEightThird (X : Matrix ι κ ℂ) :
    ‖X‖ ≤ schattenEightThird X :=
  (matrix_opNorm_le_schattenEight X).trans (schattenEight_le_schattenEightThird X)

end Parcet.Recovery
