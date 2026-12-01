import Parcet.Recovery.CanonicalSchurFourThirdMultiplier
import Parcet.Recovery.CanonicalSchurFourThirdDensity

/-! # Literal finite full-dual corners intertwine the global q Schur action -/

noncomputable section
namespace Parcet.Recovery

variable {I A G : Type*} [Group G] [Fintype A] [DecidableEq A]

theorem canonicalSchurFourThirdAmplification_finiteEmbedding (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (n : ℕ) (X : FiniteFourThirdSandwichSpace A n) :
    canonicalSchurFourThirdAmplification w a hne n
        (canonicalSchurFourThirdFiniteEmbedding e n X) =
      canonicalSchurFourThirdFiniteEmbedding e n
        (finiteSectionSchurFourThirdSandwich (fun i => w (e i)) a n X) := by
  apply (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).injective
  rw [canonicalSchurFourThirdAmplification_operator,
    canonicalSchurFourThirdFiniteEmbedding_operator, canonicalSchurFourThirdFiniteEmbedding_operator,
    operatorSchattenFourThirdSchur_matrixEmbedding, finiteSectionSchurFourThirdSandwich_matrix]
  rfl

/-- Every matrix of full scalar functionals has the same literal action in
    the independent finite dual and its isometric global corner. -/
theorem canonicalSchurFourThirdAmplification_fullDualEmbedding (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (n : ℕ) (Y : FiniteFullDualMatrixSpace A n) :
    canonicalSchurFourThirdAmplification w a hne n
        (canonicalSchurFourThirdFullDualEmbedding e n Y) =
      canonicalSchurFourThirdFullDualEmbedding e n
        (finiteFullDualMatrixSchur (fun i => w (e i)) a n Y) := by
  obtain ⟨X, rfl⟩ := (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).surjective Y
  rw [canonicalSchurFourThirdFullDualEmbedding_image, finiteFullDualMatrixSchur_equiv,
    canonicalSchurFourThirdFullDualEmbedding_image]
  exact canonicalSchurFourThirdAmplification_finiteEmbedding e w a hne n X

end Parcet.Recovery
