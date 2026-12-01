import Parcet.Recovery.LocalSchurNorm

/-!
# Conjugation invariance of the concrete Schur bounds

Entrywise complex conjugation is an isometry of the actual finite S4
norm. It intertwines a Schur symbol with its conjugate, so both the
finite Schur operator norms and their exact amplified suprema agree.
The global finite-test admissible-bound sets also agree. These are the
symbol symmetries needed when passing to trace-adjoint multipliers.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

section Conjugation

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem rowGram_entrywiseConj (X : Matrix I J ℂ) (i j : I) :
    rowGram (fun u v => star (X u v)) i j = star (rowGram X i j) := by
  simp [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

theorem fourthMoment_entrywiseConj (X : Matrix I J ℂ) :
    fourthMoment (fun u v => star (X u v)) = fourthMoment X := by
  unfold fourthMoment
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rowGram_entrywiseConj]
  exact Complex.normSq_conj _

theorem schattenFour_entrywiseConj (X : Matrix I J ℂ) :
    schattenFour (fun u v => star (X u v)) = schattenFour X := by
  simp only [schattenFour, fourthMoment_entrywiseConj]

end Conjugation

section Schur

variable {G A : Type*} [Group G] [Fintype A]

omit [Fintype A] in
theorem finiteSectionSchur_conj (w : A → G) (a : G → ℂ) (X : Matrix A A ℂ) :
    finiteSectionSchur w (fun g => star (a g)) X =
      (fun i j => star (finiteSectionSchur w a (fun u v => star (X u v)) i j)) := by
  ext i j
  simp [finiteSectionSchur, mul_comm]

theorem schattenFour_finiteSectionSchur_conj
    (w : A → G) (a : G → ℂ) (X : Matrix A A ℂ) :
    schattenFour (finiteSectionSchur w (fun g => star (a g)) X) =
      schattenFour (finiteSectionSchur w a (fun u v => star (X u v))) := by
  rw [finiteSectionSchur_conj, schattenFour_entrywiseConj]

theorem finiteSectionSchurContinuous_conj_opNorm_le (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurContinuous w (fun g => star (a g))‖ ≤
      ‖finiteSectionSchurContinuous w a‖ := by
  apply (finiteSectionSchurContinuous_opNorm_le_iff _ _ (norm_nonneg _)).mpr
  intro X
  rw [schattenFour_finiteSectionSchur_conj]
  have h := (finiteSectionSchurContinuous_opNorm_le_iff w a (norm_nonneg _)).mp le_rfl
    (fun u v => star (X u v))
  simpa only [schattenFour_entrywiseConj] using h

theorem finiteSectionSchurContinuous_conj_opNorm (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurContinuous w (fun g => star (a g))‖ =
      ‖finiteSectionSchurContinuous w a‖ := by
  apply le_antisymm (finiteSectionSchurContinuous_conj_opNorm_le w a)
  simpa only [star_star] using
    finiteSectionSchurContinuous_conj_opNorm_le w (fun g => star (a g))

theorem localSchurAmplification_conj_opNorm
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖localSchurAmplification w (fun g => star (a g)) ι‖ =
      ‖localSchurAmplification w a ι‖ :=
  finiteSectionSchurContinuous_conj_opNorm _ a

theorem localSchurAmplifiedNorm_conj (w : A → G) (a : G → ℂ) :
    localSchurAmplifiedNorm w (fun g => star (a g)) = localSchurAmplifiedNorm w a := by
  simp only [localSchurAmplifiedNorm, localSchurNormValues,
    localSchurAmplification_conj_opNorm]

end Schur

section GlobalBounds

variable {G : Type*} [Group G]

theorem finiteSchurUpperBounds_conj_mem (a : G → ℂ) {D : ℝ}
    (hD : D ∈ finiteSchurUpperBounds a) :
    D ∈ finiteSchurUpperBounds (fun g => star (a g)) := by
  refine ⟨hD.1, ?_⟩
  intro n w X
  rw [schattenFour_finiteSectionSchur_conj]
  simpa only [schattenFour_entrywiseConj] using hD.2 n w (fun u v => star (X u v))

theorem finiteSchurUpperBounds_conj (a : G → ℂ) :
    finiteSchurUpperBounds (fun g => star (a g)) = finiteSchurUpperBounds a := by
  ext D
  constructor
  · intro hD
    simpa only [star_star] using finiteSchurUpperBounds_conj_mem (fun g => star (a g)) hD
  · exact finiteSchurUpperBounds_conj_mem a

theorem finiteSchurTestNorm_conj (a : G → ℂ) :
    finiteSchurTestNorm (fun g => star (a g)) = finiteSchurTestNorm a := by
  simp only [finiteSchurTestNorm, finiteSchurUpperBounds_conj]

end GlobalBounds

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem freeBallSchurAmplifiedNorm_conj (N : ℕ) (a : FreeGroup α → ℂ) :
    freeBallSchurAmplifiedNorm N (fun g => star (a g)) = freeBallSchurAmplifiedNorm N a :=
  localSchurAmplifiedNorm_conj _ a

omit [Fintype α] in
theorem freeBallSymbol_conj_support
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ∀ g, N < g.toWord.length → star (a g) = 0 := by
  intro g hg
  simp only [ha g hg, star_zero]

end FreeBall

end Parcet.Recovery
