import Parcet.Recovery.GeneratorMoments
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite matrix infrastructure for word-cut reconstruction

The matrix definitions in this file use actual group differences and actual
complex matrix products. The reindexing theorem requires bijectivity of the
assembly of admissible cut triples. The free-group instance of that structural
fact is proved separately from the longest-common-suffix construction; it is
not replaced here by the desired Gram identity as an assumption.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

attribute [local instance] Classical.propDecidable

section FreeBall

variable (α : Type*) [DecidableEq α]

/-- The actual reduced-word ball, including its center. -/
abbrev FreeWordBall (N : ℕ) :=
  {g : FreeGroup α // g.toWord.length ≤ N}

/-- A bounded word is encoded by its length and its vector of letters. -/
def freeWordBallCode (N : ℕ) (g : FreeWordBall α N) :
    Σ d : Fin (N + 1), List.Vector (α × Bool) d.val :=
  ⟨⟨g.val.toWord.length, Nat.lt_succ_of_le g.property⟩, ⟨g.val.toWord, rfl⟩⟩

theorem freeWordBallCode_injective (N : ℕ) :
    Function.Injective (freeWordBallCode α N) := by
  intro g h heq
  apply Subtype.ext
  apply FreeGroup.toWord_injective
  exact congrArg (fun p : Σ d : Fin (N + 1), List.Vector (α × Bool) d.val =>
    p.2.toList) heq

instance freeWordBallFintype [Fintype α] (N : ℕ) : Fintype (FreeWordBall α N) :=
  Fintype.ofInjective (freeWordBallCode α N) (freeWordBallCode_injective α N)

end FreeBall

/-- Coordinates for a cut triple: the residual pair and the inverse suffix. -/
abbrev WordGramTripleIndex {G : Type*} (P : G → Prop) :=
  (({g : G // P g} × {g : G // P g}) × {g : G // P g})

section GroupMatrices

variable {G ι κ : Type*} [Group G]
variable (P : G → Prop) [Fintype {g : G // P g}]
variable (q : G → G → Prop)
variable [Fintype ι] [Fintype κ]

/-- A block of the masked coefficient matrix. -/
def wordGramCutBlock (C : G → Matrix ι κ ℂ)
    (u t : {g : G // P g}) : Matrix ι κ ℂ := by
  classical
  exact if q u.val t.val then C (u.val * t.val⁻¹) else 0

/-- Flattening the block coefficient matrix into an ordinary complex matrix. -/
def wordGramCutMatrix (C : G → Matrix ι κ ℂ) :
    Matrix ({g : G // P g} × ι) ({g : G // P g} × κ) ℂ :=
  fun u t => wordGramCutBlock P q C u.1 t.1 u.2 t.2

/-- A block of the ordinary row Gram matrix, written as a finite block sum. -/
def wordGramBlock (C : G → Matrix ι κ ℂ)
    (u v : {g : G // P g}) : Matrix ι ι ℂ :=
  ∑ t, wordGramCutBlock P q C u t * (wordGramCutBlock P q C v t).conjTranspose

omit [Fintype ι] in
theorem wordGramBlock_eq_rowGram (C : G → Matrix ι κ ℂ)
    (u v : {g : G // P g}) :
    wordGramBlock P q C u v =
      fun i j => rowGram (wordGramCutMatrix P q C) (u, i) (v, j) := by
  classical
  ext i j
  simp only [wordGramBlock, wordGramCutMatrix, rowGram, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

/-- The blockwise energy is exactly the fourth moment of the flattened cut matrix. -/
theorem wordGramBlock_energy_eq_fourthMoment (C : G → Matrix ι κ ℂ) :
    (∑ u : {g : G // P g}, ∑ v : {g : G // P g},
      frobeniusSq (wordGramBlock P q C u v)) =
        fourthMoment (wordGramCutMatrix P q C) := by
  classical
  simp only [frobeniusSq, wordGramBlock_eq_rowGram, fourthMoment,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

/-- A coefficient of the product of a supported polynomial with its adjoint. -/
def wordGramCoefficient (C : G → Matrix ι κ ℂ) (z : G) : Matrix ι ι ℂ := by
  classical
  exact ∑ g : {g : G // P g}, ∑ h : {g : G // P g},
    if g.val * h.val⁻¹ = z then C g.val * (C h.val).conjTranspose else 0

/-- The proposed coefficient recovered from all cancellation-free residual pairs. -/
def wordGramRecoveredCoefficient (C : G → Matrix ι κ ℂ) (z : G) : Matrix ι ι ℂ := by
  classical
  exact ∑ u : {g : G // P g}, ∑ v : {g : G // P g},
    if q u.val v.val ∧ u.val * v.val⁻¹ = z then wordGramBlock P q C u v else 0

/-- Conditions for a cut triple whose two assembled words lie in the support set. -/
def wordGramTripleAdmissible (c : WordGramTripleIndex P) : Prop :=
  q c.1.1.val c.1.2.val ∧ q c.1.1.val c.2.val ∧ q c.1.2.val c.2.val ∧
    P (c.1.1.val * c.2.val⁻¹) ∧ P (c.1.2.val * c.2.val⁻¹)

abbrev WordGramAdmissibleTriple :=
  {c : WordGramTripleIndex P // wordGramTripleAdmissible P q c}

instance wordGramAdmissibleTripleFintype : Fintype (WordGramAdmissibleTriple P q) := by
  classical
  unfold WordGramAdmissibleTriple
  infer_instance

/-- Reassemble the original supported pair from its residuals and inverse suffix. -/
def wordGramAssemble (c : WordGramAdmissibleTriple P q) :
    {g : G // P g} × {g : G // P g} :=
  (⟨c.val.1.1.val * c.val.2.val⁻¹, c.property.2.2.2.1⟩,
    ⟨c.val.1.2.val * c.val.2.val⁻¹, c.property.2.2.2.2⟩)

theorem wordGram_difference_cancel (u v t : G) :
    (u * t⁻¹) * (v * t⁻¹)⁻¹ = u * v⁻¹ := by
  simp [mul_assoc]

/-- The summand attached to an unbounded residual triple at a fixed group frequency. -/
def wordGramTripleTerm (C : G → Matrix ι κ ℂ) (z : G)
    (c : WordGramTripleIndex P) : Matrix ι ι ℂ := by
  classical
  exact if c.1.1.val * c.1.2.val⁻¹ = z then
    C (c.1.1.val * c.2.val⁻¹) * (C (c.1.2.val * c.2.val⁻¹)).conjTranspose else 0

omit [Fintype {g : G // P g}] [Fintype ι] in
/-- Support zeros justify discarding assembled words outside the chosen finite support set. -/
theorem wordGramTripleTerm_admissible (C : G → Matrix ι κ ℂ)
    (hC : ∀ g, ¬ P g → C g = 0) (z : G) (c : WordGramTripleIndex P) :
    (if wordGramTripleAdmissible P q c then wordGramTripleTerm P C z c else 0) =
      if q c.1.1.val c.1.2.val ∧ c.1.1.val * c.1.2.val⁻¹ = z then
        wordGramCutBlock P q C c.1.1 c.2 *
          (wordGramCutBlock P q C c.1.2 c.2).conjTranspose else 0 := by
  classical
  by_cases huv : q c.1.1.val c.1.2.val <;>
    by_cases hut : q c.1.1.val c.2.val <;>
    by_cases hvt : q c.1.2.val c.2.val <;>
    by_cases hp : P (c.1.1.val * c.2.val⁻¹) <;>
    by_cases hr : P (c.1.2.val * c.2.val⁻¹) <;>
    simp [wordGramTripleAdmissible, wordGramTripleTerm, wordGramCutBlock,
      huv, hut, hvt, hp, hr, hC]

omit [Fintype ι] in
/-- Exact noncommutative Gram recovery from bijective assembly of cut triples.
The structural bijectivity hypothesis is instantiated by the free-group suffix
construction in the group-specific module. No equality of coefficients is assumed. -/
theorem wordGram_reconstruction_of_bijective
    (hbij : Function.Bijective (wordGramAssemble P q))
    (C : G → Matrix ι κ ℂ) (hC : ∀ g, ¬ P g → C g = 0) (z : G) :
    wordGramCoefficient P C z = wordGramRecoveredCoefficient P q C z := by
  classical
  let f : ({g : G // P g} × {g : G // P g}) → Matrix ι ι ℂ := fun p =>
    if p.1.val * p.2.val⁻¹ = z then C p.1.val * (C p.2.val).conjTranspose else 0
  calc
    wordGramCoefficient P C z = ∑ p, f p := by
      simp only [wordGramCoefficient, f, Fintype.sum_prod_type]
    _ = ∑ c : WordGramAdmissibleTriple P q, wordGramTripleTerm P C z c.val := by
      symm
      apply Fintype.sum_bijective (wordGramAssemble P q) hbij
      intro c
      simp only [f, wordGramAssemble, wordGramTripleTerm, wordGram_difference_cancel]
    _ = ∑ c : WordGramTripleIndex P,
        if wordGramTripleAdmissible P q c then wordGramTripleTerm P C z c else 0 := by
      rw [← Finset.sum_subtype
        (Finset.univ.filter (wordGramTripleAdmissible P q))
        (by simp) (wordGramTripleTerm P C z)]
      exact Finset.sum_filter _ _
    _ = ∑ c : WordGramTripleIndex P,
        if q c.1.1.val c.1.2.val ∧ c.1.1.val * c.1.2.val⁻¹ = z then
          wordGramCutBlock P q C c.1.1 c.2 *
            (wordGramCutBlock P q C c.1.2 c.2).conjTranspose else 0 := by
      exact Finset.sum_congr rfl fun c _ => wordGramTripleTerm_admissible P q C hC z c
    _ = wordGramRecoveredCoefficient P q C z := by
      simp only [Fintype.sum_prod_type, wordGramRecoveredCoefficient, wordGramBlock,
        Finset.ite_sum_zero]

omit [Fintype {g : G // P g}] [Fintype ι] [Fintype κ] in
/-- Multiplication of Fourier coefficients intertwines with the actual block Schur action. -/
theorem wordGramCutBlock_intertwining (C : G → Matrix ι κ ℂ) (a : G → ℂ)
    (u t : {g : G // P g}) :
    wordGramCutBlock P q (fun g => a g • C g) u t =
      a (u.val * t.val⁻¹) • wordGramCutBlock P q C u t := by
  classical
  by_cases h : q u.val t.val <;> simp [wordGramCutBlock, h]

end GroupMatrices

end Parcet.Recovery
