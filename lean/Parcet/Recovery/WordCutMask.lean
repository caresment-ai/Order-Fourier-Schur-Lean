import Parcet.Recovery.WordSuffixFreeGroup
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The finite word-cut mask in Euclidean operator norm

Pinching onto the equal, non-root blocks of a finite partition is contractive
in the Euclidean operator norm.  The complementary mask therefore has norm
at most two.  The proof estimates the actual action on Euclidean vectors.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix Matrix.L2OpNorm

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Keep equal labelled blocks, with the `none` block excluded. -/
def partitionPinch (c : ι → Option β) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if c i = c j ∧ c i ≠ none then Z i j else 0

/-- The complement of the non-root block pinching. -/
def partitionCutMask (c : ι → Option β) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Z - partitionPinch c Z

private def partitionVector (c : ι → Option β) (b : β)
    (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (EuclideanSpace.equiv ι ℂ).symm fun i => if c i = some b then v i else 0

private def euclideanApply (Z : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ v)

omit [Fintype ι] [DecidableEq ι] [Fintype β] in
private theorem partitionVector_apply (c : ι → Option β) (b : β)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    partitionVector c b v i = if c i = some b then v i else 0 := rfl

omit [DecidableEq ι] in
private theorem partitionVector_energy_le (c : ι → Option β)
    (v : EuclideanSpace ℂ ι) :
    (∑ b, ‖partitionVector c b v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, partitionVector_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  cases h : c i with
  | none => simp [h]
  | some b => simp [h, apply_ite, eq_comm]

omit [DecidableEq ι] [Fintype β] in
private theorem partitionPinch_apply_none (c : ι → Option β)
    (Z : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) {i : ι} (hi : c i = none) :
    euclideanApply (partitionPinch c Z) v i = 0 := by
  simp [euclideanApply, Matrix.mulVec, dotProduct, partitionPinch, hi]

omit [DecidableEq ι] [Fintype β] in
private theorem partitionPinch_apply_some (c : ι → Option β)
    (Z : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) {i : ι} {b : β}
    (hi : c i = some b) :
    euclideanApply (partitionPinch c Z) v i =
      euclideanApply Z (partitionVector c b v) i := by
  change (∑ j, partitionPinch c Z i j * v j) =
    ∑ j, Z i j * partitionVector c b v j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : c j = some b
  · simp [partitionPinch, partitionVector_apply, hi, hj]
  · simp [partitionPinch, partitionVector_apply, hi, hj, Ne.symm hj]

omit [DecidableEq ι] in
private theorem partitionPinch_apply_energy (c : ι → Option β)
    (Z : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖euclideanApply (partitionPinch c Z) v‖ ^ 2 =
      ∑ b, ∑ i, if c i = some b then
        ‖euclideanApply Z (partitionVector c b v) i‖ ^ 2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases h : c i with
  | none => simp [h, partitionPinch_apply_none c Z v h]
  | some b => simp [h, partitionPinch_apply_some c Z v h, eq_comm]

private theorem partitionPinch_apply_sq_le (c : ι → Option β)
    (Z : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖euclideanApply (partitionPinch c Z) v‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖v‖ ^ 2 := by
  calc
    ‖euclideanApply (partitionPinch c Z) v‖ ^ 2 ≤
        ∑ b, ‖euclideanApply Z (partitionVector c b v)‖ ^ 2 := by
      rw [partitionPinch_apply_energy]
      apply Finset.sum_le_sum
      intro b _
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    _ ≤ ∑ b, ‖Z‖ ^ 2 * ‖partitionVector c b v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.l2_opNorm_mulVec Z (partitionVector c b v)) 2
    _ = ‖Z‖ ^ 2 * ∑ b, ‖partitionVector c b v‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ‖Z‖ ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (partitionVector_energy_le c v) (sq_nonneg _)

/-- Pinching away the root and the off-diagonal blocks is contractive. -/
theorem partitionPinch_opNorm_le (c : ι → Option β) (Z : Matrix ι ι ℂ) :
    ‖partitionPinch c Z‖ ≤ ‖Z‖ := by
  rw [Matrix.cstar_norm_def (partitionPinch c Z)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z)
  intro v
  change ‖euclideanApply (partitionPinch c Z) v‖ ≤ ‖Z‖ * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [mul_pow]
  exact partitionPinch_apply_sq_le c Z v

/-- The complementary mask has Euclidean operator norm bound two. -/
theorem partitionCutMask_opNorm_le (c : ι → Option β) (Z : Matrix ι ι ℂ) :
    ‖partitionCutMask c Z‖ ≤ 2 * ‖Z‖ := by
  calc
    ‖partitionCutMask c Z‖ ≤ ‖Z‖ + ‖partitionPinch c Z‖ := norm_sub_le _ _
    _ ≤ ‖Z‖ + ‖Z‖ := add_le_add_left (partitionPinch_opNorm_le c Z) _
    _ = 2 * ‖Z‖ := by ring

section FreeWords

variable {α : Type*} [DecidableEq α]

instance instDecidableWordCutNoCancellation (g h : FreeGroup α) :
    Decidable (WordCutNoCancellation g h) :=
  inferInstanceAs (Decidable
    ((g * h⁻¹).toWord.length = g.toWord.length + h.toWord.length))

/-- The empty word has label `none`; every other word has its final letter. -/
def wordLastLetter (g : FreeGroup α) : Option (α × Bool) := g.toWord.getLast?

omit [DecidableEq α] in
theorem suffixSeparated_iff_getLast? (u v : List α) :
    SuffixSeparated u v ↔ ¬(u.getLast? = v.getLast? ∧ u.getLast? ≠ none) := by
  constructor
  · intro hs h
    cases hu : u.getLast? with
    | none => exact h.2 hu
    | some a =>
      have hv : v.getLast? = some a := h.1.symm.trans hu
      obtain ⟨u', hu'⟩ := List.getLast?_eq_some_iff.mp hu
      obtain ⟨v', hv'⟩ := List.getLast?_eq_some_iff.mp hv
      exact hs a u' v' hu' hv'
  · intro h a u' v' hu hv
    apply h
    simp [hu, hv]

/-- Noncancellation excludes exactly pairs with the same non-root final letter. -/
theorem wordCutNoCancellation_iff_lastLetter (g h : FreeGroup α) :
    WordCutNoCancellation g h ↔
      ¬(wordLastLetter g = wordLastLetter h ∧ wordLastLetter g ≠ none) := by
  rw [wordCutNoCancellation_iff_suffixSeparated, suffixSeparated_iff_getLast?]
  rfl

/-- A matrix mask indexed by an arbitrary finite family of reduced free words. -/
def freeWordCutMask (word : ι → FreeGroup α) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  partitionCutMask (fun i => wordLastLetter (word i)) Z

omit [Fintype ι] [DecidableEq ι] in
theorem freeWordCutMask_apply (word : ι → FreeGroup α)
    (Z : Matrix ι ι ℂ) (i j : ι) :
    freeWordCutMask word Z i j =
      if WordCutNoCancellation (word i) (word j) then Z i j else 0 := by
  classical
  simp only [freeWordCutMask, partitionCutMask, Matrix.sub_apply, partitionPinch,
    wordCutNoCancellation_iff_lastLetter]
  by_cases h : wordLastLetter (word i) = wordLastLetter (word j) ∧
      wordLastLetter (word i) ≠ none
  · rw [if_pos h, if_neg (not_not_intro h), sub_self]
  · rw [if_neg h, if_pos h, sub_zero]

/-- The actual free-word cut mask has a bound independent of the index size. -/
theorem freeWordCutMask_opNorm_le [Fintype α] (word : ι → FreeGroup α)
    (Z : Matrix ι ι ℂ) : ‖freeWordCutMask word Z‖ ≤ 2 * ‖Z‖ :=
  partitionCutMask_opNorm_le (fun i => wordLastLetter (word i)) Z

/-- Amplification changes only the indices, so the same constant holds at every level. -/
theorem freeWordCutMask_amplification_opNorm_le [Fintype α]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (word : ι → FreeGroup α)
    (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    ‖freeWordCutMask (fun p : ι × κ => word p.1) Z‖ ≤ 2 * ‖Z‖ :=
  freeWordCutMask_opNorm_le (fun p : ι × κ => word p.1) Z

end FreeWords

end Parcet.Recovery
