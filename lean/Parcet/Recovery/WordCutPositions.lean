import Parcet.Recovery.WordGramFreeGroup
import Parcet.Recovery.WordCutComparison

/-!
# Exact cut multiplicities on free-group words

The cancellation-free pairs representing a group element are in bijection
with the admissible positions in its actual reduced word. The inverse splits
that word using `take` and `drop`; the second component is inverted to match
the convention `u * v⁻¹`. This identifies the exact triangular multiplicity,
including the identity element and words outside the doubled ball.
-/

noncomputable section

namespace Parcet.Recovery

attribute [local instance] Classical.propDecidable

variable {α : Type*} [DecidableEq α]

/-- Both pieces of a reduced word keep their full lengths in the free group. -/
theorem freeWordCut_take_drop_lengths (z : FreeGroup α) (j : ℕ)
    (hj : j ≤ z.toWord.length) :
    (FreeGroup.mk (z.toWord.take j)).toWord.length = j ∧
      (FreeGroup.mk (z.toWord.drop j)).toWord.length = z.toWord.length - j := by
  have hsplit : FreeGroup.mk (z.toWord.take j) *
      FreeGroup.mk (z.toWord.drop j) = z := by
    rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
  have htake := FreeGroup.norm_mk_le (L₁ := z.toWord.take j)
  have hdrop := FreeGroup.norm_mk_le (L₁ := z.toWord.drop j)
  have hmul := FreeGroup.norm_mul_le
    (FreeGroup.mk (z.toWord.take j)) (FreeGroup.mk (z.toWord.drop j))
  rw [hsplit] at hmul
  simp only [FreeGroup.norm, List.length_take, Nat.min_eq_left hj] at htake
  simp only [FreeGroup.norm, List.length_drop] at hdrop
  simp only [FreeGroup.norm] at hmul
  omega

/-- The length of the first residual word is an admissible cut position. -/
def freeWordCutAdmissiblePosition (N : ℕ) (z : FreeGroup α)
    (p : FreeWordCutFiber (α := α) N z) :
    {j : ℕ // j ∈ wordCutIndices N z.toWord.length} := by
  refine ⟨p.val.1.val.toWord.length, ?_⟩
  apply (mem_wordCutIndices N z.toWord.length _).mpr
  have hq := p.property.1
  unfold WordCutNoCancellation at hq
  rw [p.property.2] at hq
  have hu := p.val.1.property
  have hv := p.val.2.property
  omega

theorem freeWordCutAdmissiblePosition_injective (N : ℕ) (z : FreeGroup α) :
    Function.Injective (freeWordCutAdmissiblePosition (α := α) N z) := by
  intro p q h
  apply freeWordCutFiberPosition_injective N z
  apply Fin.ext
  exact congrArg Subtype.val h

/-- Split the reduced word at an admissible position to construct its residual pair. -/
def freeWordCutPairOfPosition (N : ℕ) (z : FreeGroup α)
    (j : {j : ℕ // j ∈ wordCutIndices N z.toWord.length}) :
    FreeWordCutFiber (α := α) N z := by
  have hj := (mem_wordCutIndices N z.toWord.length j.val).mp j.property
  have hl := freeWordCut_take_drop_lengths z j.val hj.1
  have hinv : ((FreeGroup.mk (z.toWord.drop j.val))⁻¹).toWord.length =
      z.toWord.length - j.val := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hl.2
  have hsplit : FreeGroup.mk (z.toWord.take j.val) *
      ((FreeGroup.mk (z.toWord.drop j.val))⁻¹)⁻¹ = z := by
    rw [inv_inv, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
  refine ⟨(⟨FreeGroup.mk (z.toWord.take j.val), hl.1.le.trans hj.2.1⟩,
      ⟨(FreeGroup.mk (z.toWord.drop j.val))⁻¹, hinv.le.trans hj.2.2⟩), ?_, hsplit⟩
  change (FreeGroup.mk (z.toWord.take j.val) *
      ((FreeGroup.mk (z.toWord.drop j.val))⁻¹)⁻¹).toWord.length =
    (FreeGroup.mk (z.toWord.take j.val)).toWord.length +
      ((FreeGroup.mk (z.toWord.drop j.val))⁻¹).toWord.length
  rw [hsplit, hl.1, hinv]
  omega

@[simp] theorem freeWordCutAdmissiblePosition_pairOfPosition (N : ℕ) (z : FreeGroup α)
    (j : {j : ℕ // j ∈ wordCutIndices N z.toWord.length}) :
    freeWordCutAdmissiblePosition N z (freeWordCutPairOfPosition N z j) = j := by
  apply Subtype.ext
  change (FreeGroup.mk (z.toWord.take j.val)).toWord.length = j.val
  exact (freeWordCut_take_drop_lengths z j.val
    ((mem_wordCutIndices N z.toWord.length j.val).mp j.property).1).1

/-- Actual cancellation-free word pairs are exactly the admissible word positions. -/
def freeWordCutPositionEquiv (N : ℕ) (z : FreeGroup α) :
    FreeWordCutFiber (α := α) N z ≃
      {j : ℕ // j ∈ wordCutIndices N z.toWord.length} where
  toFun := freeWordCutAdmissiblePosition N z
  invFun := freeWordCutPairOfPosition N z
  left_inv p := freeWordCutAdmissiblePosition_injective N z
    (freeWordCutAdmissiblePosition_pairOfPosition N z
      (freeWordCutAdmissiblePosition N z p))
  right_inv := freeWordCutAdmissiblePosition_pairOfPosition N z

variable [Fintype α]

/-- The exact cardinality of a free-word cut fiber is its triangular multiplicity. -/
theorem freeWordCutFiber_card_eq (N : ℕ) (z : FreeGroup α) :
    Fintype.card (FreeWordCutFiber (α := α) N z) =
      wordCutMultiplicity N z.toWord.length := by
  calc
    Fintype.card (FreeWordCutFiber (α := α) N z) =
        Fintype.card {j : ℕ // j ∈ wordCutIndices N z.toWord.length} :=
      Fintype.card_congr (freeWordCutPositionEquiv N z)
    _ = (wordCutIndices N z.toWord.length).card := Fintype.card_coe _
    _ = wordCutMultiplicity N z.toWord.length := wordCutIndices_card _ _

/-- Exact multiplicity in the finset form used by the Hilbert energy identity. -/
theorem freeWordCutPairs_fiber_card_eq (N : ℕ) (z : FreeWordBall α (2 * N)) :
    ((freeWordCutPairs (α := α) N).filter
      (fun p => freeWordPairDifference N p = z)).card =
      wordCutMultiplicity N z.val.toWord.length := by
  classical
  let s := (freeWordCutPairs (α := α) N).filter
    (fun p => freeWordPairDifference N p = z)
  let e : s ≃ FreeWordCutFiber (α := α) N z.val :=
    Equiv.subtypeEquivRight fun p => by
      simp only [s, freeWordCutPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, freeWordPairDifference_eq_iff]
  have hcard : s.card = Fintype.card (FreeWordCutFiber (α := α) N z.val) := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  exact hcard.trans (freeWordCutFiber_card_eq N z.val)

/-- The root word has exactly one admissible pair, including when N is zero. -/
theorem freeWordCutFiber_card_one (N : ℕ) :
    Fintype.card (FreeWordCutFiber (α := α) N 1) = 1 := by
  rw [freeWordCutFiber_card_eq]
  simpa only [FreeGroup.toWord_one, List.length_nil] using wordCutMultiplicity_at_zero N

/-- Words outside B_(2N) have no cancellation-free pair from B_N. -/
theorem freeWordCutFiber_card_outside (N : ℕ) (z : FreeGroup α)
    (hz : 2 * N < z.toWord.length) :
    Fintype.card (FreeWordCutFiber (α := α) N z) = 0 := by
  rw [freeWordCutFiber_card_eq]
  exact wordCutMultiplicity_outside hz

end Parcet.Recovery
