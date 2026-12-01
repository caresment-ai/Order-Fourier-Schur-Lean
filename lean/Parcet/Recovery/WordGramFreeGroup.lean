import Parcet.Recovery.WordGramMatrix
import Parcet.Recovery.WordSuffixFreeGroup
import Parcet.Recovery.WordCutComparison

/-!
# Word-cut Gram reconstruction on actual free-group balls

The structural bijectivity required by WordGramMatrix is proved here for the
actual reduced-word ball, using the maximal-common-suffix equivalence. The
cardinality of a cut fiber is bounded by an explicit injection into cut
positions. The matrix coefficients remain arbitrary and need not commute.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {α ι κ : Type*} [DecidableEq α] [Fintype α]

/-- The finite supported triples in the actual ball, with all three cut conditions. -/
abbrev FreeWordGramTriple (N : ℕ) :=
  WordGramAdmissibleTriple (fun g : FreeGroup α => g.toWord.length ≤ N)
    WordCutNoCancellation

def freeWordGramTripleToGlobal (N : ℕ) (c : FreeWordGramTriple (α := α) N) :
    WordCutTriple α :=
  ⟨((c.val.1.1.val, c.val.1.2.val), c.val.2.val),
    c.property.1, c.property.2.1, c.property.2.2.1⟩

omit [Fintype α] in
theorem freeWordGramTripleToGlobal_injective (N : ℕ) :
    Function.Injective (freeWordGramTripleToGlobal (α := α) N) := by
  intro c d h
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p : WordCutTriple α => p.val.1.1) h
    · apply Subtype.ext
      exact congrArg (fun p : WordCutTriple α => p.val.1.2) h
  · apply Subtype.ext
    exact congrArg (fun p : WordCutTriple α => p.val.2) h

omit [Fintype α] in
/-- Restriction of the proved suffix assembly to the actual finite ball. -/
theorem freeWordGramAssemble_bijective (N : ℕ) :
    Function.Bijective (wordGramAssemble
      (fun g : FreeGroup α => g.toWord.length ≤ N) WordCutNoCancellation) := by
  constructor
  · intro c d h
    apply freeWordGramTripleToGlobal_injective N
    apply wordCutTripleAssemble_bijective.1
    change
      ((wordGramAssemble _ WordCutNoCancellation c).1.val,
        (wordGramAssemble _ WordCutNoCancellation c).2.val) =
      ((wordGramAssemble _ WordCutNoCancellation d).1.val,
        (wordGramAssemble _ WordCutNoCancellation d).2.val)
    rw [h]
  · rintro ⟨g, h⟩
    let c := wordSuffixPairEquiv (g.val, h.val)
    have hleft : c.val.1.1 * c.val.2⁻¹ = g.val := wordSuffixPairEquiv_left _ _
    have hright : c.val.1.2 * c.val.2⁻¹ = h.val := wordSuffixPairEquiv_right _ _
    have hl := wordSuffixPairEquiv_lengths g.val h.val
    let u : FreeWordBall α N := ⟨c.val.1.1, hl.1.trans g.property⟩
    let v : FreeWordBall α N := ⟨c.val.1.2, hl.2.1.trans h.property⟩
    let t : FreeWordBall α N := ⟨c.val.2, hl.2.2.1.trans g.property⟩
    have hadm : wordGramTripleAdmissible
        (fun x : FreeGroup α => x.toWord.length ≤ N) WordCutNoCancellation ((u, v), t) := by
      refine ⟨c.property.1, c.property.2.1, c.property.2.2, ?_, ?_⟩
      · change (c.val.1.1 * c.val.2⁻¹).toWord.length ≤ N
        rw [hleft]
        exact g.property
      · change (c.val.1.2 * c.val.2⁻¹).toWord.length ≤ N
        rw [hright]
        exact h.property
    refine ⟨⟨((u, v), t), hadm⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact hleft
    · apply Subtype.ext
      exact hright

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- D025's exact Gram coefficient identity, with the actual free-group predicates. -/
theorem freeWordGram_reconstruction (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ)
    (hC : ∀ g, N < g.toWord.length → C g = 0) (z : FreeGroup α) :
    wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z =
      wordGramRecoveredCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N)
        WordCutNoCancellation C z := by
  apply wordGram_reconstruction_of_bijective _ _ (freeWordGramAssemble_bijective N) C
  intro g hg
  exact hC g (Nat.lt_of_not_ge hg)

/-- Actual cancellation-free residual pairs representing a specified group element. -/
abbrev FreeWordCutFiber (N : ℕ) (z : FreeGroup α) :=
  {p : FreeWordBall α N × FreeWordBall α N //
    WordCutNoCancellation p.1.val p.2.val ∧ p.1.val * p.2.val⁻¹ = z}

instance freeWordCutFiberFintype (N : ℕ) (z : FreeGroup α) :
    Fintype (FreeWordCutFiber (α := α) N z) := by
  classical
  unfold FreeWordCutFiber
  infer_instance

/-- Each residual pair is assigned the length of its first word. -/
def freeWordCutFiberPosition (N : ℕ) (z : FreeGroup α)
    (p : FreeWordCutFiber (α := α) N z) : Fin (N + 1) :=
  ⟨p.val.1.val.toWord.length, Nat.lt_succ_of_le p.val.1.property⟩

omit [Fintype α] in
theorem freeWordCutFiberPosition_injective (N : ℕ) (z : FreeGroup α) :
    Function.Injective (freeWordCutFiberPosition (α := α) N z) := by
  intro p s hpos
  have hl : p.val.1.val.toWord.length = s.val.1.val.toWord.length :=
    congrArg Fin.val hpos
  have hp := p.property.1.toWord_mul_inv
  have hs := s.property.1.toWord_mul_inv
  rw [p.property.2] at hp
  rw [s.property.2] at hs
  have hu : p.val.1.val = s.val.1.val := by
    apply FreeGroup.toWord_injective
    calc
      p.val.1.val.toWord = List.take p.val.1.val.toWord.length z.toWord := by
        rw [hp]
        exact List.take_left.symm
      _ = List.take s.val.1.val.toWord.length z.toWord := by rw [hl]
      _ = s.val.1.val.toWord := by
        rw [hs]
        exact List.take_left
  have hdiff : p.val.1.val * p.val.2.val⁻¹ = s.val.1.val * s.val.2.val⁻¹ :=
    p.property.2.trans s.property.2.symm
  rw [hu] at hdiff
  have hv : p.val.2.val = s.val.2.val := inv_injective (mul_left_cancel hdiff)
  apply Subtype.ext
  exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

/-- The group-specific cut fiber bound, proved without assuming its cardinality. -/
theorem freeWordCutFiber_card_le (N : ℕ) (z : FreeGroup α) :
    Fintype.card (FreeWordCutFiber (α := α) N z) ≤ N + 1 := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (freeWordCutFiberPosition (α := α) N z)
      (freeWordCutFiberPosition_injective N z)

/-- Every difference of two words in B_N is an actual word in B_(2N). -/
def freeWordPairDifference (N : ℕ) (p : FreeWordBall α N × FreeWordBall α N) :
    FreeWordBall α (2 * N) := by
  refine ⟨p.1.val * p.2.val⁻¹, ?_⟩
  have h := FreeGroup.norm_mul_le p.1.val p.2.val⁻¹
  simp only [FreeGroup.norm, FreeGroup.toWord_inv, FreeGroup.invRev_length] at h
  have h₁ := p.1.property
  have h₂ := p.2.property
  omega

omit [Fintype α] in
@[simp] theorem freeWordPairDifference_eq_iff (N : ℕ)
    (p : FreeWordBall α N × FreeWordBall α N) (z : FreeWordBall α (2 * N)) :
    freeWordPairDifference N p = z ↔ p.1.val * p.2.val⁻¹ = z.val :=
  Subtype.ext_iff

/-- The genuine finite set of cancellation-free residual pairs. -/
def freeWordCutPairs (N : ℕ) : Finset (FreeWordBall α N × FreeWordBall α N) := by
  classical
  exact Finset.univ.filter (fun p => WordCutNoCancellation p.1.val p.2.val)

/-- The preceding cardinal bound in the finset form needed by the fiber-energy theorem. -/
theorem freeWordCutPairs_fiber_card_le (N : ℕ) (z : FreeWordBall α (2 * N)) :
    ((freeWordCutPairs (α := α) N).filter (fun p => freeWordPairDifference N p = z)).card ≤
      N + 1 := by
  classical
  let s := (freeWordCutPairs (α := α) N).filter (fun p => freeWordPairDifference N p = z)
  let e : s → FreeWordCutFiber (α := α) N z.val := fun p =>
    ⟨p.val,
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2,
      (freeWordPairDifference_eq_iff N p.val z).mp (Finset.mem_filter.mp p.property).2⟩
  have he : Function.Injective e := by
    intro p r h
    apply Subtype.ext
    exact congrArg (fun t : FreeWordCutFiber (α := α) N z.val => t.val) h
  have hs : s.card ≤ Fintype.card (FreeWordCutFiber (α := α) N z.val) := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e he
  exact hs.trans (freeWordCutFiber_card_le N z.val)

omit [Fintype ι] in
theorem freeWordGramRecovered_eq_fiberSum (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) (z : FreeWordBall α (2 * N)) :
    wordGramRecoveredCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C z.val =
      ∑ p ∈ (freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z),
        wordGramBlock (fun g : FreeGroup α => g.toWord.length ≤ N)
          WordCutNoCancellation C p.1 p.2 := by
  classical
  rw [freeWordCutPairs, Finset.filter_filter, Finset.sum_filter]
  simp only [wordGramRecoveredCoefficient, freeWordPairDifference_eq_iff,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : WordCutNoCancellation u.val v.val ∧ u.val * v.val⁻¹ = z.val <;>
    simp only [h, ↓reduceIte]

omit [Fintype ι] in
/-- The Gram coefficient is zero outside B_(2N); the moment sum loses no frequencies. -/
theorem freeWordGramCoefficient_zero_of_outside (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) (z : FreeGroup α)
    (hz : 2 * N < z.toWord.length) :
    wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z = 0 := by
  classical
  unfold wordGramCoefficient
  apply Finset.sum_eq_zero
  intro g _
  apply Finset.sum_eq_zero
  intro h _
  have hne : g.val * h.val⁻¹ ≠ z := by
    intro heq
    have hb := (freeWordPairDifference N (g, h)).property
    change (g.val * h.val⁻¹).toWord.length ≤ 2 * N at hb
    rw [heq] at hb
    omega
  simp only [hne, ↓reduceIte]

/-- The finite coefficient expression for a polynomial's fourth moment.
Identification with the analytic group-von-Neumann L4 norm is a separate step. -/
def freeWordPolynomialFourthMoment (N : ℕ) (C : FreeGroup α → Matrix ι κ ℂ) : ℝ :=
  ∑ z : FreeWordBall α (2 * N),
    frobeniusSq (wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z.val)

/-- The universal finite fourth-moment inequality from D025, on actual free words.
The recovery identity and the cardinal bound are both proved, not hypotheses. -/
theorem freeWordGram_fourthMoment_bound (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ)
    (hC : ∀ g, N < g.toWord.length → C g = 0) :
    freeWordPolynomialFourthMoment N C ≤
      ((N + 1 : ℕ) : ℝ) *
        fourthMoment (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
          WordCutNoCancellation C) := by
  classical
  let A : (FreeWordBall α N × FreeWordBall α N) → Matrix ι ι ℂ := fun p =>
    wordGramBlock (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C p.1 p.2
  have hrec (z : FreeWordBall α (2 * N)) :
      wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z.val =
        ∑ p ∈ (freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z), A p := by
    rw [freeWordGram_reconstruction N C hC z.val, freeWordGramRecovered_eq_fiberSum]
  have hfiber := wordCut_fiber_energy_bound (freeWordCutPairs (α := α) N)
    (freeWordPairDifference N) A N (freeWordCutPairs_fiber_card_le N)
  calc
    freeWordPolynomialFourthMoment N C =
        ∑ z : FreeWordBall α (2 * N), frobeniusSq
          (∑ p ∈ (freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z), A p) := by
      unfold freeWordPolynomialFourthMoment
      apply Finset.sum_congr rfl
      intro z _
      rw [hrec]
    _ ≤ ((N + 1 : ℕ) : ℝ) * ∑ p ∈ freeWordCutPairs N, frobeniusSq (A p) := hfiber
    _ ≤ ((N + 1 : ℕ) : ℝ) *
        ∑ p : FreeWordBall α N × FreeWordBall α N, frobeniusSq (A p) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [freeWordCutPairs, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p _
      by_cases h : WordCutNoCancellation p.1.val p.2.val
      · simp only [h, ↓reduceIte, le_refl]
      · simpa only [h, ↓reduceIte] using frobeniusSq_nonneg (A p)
    _ = ((N + 1 : ℕ) : ℝ) *
        fourthMoment (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
          WordCutNoCancellation C) := by
      congr 1
      simpa only [A, Fintype.sum_prod_type] using
        wordGramBlock_energy_eq_fourthMoment
          (fun g : FreeGroup α => g.toWord.length ≤ N) WordCutNoCancellation C

end Parcet.Recovery
