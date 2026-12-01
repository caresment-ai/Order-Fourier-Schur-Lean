import Parcet.Recovery.WordSuffixLists
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Maximal common suffix reconstruction in the actual free group

The cut predicate is defined by the length of the actual reduced product.
The resulting equivalence is proved, not supplied as an assumption.
-/

noncomputable section

namespace Parcet.Recovery

variable {α : Type*} [DecidableEq α]

private theorem reducedWord_prefix {u v : List (α × Bool)}
    (h : FreeGroup.reduce (u ++ v) = u ++ v) : FreeGroup.reduce u = u := by
  have hr : FreeGroup.Red (u ++ v) (FreeGroup.reduce u ++ v) :=
    FreeGroup.Red.append_append FreeGroup.reduce.red FreeGroup.Red.refl
  have hm : u ++ v = FreeGroup.reduce u ++ v := by
    simpa only [h] using
      (FreeGroup.reduce.min (L₁ := u ++ v) (by simpa only [h] using hr))
  exact (List.append_cancel_right hm).symm

private theorem reducedWord_suffix {u v : List (α × Bool)}
    (h : FreeGroup.reduce (u ++ v) = u ++ v) : FreeGroup.reduce v = v := by
  have hr : FreeGroup.Red (u ++ v) (u ++ FreeGroup.reduce v) :=
    FreeGroup.Red.append_append FreeGroup.Red.refl FreeGroup.reduce.red
  have hm : u ++ v = u ++ FreeGroup.reduce v := by
    simpa only [h] using
      (FreeGroup.reduce.min (L₁ := u ++ v) (by simpa only [h] using hr))
  exact (List.append_cancel_left hm).symm

private theorem reducedWord_adjacent_ne {a b : α × Bool} {l : List (α × Bool)}
    (h : FreeGroup.reduce (a :: b :: l) = a :: b :: l) :
    ¬(a.1 = b.1 ∧ a.2 = !b.2) := by
  intro hab
  have ht : FreeGroup.reduce (b :: l) = b :: l :=
    reducedWord_suffix (u := [a]) h
  rw [FreeGroup.reduce.cons, ht] at h
  simp only [hab, ↓reduceIte] at h
  have hl := congrArg List.length h
  simp at hl
  omega

private theorem reducedWord_append {u v : List (α × Bool)}
    (hu : FreeGroup.reduce u = u) (hv : FreeGroup.reduce v = v)
    (hb : ∀ (a : α × Bool) (u' v' : List (α × Bool)),
      u = u' ++ [a] → v = (a.1, !a.2) :: v' → False) :
    FreeGroup.reduce (u ++ v) = u ++ v := by
  revert hu hv hb
  induction u generalizing v with
  | nil =>
      intro _ hv _
      simpa using hv
  | cons a u ih =>
      intro hu hv hb
      have hu' : FreeGroup.reduce u = u := reducedWord_suffix (u := [a]) hu
      have hb' : ∀ (b : α × Bool) (u' v' : List (α × Bool)),
          u = u' ++ [b] → v = (b.1, !b.2) :: v' → False := by
        intro b u' v' hu0 hv0
        exact hb b (a :: u') v' (by simp only [hu0, List.cons_append]) hv0
      have hr := ih hu' hv hb'
      change FreeGroup.reduce (a :: (u ++ v)) = a :: (u ++ v)
      rw [FreeGroup.reduce.cons, hr]
      cases u with
      | nil =>
          cases v with
          | nil => rfl
          | cons b v =>
              have hn : ¬(a.1 = b.1 ∧ a.2 = !b.2) := by
                intro hab
                have heq : b = (a.1, !a.2) := by
                  apply Prod.ext
                  · exact hab.1.symm
                  · simpa using (congrArg Bool.not hab.2).symm
                exact hb a [] v rfl (by rw [heq])
              simp only [List.nil_append, hn, ↓reduceIte]
      | cons b u =>
          have hn := reducedWord_adjacent_ne hu
          simp only [List.cons_append, hn, ↓reduceIte]

private theorem reducedWord_append_invRev {u v : List (α × Bool)}
    (hu : FreeGroup.reduce u = u) (hv : FreeGroup.reduce v = v)
    (hs : SuffixSeparated u v) :
    FreeGroup.reduce (u ++ FreeGroup.invRev v) = u ++ FreeGroup.invRev v := by
  apply reducedWord_append hu
  · rw [FreeGroup.reduce_invRev, hv]
  · intro a u' v' hu' hv'
    have hinv : FreeGroup.invRev [(a.1, !a.2)] = [a] := by
      rcases a with ⟨a, b⟩
      simp [FreeGroup.invRev]
    have hv0 : v = FreeGroup.invRev v' ++ [a] := by
      calc
        v = FreeGroup.invRev (FreeGroup.invRev v) := (FreeGroup.invRev_invRev).symm
        _ = FreeGroup.invRev ((a.1, !a.2) :: v') := congrArg FreeGroup.invRev hv'
        _ = FreeGroup.invRev v' ++ [a] := by rw [FreeGroup.invRev_cons, hinv]
    exact hs a u' (FreeGroup.invRev v') hu' hv0

theorem word_toWord_mul_inv (g h : FreeGroup α) :
    (g * h⁻¹).toWord = FreeGroup.reduce (g.toWord ++ FreeGroup.invRev h.toWord) := by
  calc
    (g * h⁻¹).toWord =
        (FreeGroup.mk (g.toWord ++ FreeGroup.invRev h.toWord)).toWord := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
        FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    _ = FreeGroup.reduce (g.toWord ++ FreeGroup.invRev h.toWord) := FreeGroup.toWord_mk

/-- The actual cut condition, expressed by additivity of reduced word length. -/
def WordCutNoCancellation (g h : FreeGroup α) : Prop :=
  (g * h⁻¹).toWord.length = g.toWord.length + h.toWord.length

/-- Length additivity determines the whole reduced word, not merely its length. -/
theorem WordCutNoCancellation.toWord_mul_inv {g h : FreeGroup α}
    (hq : WordCutNoCancellation g h) :
    (g * h⁻¹).toWord = g.toWord ++ FreeGroup.invRev h.toWord := by
  rw [word_toWord_mul_inv]
  apply FreeGroup.reduce.red.sublist.eq_of_length
  simpa only [WordCutNoCancellation, word_toWord_mul_inv,
    List.length_append, FreeGroup.invRev_length] using hq

theorem wordCutNoCancellation_iff_suffixSeparated (g h : FreeGroup α) :
    WordCutNoCancellation g h ↔ SuffixSeparated g.toWord h.toWord := by
  constructor
  · intro hq a u v hu hv
    rcases a with ⟨a, b⟩
    apply FreeGroup.reduce.not (L₁ := (g * h⁻¹).toWord)
      (L₂ := u) (L₃ := FreeGroup.invRev v) (x := a) (b := b)
    rw [FreeGroup.reduce_toWord, hq.toWord_mul_inv, hu, hv, FreeGroup.invRev_append]
    simp [FreeGroup.invRev, List.append_assoc]
  · intro hs
    have hr := reducedWord_append_invRev (FreeGroup.reduce_toWord g)
      (FreeGroup.reduce_toWord h) hs
    unfold WordCutNoCancellation
    rw [word_toWord_mul_inv, hr]
    simp only [List.length_append, FreeGroup.invRev_length]

/-- Three reduced words with all the noncancellation conditions in D025. -/
abbrev WordCutTriple (α : Type*) [DecidableEq α] :=
  {p : (FreeGroup α × FreeGroup α) × FreeGroup α //
    WordCutNoCancellation p.1.1 p.1.2 ∧
      WordCutNoCancellation p.1.1 p.2 ∧ WordCutNoCancellation p.1.2 p.2}

def wordCutTripleAssemble (p : WordCutTriple α) : FreeGroup α × FreeGroup α :=
  (p.val.1.1 * p.val.2⁻¹, p.val.1.2 * p.val.2⁻¹)

theorem wordCutTripleAssemble_bijective :
    Function.Bijective (wordCutTripleAssemble (α := α)) := by
  constructor
  · intro p q hpq
    have hleft : p.val.1.1 * p.val.2⁻¹ = q.val.1.1 * q.val.2⁻¹ :=
      congrArg Prod.fst hpq
    have hright : p.val.1.2 * p.val.2⁻¹ = q.val.1.2 * q.val.2⁻¹ :=
      congrArg Prod.snd hpq
    have hx := p.property.2.1.toWord_mul_inv
    have hy := p.property.2.2.toWord_mul_inv
    have hx' : (p.val.1.1 * p.val.2⁻¹).toWord =
        q.val.1.1.toWord ++ FreeGroup.invRev q.val.2.toWord := by
      rw [hleft]
      exact q.property.2.1.toWord_mul_inv
    have hy' : (p.val.1.2 * p.val.2⁻¹).toWord =
        q.val.1.2.toWord ++ FreeGroup.invRev q.val.2.toWord := by
      rw [hright]
      exact q.property.2.2.toWord_mul_inv
    obtain ⟨hu, hv, hw⟩ := wordSuffixDecomposition_unique hx hy
      ((wordCutNoCancellation_iff_suffixSeparated _ _).mp p.property.1)
      hx' hy' ((wordCutNoCancellation_iff_suffixSeparated _ _).mp q.property.1)
    apply Subtype.ext
    exact Prod.ext
      (Prod.ext (FreeGroup.toWord_injective hu) (FreeGroup.toWord_injective hv))
      (FreeGroup.toWord_injective (FreeGroup.invRev_injective hw))
  · rintro ⟨g, h⟩
    obtain ⟨u, v, w, hg, hh, hsep⟩ := exists_wordSuffixDecomposition g.toWord h.toWord
    have hgu : FreeGroup.reduce (u ++ w) = u ++ w := by
      rw [← hg]
      exact FreeGroup.reduce_toWord g
    have hhv : FreeGroup.reduce (v ++ w) = v ++ w := by
      rw [← hh]
      exact FreeGroup.reduce_toWord h
    have hu : (FreeGroup.mk u).toWord = u := by
      rw [FreeGroup.toWord_mk]
      exact reducedWord_prefix hgu
    have hv : (FreeGroup.mk v).toWord = v := by
      rw [FreeGroup.toWord_mk]
      exact reducedWord_prefix hhv
    have hw : (FreeGroup.mk w).toWord = w := by
      rw [FreeGroup.toWord_mk]
      exact reducedWord_suffix hgu
    have ht : ((FreeGroup.mk w)⁻¹).toWord = FreeGroup.invRev w := by
      rw [FreeGroup.toWord_inv, hw]
    have hleft : FreeGroup.mk u * ((FreeGroup.mk w)⁻¹)⁻¹ = g := by
      rw [inv_inv, FreeGroup.mul_mk, ← hg, FreeGroup.mk_toWord]
    have hright : FreeGroup.mk v * ((FreeGroup.mk w)⁻¹)⁻¹ = h := by
      rw [inv_inv, FreeGroup.mul_mk, ← hh, FreeGroup.mk_toWord]
    have hcutuv : WordCutNoCancellation (FreeGroup.mk u) (FreeGroup.mk v) := by
      rw [wordCutNoCancellation_iff_suffixSeparated, hu, hv]
      exact hsep
    have hcutut : WordCutNoCancellation (FreeGroup.mk u) (FreeGroup.mk w)⁻¹ := by
      unfold WordCutNoCancellation
      rw [hleft, hu, ht, FreeGroup.invRev_length]
      simpa only [List.length_append] using congrArg List.length hg
    have hcutvt : WordCutNoCancellation (FreeGroup.mk v) (FreeGroup.mk w)⁻¹ := by
      unfold WordCutNoCancellation
      rw [hright, hv, ht, FreeGroup.invRev_length]
      simpa only [List.length_append] using congrArg List.length hh
    exact ⟨⟨((FreeGroup.mk u, FreeGroup.mk v), (FreeGroup.mk w)⁻¹),
      hcutuv, hcutut, hcutvt⟩, Prod.ext hleft hright⟩

/-- A proved equivalence on all pairs of actual free-group elements. -/
def wordSuffixPairEquiv : (FreeGroup α × FreeGroup α) ≃ WordCutTriple α :=
  (Equiv.ofBijective wordCutTripleAssemble wordCutTripleAssemble_bijective).symm

@[simp] theorem wordSuffixPairEquiv_symm_apply (p : WordCutTriple α) :
    wordSuffixPairEquiv.symm p = (p.val.1.1 * p.val.2⁻¹, p.val.1.2 * p.val.2⁻¹) := rfl

theorem wordSuffixPairEquiv_left (g h : FreeGroup α) :
    (wordSuffixPairEquiv (g, h)).val.1.1 * (wordSuffixPairEquiv (g, h)).val.2⁻¹ = g :=
  congrArg Prod.fst (wordSuffixPairEquiv.symm_apply_apply (g, h))

theorem wordSuffixPairEquiv_right (g h : FreeGroup α) :
    (wordSuffixPairEquiv (g, h)).val.1.2 * (wordSuffixPairEquiv (g, h)).val.2⁻¹ = h :=
  congrArg Prod.snd (wordSuffixPairEquiv.symm_apply_apply (g, h))

/-- All three reconstructed coordinates stay within the radius of the input pair. -/
theorem wordSuffixPairEquiv_lengths (g h : FreeGroup α) :
    (wordSuffixPairEquiv (g, h)).val.1.1.toWord.length ≤ g.toWord.length ∧
    (wordSuffixPairEquiv (g, h)).val.1.2.toWord.length ≤ h.toWord.length ∧
    (wordSuffixPairEquiv (g, h)).val.2.toWord.length ≤ g.toWord.length ∧
    (wordSuffixPairEquiv (g, h)).val.2.toWord.length ≤ h.toWord.length := by
  have hg := (wordSuffixPairEquiv (g, h)).property.2.1
  have hh := (wordSuffixPairEquiv (g, h)).property.2.2
  unfold WordCutNoCancellation at hg hh
  rw [wordSuffixPairEquiv_left] at hg
  rw [wordSuffixPairEquiv_right] at hh
  omega

/-- The common suffix represented by the inverse third coordinate is maximal. -/
theorem wordSuffixPairEquiv_maximal (g h : FreeGroup α) {s : List (α × Bool)}
    (hsg : s <:+ g.toWord) (hsh : s <:+ h.toWord) :
    s <:+ FreeGroup.invRev (wordSuffixPairEquiv (g, h)).val.2.toWord := by
  have hg := (wordSuffixPairEquiv (g, h)).property.2.1.toWord_mul_inv
  have hh := (wordSuffixPairEquiv (g, h)).property.2.2.toWord_mul_inv
  rw [wordSuffixPairEquiv_left] at hg
  rw [wordSuffixPairEquiv_right] at hh
  exact wordSuffixDecomposition_greatest hg hh
    ((wordCutNoCancellation_iff_suffixSeparated _ _).mp
      (wordSuffixPairEquiv (g, h)).property.1) hsg hsh

/-- Removing the maximal common suffix preserves the difference coefficient. -/
theorem wordSuffixPairEquiv_difference (g h : FreeGroup α) :
    g * h⁻¹ = (wordSuffixPairEquiv (g, h)).val.1.1 *
      (wordSuffixPairEquiv (g, h)).val.1.2⁻¹ := by
  calc
    g * h⁻¹ =
        ((wordSuffixPairEquiv (g, h)).val.1.1 * (wordSuffixPairEquiv (g, h)).val.2⁻¹) *
          ((wordSuffixPairEquiv (g, h)).val.1.2 *
            (wordSuffixPairEquiv (g, h)).val.2⁻¹)⁻¹ :=
      congrArg₂ (fun x y : FreeGroup α => x * y⁻¹)
        (wordSuffixPairEquiv_left g h).symm (wordSuffixPairEquiv_right g h).symm
    _ = _ := by simp [mul_assoc]

end Parcet.Recovery
