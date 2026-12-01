import Mathlib.Data.List.Induction
import Mathlib.Logic.Equiv.Defs

/-!
# Maximal common suffixes of finite words

The decomposition and its uniqueness are proved for arbitrary lists. No
existence, uniqueness, or reindexing assertion is assumed as an axiom.
-/

noncomputable section

namespace Parcet.Recovery

variable {α : Type*}

/-- Two residual words cannot end in the same letter. Empty words are allowed. -/
def SuffixSeparated (u v : List α) : Prop :=
  ∀ (a : α) (u' v' : List α), u = u' ++ [a] → v = v' ++ [a] → False

theorem suffixSeparated_nil_left (v : List α) : SuffixSeparated [] v := by
  intro a u' v' hu _
  have h := congrArg List.length hu
  simp at h

theorem suffixSeparated_nil_right (u : List α) : SuffixSeparated u [] := by
  intro a u' v' _ hv
  have h := congrArg List.length hv
  simp at h

theorem SuffixSeparated.symm {u v : List α} (h : SuffixSeparated u v) :
    SuffixSeparated v u := by
  intro a v' u' hv hu
  exact h a u' v' hu hv

/-- Removing all common final letters leaves a separated pair. -/
theorem exists_wordSuffixDecomposition (x y : List α) :
    ∃ u v w, x = u ++ w ∧ y = v ++ w ∧ SuffixSeparated u v := by
  classical
  induction x using List.reverseRecOn generalizing y with
  | nil =>
      exact ⟨[], y, [], by simp, by simp, suffixSeparated_nil_left y⟩
  | append_singleton x a ih =>
      rcases List.eq_nil_or_concat y with rfl | ⟨y', b, hy⟩
      · exact ⟨x ++ [a], [], [], by simp, by simp,
          suffixSeparated_nil_right (x ++ [a])⟩
      · have hy' : y = y' ++ [b] := by simpa using hy
        rw [hy']
        by_cases hab : a = b
        · subst b
          obtain ⟨u, v, w, hx, hy, huv⟩ := ih y'
          refine ⟨u, v, w ++ [a], ?_, ?_, huv⟩
          · simp only [hx, List.append_assoc]
          · simp only [hy, List.append_assoc]
        · refine ⟨x ++ [a], y' ++ [b], [], by simp, by simp, ?_⟩
          intro c u' v' hu hv
          have hac : a = c := by
            simpa using List.append_inj_right' hu (by simp)
          have hbc : b = c := by
            simpa using List.append_inj_right' hv (by simp)
          exact hab (hac.trans hbc.symm)

/-- Any common suffix of a separated pair is empty. -/
theorem SuffixSeparated.common_suffix_eq_nil {u v s : List α}
    (h : SuffixSeparated u v) (hsu : s <:+ u) (hsv : s <:+ v) : s = [] := by
  rcases List.eq_nil_or_concat s with hs | ⟨s', a, hs⟩
  · exact hs
  · obtain ⟨u', hu⟩ := hsu
    obtain ⟨v', hv⟩ := hsv
    have hs' : s = s' ++ [a] := by simpa using hs
    exact False.elim (h a (u' ++ s') (v' ++ s')
      (by rw [← hu, hs', List.append_assoc])
      (by rw [← hv, hs', List.append_assoc]))

/-- The suffix of a separated decomposition contains every common suffix. -/
theorem wordSuffixDecomposition_greatest {x y u v w s : List α}
    (hx : x = u ++ w) (hy : y = v ++ w) (hsep : SuffixSeparated u v)
    (hsx : s <:+ x) (hsy : s <:+ y) : s <:+ w := by
  have hwx : w <:+ x := ⟨u, hx.symm⟩
  rcases List.suffix_or_suffix_of_suffix hsx hwx with hsw | hws
  · exact hsw
  · obtain ⟨t, ht⟩ := hws
    obtain ⟨a, ha⟩ := hsx
    obtain ⟨b, hb⟩ := hsy
    have hu : u = a ++ t := by
      apply List.append_cancel_right
      calc
        u ++ w = x := hx.symm
        _ = a ++ s := ha.symm
        _ = (a ++ t) ++ w := by rw [← ht, List.append_assoc]
    have hv : v = b ++ t := by
      apply List.append_cancel_right
      calc
        v ++ w = y := hy.symm
        _ = b ++ s := hb.symm
        _ = (b ++ t) ++ w := by rw [← ht, List.append_assoc]
    have ht0 : t = [] := hsep.common_suffix_eq_nil ⟨a, hu.symm⟩ ⟨b, hv.symm⟩
    have hsw : s = w := by simpa [ht0] using ht.symm
    rw [hsw]
    exact List.suffix_refl w

/-- The entire separated decomposition, not just its common suffix, is unique. -/
theorem wordSuffixDecomposition_unique {x y u v w u' v' w' : List α}
    (hx : x = u ++ w) (hy : y = v ++ w) (hsep : SuffixSeparated u v)
    (hx' : x = u' ++ w') (hy' : y = v' ++ w') (hsep' : SuffixSeparated u' v') :
    u = u' ∧ v = v' ∧ w = w' := by
  have hww' : w <:+ w' := wordSuffixDecomposition_greatest hx' hy' hsep'
    ⟨u, hx.symm⟩ ⟨v, hy.symm⟩
  have hw'w : w' <:+ w := wordSuffixDecomposition_greatest hx hy hsep
    ⟨u', hx'.symm⟩ ⟨v', hy'.symm⟩
  have hw : w = w' := hww'.eq_of_length_le hw'w.length_le
  subst w'
  exact ⟨List.append_cancel_right (hx.symm.trans hx'),
    List.append_cancel_right (hy.symm.trans hy'), rfl⟩

/-- Residual pair and maximal common suffix, with the separation proof attached. -/
abbrev WordSuffixListTriple (α : Type*) :=
  {p : (List α × List α) × List α // SuffixSeparated p.1.1 p.1.2}

def wordSuffixListAssemble (p : WordSuffixListTriple α) : List α × List α :=
  (p.val.1.1 ++ p.val.2, p.val.1.2 ++ p.val.2)

theorem wordSuffixListAssemble_bijective :
    Function.Bijective (wordSuffixListAssemble (α := α)) := by
  constructor
  · intro p q hpq
    have hx := congrArg Prod.fst hpq
    have hy := congrArg Prod.snd hpq
    obtain ⟨hu, hv, hw⟩ := wordSuffixDecomposition_unique
      (x := p.val.1.1 ++ p.val.2) (y := p.val.1.2 ++ p.val.2)
      rfl rfl p.property hx hy q.property
    apply Subtype.ext
    exact Prod.ext (Prod.ext hu hv) hw
  · rintro ⟨x, y⟩
    obtain ⟨u, v, w, hx, hy, hsep⟩ := exists_wordSuffixDecomposition x y
    exact ⟨⟨((u, v), w), hsep⟩, Prod.ext hx.symm hy.symm⟩

/-- The genuine bijection underlying maximal common suffix reindexing. -/
def wordSuffixListEquiv : (List α × List α) ≃ WordSuffixListTriple α :=
  (Equiv.ofBijective wordSuffixListAssemble wordSuffixListAssemble_bijective).symm

@[simp] theorem wordSuffixListEquiv_symm_apply (p : WordSuffixListTriple α) :
    wordSuffixListEquiv.symm p =
      (p.val.1.1 ++ p.val.2, p.val.1.2 ++ p.val.2) := rfl

end Parcet.Recovery
