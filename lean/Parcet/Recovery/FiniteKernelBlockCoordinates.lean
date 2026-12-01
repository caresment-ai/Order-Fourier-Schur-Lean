import Parcet.Recovery.CanonicalSchurDensity
import Parcet.Recovery.SchattenFourThirdRectangularCompression

/-! # Literal block extraction and insertion of finite kernels -/

noncomputable section
namespace Parcet.Recovery
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I A : Type*} {n : ℕ}

def kernelBlockIndex (i : Fin n) : I ↪ I × Fin n :=
  ⟨fun a => (a, i), fun _ _ h => congrArg Prod.fst h⟩

def finiteKernelBlockEntry (i j : Fin n) : FiniteKernel (I × Fin n) →ₗ[ℂ] FiniteKernel I :=
  Finsupp.lcomapDomain ((kernelBlockIndex i).prodMap (kernelBlockIndex j))
    ((kernelBlockIndex i).prodMap (kernelBlockIndex j)).injective

@[simp] theorem finiteKernelBlockEntry_apply (i j : Fin n)
    (K : FiniteKernel (I × Fin n)) (a b : I) :
    finiteKernelBlockEntry i j K (a, b) = K ((a, i), (b, j)) := rfl

def finiteKernelBlockInsert (i j : Fin n) : FiniteKernel I →ₗ[ℂ] FiniteKernel (I × Fin n) :=
  Finsupp.lmapDomain ℂ ℂ ((kernelBlockIndex i).prodMap (kernelBlockIndex j))

theorem finiteKernelBlockInsert_apply (i j r s : Fin n) (K : FiniteKernel I) (a b : I) :
    finiteKernelBlockInsert i j K ((a, r), (b, s)) =
      if r = i ∧ s = j then K (a, b) else 0 := by
  change Finsupp.mapDomain ((kernelBlockIndex i).prodMap (kernelBlockIndex j)) K _ = _
  by_cases hr : r = i
  · subst r
    by_cases hs : s = j
    · subst s
      rw [if_pos ⟨rfl, rfl⟩]
      exact Finsupp.mapDomain_apply ((kernelBlockIndex i).prodMap (kernelBlockIndex j)).injective K (a, b)
    · rw [if_neg (fun h => hs h.2)]
      apply Finsupp.mapDomain_notin_range
      rintro ⟨⟨c, d⟩, h⟩
      exact hs (congrArg (fun z : (I × Fin n) × (I × Fin n) => z.2.2) h).symm
  · rw [if_neg (fun h => hr h.1)]
    apply Finsupp.mapDomain_notin_range
    rintro ⟨⟨c, d⟩, h⟩
    exact hr (congrArg (fun z : (I × Fin n) × (I × Fin n) => z.1.2) h).symm

theorem finiteKernelBlockEntry_insert (i j r s : Fin n) (K : FiniteKernel I) :
    finiteKernelBlockEntry r s (finiteKernelBlockInsert i j K) =
      if r = i ∧ s = j then K else 0 := by
  ext ⟨a, b⟩
  simp only [finiteKernelBlockEntry_apply, finiteKernelBlockInsert_apply]
  split_ifs <;> rfl

theorem finiteKernelBlock_reconstruction (K : FiniteKernel (I × Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      finiteKernelBlockInsert i j (finiteKernelBlockEntry i j K)) = K := by
  ext ⟨⟨a, r⟩, ⟨b, s⟩⟩
  change Finsupp.applyAddHom ((a, r), (b, s))
    (∑ i : Fin n, ∑ j : Fin n,
      finiteKernelBlockInsert i j (finiteKernelBlockEntry i j K)) = _
  simp only [map_sum, Finsupp.applyAddHom_apply,
    finiteKernelBlockInsert_apply, finiteKernelBlockEntry_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs
      simp [Ne.symm hjs]
    · simp
  · intro i _ hir
    simp [Ne.symm hir]
  · simp

def finiteMatrixBlockInsert (i j : Fin n) (X : Matrix A A ℂ) :
    Matrix (A × Fin n) (A × Fin n) ℂ :=
  schattenZeroExtend (kernelBlockIndex i) (kernelBlockIndex j) X

theorem finiteMatrixBlockInsert_apply (i j r s : Fin n) (X : Matrix A A ℂ) (a b : A) :
    finiteMatrixBlockInsert i j X (a, r) (b, s) =
      if r = i ∧ s = j then X a b else 0 := by
  by_cases hr : r = i
  · subst r
    by_cases hs : s = j
    · subst s
      rw [if_pos ⟨rfl, rfl⟩]
      exact schattenZeroExtend_apply (kernelBlockIndex i) (kernelBlockIndex j) X a b
    · rw [if_neg (fun h => hs h.2)]
      apply schattenZeroExtend_zero_off_column
      rintro ⟨c, hc⟩
      exact hs (congrArg Prod.snd hc).symm
  · rw [if_neg (fun h => hr h.1)]
    apply schattenZeroExtend_zero_off_row
    rintro ⟨c, hc⟩
    exact hr (congrArg Prod.snd hc).symm

section FiniteBase
variable [Fintype A]

theorem finiteKernelBlockEntry_fromMatrix (e : A ↪ I) (i j : Fin n)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    finiteKernelBlockEntry i j
        (finiteKernelFromMatrix (e.prodMap (Function.Embedding.refl (Fin n))) X) =
      finiteKernelFromMatrix e (fun a b => X (a, i) (b, j)) := by
  ext ⟨a, b⟩
  rw [finiteKernelBlockEntry_apply]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨c, rfl⟩ := ha
    by_cases hb : b ∈ Set.range e
    · obtain ⟨d, rfl⟩ := hb
      exact (finiteKernelFromMatrix_apply _ X (c, i) (d, j)).trans
        (finiteKernelFromMatrix_apply e (fun a b => X (a, i) (b, j)) c d).symm
    · rw [finiteKernelFromMatrix_zero_off e _ (e c, b) (by
        rintro ⟨⟨u, v⟩, h⟩
        exact hb ⟨v, congrArg Prod.snd h⟩)]
      apply finiteKernelFromMatrix_zero_off
      rintro ⟨⟨u, v⟩, h⟩
      exact hb ⟨v.1, congrArg (fun z => z.2.1) h⟩
  · rw [finiteKernelFromMatrix_zero_off e _ (a, b) (by
      rintro ⟨⟨u, v⟩, h⟩
      exact ha ⟨u, congrArg Prod.fst h⟩)]
    apply finiteKernelFromMatrix_zero_off
    rintro ⟨⟨u, v⟩, h⟩
    exact ha ⟨u.1, congrArg (fun z => z.1.1) h⟩

theorem finiteKernelBlockInsert_fromMatrix (e : A ↪ I) (i j : Fin n) (X : Matrix A A ℂ) :
    finiteKernelBlockInsert i j (finiteKernelFromMatrix e X) =
      finiteKernelFromMatrix (e.prodMap (Function.Embedding.refl (Fin n)))
        (finiteMatrixBlockInsert i j X) := by
  ext ⟨⟨a, r⟩, ⟨b, s⟩⟩
  rw [finiteKernelBlockInsert_apply]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨c, rfl⟩ := ha
    by_cases hb : b ∈ Set.range e
    · obtain ⟨d, rfl⟩ := hb
      rw [finiteKernelFromMatrix_apply e X c d]
      rw [show ((e c, r), (e d, s)) =
        ((e.prodMap (Function.Embedding.refl (Fin n))) (c, r),
         (e.prodMap (Function.Embedding.refl (Fin n))) (d, s)) from rfl,
        finiteKernelFromMatrix_apply, finiteMatrixBlockInsert_apply]
    · rw [finiteKernelFromMatrix_zero_off e X (e c, b) (by
        rintro ⟨⟨u, v⟩, h⟩
        exact hb ⟨v, congrArg Prod.snd h⟩), ite_self]
      symm
      apply finiteKernelFromMatrix_zero_off
      rintro ⟨⟨u, v⟩, h⟩
      exact hb ⟨v.1, congrArg (fun z => z.2.1) h⟩
  · rw [finiteKernelFromMatrix_zero_off e X (a, b) (by
      rintro ⟨⟨u, v⟩, h⟩
      exact ha ⟨u, congrArg Prod.fst h⟩), ite_self]
    symm
    apply finiteKernelFromMatrix_zero_off
    rintro ⟨⟨u, v⟩, h⟩
    exact ha ⟨u.1, congrArg (fun z => z.1.1) h⟩

end FiniteBase
end Parcet.Recovery
