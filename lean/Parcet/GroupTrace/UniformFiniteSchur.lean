import Parcet.Recovery.SchurFiniteSections
import Parcet.GroupTrace.TracialL4SymbolExtension

/-!
# Least uniform finite-test Schur bound and the completed Fourier estimate

The norm below is defined by all finite labelled matrix tests. We prove
existence, attainment as a bound, and minimality for finite support.
It is not declared to be the canonical cb norm on a separately constructed
operator space. Reindexing by finite equivalences connects the tests to
every concrete amplification of the completed Fourier estimate.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

section Reindex

variable {A B : Type*} [Fintype A] [Fintype B]

theorem rowGram_equiv_reindex (e : A ≃ B) (X : Matrix B B ℂ) (i j : A) :
    rowGram (fun u v => X (e u) (e v)) i j = rowGram X (e i) (e j) := by
  simp only [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact e.sum_comp (fun t => X (e i) t * star (X (e j) t))

theorem schattenFour_equiv_reindex (e : A ≃ B) (X : Matrix B B ℂ) :
    schattenFour (fun u v => X (e u) (e v)) = schattenFour X := by
  have h : fourthMoment (fun u v => X (e u) (e v)) = fourthMoment X := by
    simp only [fourthMoment, rowGram_equiv_reindex]
    calc
      (∑ i : A, ∑ j : A, Complex.normSq (rowGram X (e i) (e j))) =
          ∑ i : A, ∑ j : B, Complex.normSq (rowGram X (e i) j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact e.sum_comp (fun j => Complex.normSq (rowGram X (e i) j))
      _ = _ := e.sum_comp (fun i => ∑ j : B, Complex.normSq (rowGram X i j))
  simp only [schattenFour, h]

end Reindex

section UniformBounds

variable {G : Type*} [Group G]

/-- The actual collection of nonnegative common bounds over all finite
labelled matrices. Finite labels may repeat, and their cardinality is unrestricted. -/
def finiteSchurUpperBounds (a : G → ℂ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∀ (n : ℕ) (w : Fin n → G) (X : Matrix (Fin n) (Fin n) ℂ),
    schattenFour (finiteSectionSchur w a X) ≤ D * schattenFour X}

def finiteSchurTestNorm (a : G → ℂ) : ℝ :=
  sInf (finiteSchurUpperBounds a)

theorem finiteSchurUpperBounds_bddBelow (a : G → ℂ) :
    BddBelow (finiteSchurUpperBounds a) :=
  ⟨0, fun _ h => h.1⟩

theorem finiteSchurUpperBounds_l1_mem [DecidableEq G] (a : G → ℂ)
    (s : Finset G) (ha : ∀ g, g ∉ s → a g = 0) :
    (∑ g ∈ s, ‖a g‖) ∈ finiteSchurUpperBounds a := by
  refine ⟨Finset.sum_nonneg (fun g _ => norm_nonneg (a g)), ?_⟩
  intro n w X
  exact finiteSectionSchur_l1_bound w a s ha X

/-- For a nonempty set of admissible bounds its infimum is itself admissible.
This argument needs no assumption of attainment by a particular matrix. -/
theorem finiteSchurTestNorm_mem (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    finiteSchurTestNorm a ∈ finiteSchurUpperBounds a := by
  refine ⟨le_csInf hne (fun D hD => hD.1), ?_⟩
  intro n w X
  by_cases hz : schattenFour X = 0
  · have hzero : X = 0 := (schattenFour_eq_zero_iff X).mp hz
    subst X
    have hmap : finiteSectionSchur w a (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      ext i j
      simp [finiteSectionSchur]
    simp [hmap]
  · have hp : 0 < schattenFour X := lt_of_le_of_ne (schattenFour_nonneg X) (Ne.symm hz)
    apply (div_le_iff₀ hp).mp
    apply le_csInf hne
    intro D hD
    exact (div_le_iff₀ hp).mpr (hD.2 n w X)

theorem finiteSchurTestNorm_le (a : G → ℂ) {D : ℝ}
    (hD : D ∈ finiteSchurUpperBounds a) :
    finiteSchurTestNorm a ≤ D :=
  csInf_le (finiteSchurUpperBounds_bddBelow a) hD

theorem finiteSchurTestNorm_le_l1 [DecidableEq G] (a : G → ℂ)
    (s : Finset G) (ha : ∀ g, g ∉ s → a g = 0) :
    finiteSchurTestNorm a ≤ ∑ g ∈ s, ‖a g‖ :=
  finiteSchurTestNorm_le a (finiteSchurUpperBounds_l1_mem a s ha)

/-- All finite types, not only the chosen Fin representatives, satisfy
any admissible bound. This includes empty types and all finite amplifications. -/
theorem finiteSchurUpperBounds_all {A : Type*} [Fintype A] (a : G → ℂ)
    {D : ℝ} (hD : D ∈ finiteSchurUpperBounds a)
    (w : A → G) (X : Matrix A A ℂ) :
    schattenFour (finiteSectionSchur w a X) ≤ D * schattenFour X := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  have h := hD.2 (Fintype.card A) (fun i => w (e i)) (fun i j => X (e i) (e j))
  have he : finiteSectionSchur (fun i => w (e i)) a (fun i j => X (e i) (e j)) =
      (fun i j => finiteSectionSchur w a X (e i) (e j)) := rfl
  rw [he] at h
  simpa only [schattenFour_equiv_reindex] using h

end UniformBounds

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Finite support set corresponding to the same ball used in the word cuts. -/
def freeBallSchurSupport (N : ℕ) : Finset (FreeGroup α) :=
  Finset.univ.image (fun g : FreeWordBall α N => g.val)

theorem mem_freeBallSchurSupport (N : ℕ) (g : FreeGroup α) :
    g ∈ freeBallSchurSupport N ↔ g.toWord.length ≤ N := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact hx ▸ x.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨g, h⟩, Finset.mem_univ _, rfl⟩

theorem finiteSchurTestNorm_freeBall_mem (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    finiteSchurTestNorm a ∈ finiteSchurUpperBounds a := by
  apply finiteSchurTestNorm_mem
  refine ⟨_, finiteSchurUpperBounds_l1_mem a (freeBallSchurSupport N) ?_⟩
  intro g hg
  apply ha
  exact Nat.lt_of_not_ge (fun h => hg ((mem_freeBallSchurSupport N g).mpr h))

/-- The global finite-test bound controls the local word-ball Schur action
in every amplification, with no extra factor. -/
theorem freeWordBallSchur_globalFinite_bound {ι : Type*} [Fintype ι]
    (N : ℕ) (a : FreeGroup α → ℂ)
    {D : ℝ} (hD : D ∈ finiteSchurUpperBounds a)
    (Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ) :
    schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z :=
  finiteSchurUpperBounds_all a hD (fun u : FreeWordBall α N × ι => u.1.val) Z

end FreeBall

end Parcet.Recovery

namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Construct the same completed multiplier using the least uniform
global finite-test bound, whose admissibility has been proved above. -/
def representedTracialL4SymbolGlobalFinite (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4Completion (G := FreeGroup α) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := FreeGroup α) (ι := ι) :=
  representedTracialL4Symbol N a ha (finiteSchurTestNorm a)
    (finiteSchurTestNorm_freeBall_mem N a ha).1
    (freeWordBallSchur_globalFinite_bound N a (finiteSchurTestNorm_freeBall_mem N a ha))

theorem representedTracialL4SymbolGlobalFinite_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SymbolGlobalFinite (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * finiteSchurTestNorm a :=
  representedTracialL4Symbol_opNorm_le N a ha _ _ _

theorem representedTracialL4SymbolGlobalFinite_inclusion
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialL4SymbolGlobalFinite N a ha (representedTracialL4Inclusion T) =
      representedTracialL4Inclusion (representedFreeSymbolOutput N a T) :=
  representedTracialL4Symbol_inclusion N a ha _ _ _ T

end Parcet.GroupTrace
