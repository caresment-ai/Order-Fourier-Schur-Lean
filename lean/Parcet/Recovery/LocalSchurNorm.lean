import Parcet.GroupTrace.UniformFiniteSchur
import Parcet.Recovery.SchattenFourSpace

/-!
# Exact local Schur bounds from finite Schatten-four operator norms

The finite Schur maps below are continuous linear maps on the separate
Schatten-four carrier. For a fixed finite set of labels, the supremum of
their norms over all finite block amplifications is finite, even without
any support assumption on the symbol. It is exactly the least uniform
bound for those amplifications. This is a concrete amplified norm; no
identification with an independently constructed operator-space cb norm
is asserted here.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

section FiniteMaps

variable {G A : Type*} [Group G] [Fintype A]

/-- The entrywise group Schur map on the actual finite Schatten-four carrier. -/
def finiteSectionSchurLinear (w : A → G) (a : G → ℂ) :
    SchattenFourSpace A A →ₗ[ℂ] SchattenFourSpace A A where
  toFun X := (schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm
    (finiteSectionSchur w a (schattenFourSpaceLinearEquiv X))
  map_add' X Y := by
    apply (schattenFourSpaceLinearEquiv (ι := A) (κ := A)).injective
    ext i j
    simp [finiteSectionSchur, mul_add]
  map_smul' c X := by
    apply (schattenFourSpaceLinearEquiv (ι := A) (κ := A)).injective
    ext i j
    simp [finiteSectionSchur, mul_left_comm]

/-- Finite dimension supplies continuity, without imposing support on the symbol. -/
def finiteSectionSchurContinuous (w : A → G) (a : G → ℂ) :
    SchattenFourSpace A A →L[ℂ] SchattenFourSpace A A :=
  LinearMap.toContinuousLinearMap (finiteSectionSchurLinear w a)

theorem finiteSectionSchurContinuous_matrix (w : A → G) (a : G → ℂ)
    (X : SchattenFourSpace A A) :
    schattenFourSpaceLinearEquiv (finiteSectionSchurContinuous w a X) =
      finiteSectionSchur w a (schattenFourSpaceLinearEquiv X) := rfl

theorem finiteSectionSchurContinuous_norm_apply (w : A → G) (a : G → ℂ)
    (X : SchattenFourSpace A A) :
    ‖finiteSectionSchurContinuous w a X‖ =
      schattenFour (finiteSectionSchur w a (schattenFourSpaceLinearEquiv X)) := rfl

theorem finiteSectionSchurContinuous_opNorm_le_iff
    (w : A → G) (a : G → ℂ) {D : ℝ} (hD : 0 ≤ D) :
    ‖finiteSectionSchurContinuous w a‖ ≤ D ↔
      ∀ X : Matrix A A ℂ,
        schattenFour (finiteSectionSchur w a X) ≤ D * schattenFour X := by
  constructor
  · intro h X
    have hx := (finiteSectionSchurContinuous w a).le_opNorm
      ((schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm X)
    exact hx.trans (mul_le_mul_of_nonneg_right h (schattenFour_nonneg X))
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro X
    exact h (schattenFourSpaceLinearEquiv X)

end FiniteMaps

section LocalAmplifications

variable {G A : Type*} [Group G] [Fintype A]

/-- The concrete block amplification, with the original label repeated in every block. -/
def localSchurAmplification (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    SchattenFourSpace (A × ι) (A × ι) →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι) :=
  finiteSectionSchurContinuous (fun u : A × ι => w u.1) a

/-- Only these finitely many group differences occur in any block amplification. -/
def localSchurDifferences [DecidableEq G] (w : A → G) : Finset G :=
  Finset.univ.image (fun p : A × A => w p.1 * (w p.2)⁻¹)

theorem mem_localSchurDifferences [DecidableEq G] (w : A → G) (i j : A) :
    w i * (w j)⁻¹ ∈ localSchurDifferences w :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- A finite local symbol has one common bound for all finite amplifications. -/
theorem localSchurAmplification_l1_bound [DecidableEq G]
    (w : A → G) (a : G → ℂ) {ι : Type*} [Fintype ι]
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFour (finiteSectionSchur (fun u : A × ι => w u.1) a X) ≤
      (∑ g ∈ localSchurDifferences w, ‖a g‖) * schattenFour X := by
  let s := localSchurDifferences w
  let b : G → ℂ := fun g => if g ∈ s then a g else 0
  have hb : ∀ g, g ∉ s → b g = 0 := by
    intro g hg
    simp only [b, if_neg hg]
  have hmap : finiteSectionSchur (fun u : A × ι => w u.1) a X =
      finiteSectionSchur (fun u : A × ι => w u.1) b X := by
    ext i j
    simp only [finiteSectionSchur, b, s, if_pos (mem_localSchurDifferences w i.1 j.1)]
  have hsum : (∑ g ∈ s, ‖b g‖) = ∑ g ∈ s, ‖a g‖ := by
    apply Finset.sum_congr rfl
    intro g hg
    simp only [b, if_pos hg]
  rw [hmap]
  simpa only [hsum] using
    finiteSectionSchur_l1_bound (fun u : A × ι => w u.1) b s hb X

theorem localSchurAmplification_opNorm_le_l1 [DecidableEq G]
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖localSchurAmplification w a ι‖ ≤ ∑ g ∈ localSchurDifferences w, ‖a g‖ := by
  apply (finiteSectionSchurContinuous_opNorm_le_iff _ _
    (Finset.sum_nonneg (fun g _ => norm_nonneg (a g)))).mpr
  exact localSchurAmplification_l1_bound w a

/-- The actual operator norms, not estimates for them, in all finite block sizes. -/
def localSchurNormValues (w : A → G) (a : G → ℂ) : Set ℝ :=
  Set.range (fun k : ℕ => ‖localSchurAmplification w a (Fin k)‖)

theorem localSchurNormValues_nonempty (w : A → G) (a : G → ℂ) :
    (localSchurNormValues w a).Nonempty :=
  ⟨_, ⟨0, rfl⟩⟩

theorem localSchurNormValues_bddAbove (w : A → G) (a : G → ℂ) :
    BddAbove (localSchurNormValues w a) := by
  classical
  refine ⟨∑ g ∈ localSchurDifferences w, ‖a g‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact localSchurAmplification_opNorm_le_l1 w a (Fin k)

/-- Supremum of the operator norms of the concrete finite S4 amplifications. -/
def localSchurAmplifiedNorm (w : A → G) (a : G → ℂ) : ℝ :=
  sSup (localSchurNormValues w a)

theorem localSchurAmplification_opNorm_le (w : A → G) (a : G → ℂ) (k : ℕ) :
    ‖localSchurAmplification w a (Fin k)‖ ≤ localSchurAmplifiedNorm w a :=
  le_csSup (localSchurNormValues_bddAbove w a) ⟨k, rfl⟩

theorem localSchurAmplifiedNorm_nonneg (w : A → G) (a : G → ℂ) :
    0 ≤ localSchurAmplifiedNorm w a :=
  (norm_nonneg _).trans (localSchurAmplification_opNorm_le w a 0)

/-- The supremum is the least common bound for the actual amplified operator norms. -/
theorem localSchurAmplifiedNorm_le_iff (w : A → G) (a : G → ℂ) {D : ℝ} :
    localSchurAmplifiedNorm w a ≤ D ↔
      ∀ k : ℕ, ‖localSchurAmplification w a (Fin k)‖ ≤ D := by
  constructor
  · intro h k
    exact (localSchurAmplification_opNorm_le w a k).trans h
  · intro h
    apply csSup_le (localSchurNormValues_nonempty w a)
    rintro _ ⟨k, rfl⟩
    exact h k

theorem localSchurAmplifiedNorm_le_l1 [DecidableEq G]
    (w : A → G) (a : G → ℂ) :
    localSchurAmplifiedNorm w a ≤ ∑ g ∈ localSchurDifferences w, ‖a g‖ :=
  (localSchurAmplifiedNorm_le_iff w a).mpr
    (fun k => localSchurAmplification_opNorm_le_l1 w a (Fin k))

/-- The exact amplified norm controls every finite amplification type, including empty ones. -/
theorem localSchurAmplifiedNorm_bound (w : A → G) (a : G → ℂ)
    {ι : Type*} [Fintype ι] (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFour (finiteSectionSchur (fun u : A × ι => w u.1) a X) ≤
      localSchurAmplifiedNorm w a * schattenFour X := by
  classical
  let e : A × Fin (Fintype.card ι) ≃ A × ι :=
    (Equiv.refl A).prodCongr (Fintype.equivFin ι).symm
  have h := (finiteSectionSchurContinuous_opNorm_le_iff
    (fun u : A × Fin (Fintype.card ι) => w u.1) a
    (localSchurAmplifiedNorm_nonneg w a)).mp
      (localSchurAmplification_opNorm_le w a (Fintype.card ι))
      (fun i j => X (e i) (e j))
  have he : finiteSectionSchur (fun u : A × Fin (Fintype.card ι) => w u.1) a
      (fun i j => X (e i) (e j)) =
      (fun i j => finiteSectionSchur (fun u : A × ι => w u.1) a X (e i) (e j)) := rfl
  rw [he] at h
  simpa only [schattenFour_equiv_reindex] using h

theorem localSchurAmplification_opNorm_le_all (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    ‖localSchurAmplification w a ι‖ ≤ localSchurAmplifiedNorm w a :=
  (finiteSectionSchurContinuous_opNorm_le_iff _ _
    (localSchurAmplifiedNorm_nonneg w a)).mpr
      (localSchurAmplifiedNorm_bound w a)

/-- Any global finite-test bound bounds the exact local amplified norm. -/
theorem localSchurAmplifiedNorm_le_global (w : A → G) (a : G → ℂ)
    {D : ℝ} (hD : D ∈ finiteSchurUpperBounds a) :
    localSchurAmplifiedNorm w a ≤ D := by
  apply (localSchurAmplifiedNorm_le_iff w a).mpr
  intro k
  apply (finiteSectionSchurContinuous_opNorm_le_iff _ _ hD.1).mpr
  exact finiteSchurUpperBounds_all a hD (fun u : A × Fin k => w u.1)

theorem localSchurAmplifiedNorm_le_finiteSchurTestNorm
    (w : A → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty) :
    localSchurAmplifiedNorm w a ≤ finiteSchurTestNorm a :=
  localSchurAmplifiedNorm_le_global w a (finiteSchurTestNorm_mem a hne)

end LocalAmplifications

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exact concrete amplified Schur norm on the word ball. -/
def freeBallSchurAmplifiedNorm (N : ℕ) (a : FreeGroup α → ℂ) : ℝ :=
  localSchurAmplifiedNorm (fun g : FreeWordBall α N => g.val) a

theorem freeBallSchurAmplifiedNorm_nonneg (N : ℕ) (a : FreeGroup α → ℂ) :
    0 ≤ freeBallSchurAmplifiedNorm N a :=
  localSchurAmplifiedNorm_nonneg _ a

theorem freeWordBallSchur_localAmplified_bound {ι : Type*} [Fintype ι]
    (N : ℕ) (a : FreeGroup α → ℂ)
    (X : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ) :
    schattenFour (freeWordBallSchur N a X) ≤
      freeBallSchurAmplifiedNorm N a * schattenFour X :=
  localSchurAmplifiedNorm_bound (fun g : FreeWordBall α N => g.val) a X

theorem freeBallSchurAmplifiedNorm_le_global
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallSchurAmplifiedNorm N a ≤ finiteSchurTestNorm a :=
  localSchurAmplifiedNorm_le_global _ a (finiteSchurTestNorm_freeBall_mem N a ha)

end FreeBall

end Parcet.Recovery

namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The completed Fourier multiplier using the exact local amplified Schur norm. -/
def representedTracialL4SymbolLocal (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4Completion (G := FreeGroup α) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := FreeGroup α) (ι := ι) :=
  representedTracialL4Symbol N a ha (freeBallSchurAmplifiedNorm N a)
    (freeBallSchurAmplifiedNorm_nonneg N a)
    (freeWordBallSchur_localAmplified_bound N a)

theorem representedTracialL4SymbolLocal_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SymbolLocal (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a :=
  representedTracialL4Symbol_opNorm_le N a ha _ _ _

theorem representedTracialL4SymbolLocal_inclusion
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialL4SymbolLocal N a ha (representedTracialL4Inclusion T) =
      representedTracialL4Inclusion (representedFreeSymbolOutput N a T) :=
  representedTracialL4Symbol_inclusion N a ha _ _ _ T

/-- Choosing the sharper local bound produces the same continuous multiplier. -/
theorem representedTracialL4SymbolLocal_eq_global
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SymbolLocal (ι := ι) N a ha =
      representedTracialL4SymbolGlobalFinite (ι := ι) N a ha := by
  apply representedTracialL4Symbol_unique N a ha (finiteSchurTestNorm a)
    (finiteSchurTestNorm_freeBall_mem N a ha).1
    (freeWordBallSchur_globalFinite_bound N a (finiteSchurTestNorm_freeBall_mem N a ha))
  exact representedTracialL4SymbolLocal_inclusion N a ha

end Parcet.GroupTrace

namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exact supremum of the completed Fourier operator norms at all finite levels. -/
def representedTracialL4AmplifiedNorm
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖representedTracialL4SymbolLocal (ι := Fin k) N a ha‖))

theorem representedTracialL4NormValues_bddAbove
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    BddAbove (Set.range
      (fun k : ℕ => ‖representedTracialL4SymbolLocal (ι := Fin k) N a ha‖)) := by
  refine ⟨Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact representedTracialL4SymbolLocal_opNorm_le N a ha

theorem representedTracialL4SymbolLocal_le_amplifiedNorm
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (k : ℕ) :
    ‖representedTracialL4SymbolLocal (ι := Fin k) N a ha‖ ≤
      representedTracialL4AmplifiedNorm N a ha :=
  le_csSup (representedTracialL4NormValues_bddAbove N a ha) ⟨k, rfl⟩

theorem representedTracialL4AmplifiedNorm_nonneg
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    0 ≤ representedTracialL4AmplifiedNorm N a ha :=
  (norm_nonneg _).trans (representedTracialL4SymbolLocal_le_amplifiedNorm N a ha 0)

/-- The quantitative comparison at the level of exact concrete amplified norms. -/
theorem representedTracialL4AmplifiedNorm_le_localSchur
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4AmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a := by
  have hne : (Set.range (fun k : ℕ =>
      ‖representedTracialL4SymbolLocal (ι := Fin k) N a ha‖)).Nonempty :=
    ⟨_, ⟨0, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨k, rfl⟩
  exact representedTracialL4SymbolLocal_opNorm_le N a ha

/-- Local-to-global comparison, with the explicit D025 factor and no dimension factor. -/
theorem representedTracialL4AmplifiedNorm_le_globalSchur
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4AmplifiedNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * finiteSchurTestNorm a :=
  (representedTracialL4AmplifiedNorm_le_localSchur N a ha).trans
    (mul_le_mul_of_nonneg_left (freeBallSchurAmplifiedNorm_le_global N a ha)
      (Real.sqrt_nonneg _))

end Parcet.GroupTrace
