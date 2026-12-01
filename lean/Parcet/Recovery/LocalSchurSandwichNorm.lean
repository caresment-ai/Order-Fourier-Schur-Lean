import Parcet.Recovery.LocalSchurNorm
import Parcet.Recovery.SchattenFourSandwich

/-!
# Exact local Schur norms on the finite S8--S4 sandwich spaces

The Schur action is a continuous linear map on each concrete finite
sandwich normed space. Its operator norms have a bounded supremum over
all finite block sizes, controlled by the corresponding S4 supremum.
Every finite block size is controlled by this exact sandwich supremum.

These are norms of actual maps on the stated sandwich carriers. No
Ruan direct-sum axiom or canonical operator-space identification is
assumed or asserted.
-/

noncomputable section

namespace Parcet.Recovery

section FiniteMaps

variable {G A : Type*} [Group G] [Fintype A]

/-- The entrywise Schur map on the concrete finite sandwich carrier. -/
def finiteSectionSchurSandwichLinear (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    SchattenFourSandwichSpace A ι →ₗ[ℂ] SchattenFourSandwichSpace A ι where
  toFun X := (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).symm
    (finiteSectionSchur (fun u : A × ι => w u.1) a
      (schattenFourSandwichSpaceLinearEquiv X))
  map_add' X Y := by
    apply (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).injective
    ext i j
    simp [finiteSectionSchur, mul_add]
  map_smul' c X := by
    apply (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).injective
    ext i j
    simp [finiteSectionSchur, mul_left_comm]

/-- Finite dimension supplies continuity for every symbol. -/
def finiteSectionSchurSandwichContinuous (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    SchattenFourSandwichSpace A ι →L[ℂ] SchattenFourSandwichSpace A ι :=
  LinearMap.toContinuousLinearMap (finiteSectionSchurSandwichLinear w a ι)

theorem finiteSectionSchurSandwichContinuous_matrix
    (w : A → G) (a : G → ℂ) {ι : Type*} [Fintype ι]
    (X : SchattenFourSandwichSpace A ι) :
    schattenFourSandwichSpaceLinearEquiv (finiteSectionSchurSandwichContinuous w a ι X) =
      finiteSectionSchur (fun u : A × ι => w u.1) a
        (schattenFourSandwichSpaceLinearEquiv X) := rfl

theorem finiteSectionSchurSandwichContinuous_norm_apply
    (w : A → G) (a : G → ℂ) {ι : Type*} [Fintype ι]
    (X : SchattenFourSandwichSpace A ι) :
    ‖finiteSectionSchurSandwichContinuous w a ι X‖ =
      schattenFourSandwichNorm (finiteSectionSchur (fun u : A × ι => w u.1) a
        (schattenFourSandwichSpaceLinearEquiv X)) := rfl

theorem finiteSectionSchurSandwichContinuous_opNorm_le_iff
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] {D : ℝ} (hD : 0 ≤ D) :
    ‖finiteSectionSchurSandwichContinuous w a ι‖ ≤ D ↔
      ∀ X : Matrix (A × ι) (A × ι) ℂ,
        schattenFourSandwichNorm (finiteSectionSchur (fun u : A × ι => w u.1) a X) ≤
          D * schattenFourSandwichNorm X := by
  constructor
  · intro h X
    have hx := (finiteSectionSchurSandwichContinuous w a ι).le_opNorm
      ((schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).symm X)
    exact hx.trans (mul_le_mul_of_nonneg_right h (schattenFourSandwichNorm_nonneg X))
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro X
    exact h (schattenFourSandwichSpaceLinearEquiv X)

/-- Sandwich naturality transfers the actual S4 operator norm at the same block size. -/
theorem finiteSectionSchurSandwichContinuous_opNorm_le_schattenFour
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖finiteSectionSchurSandwichContinuous w a ι‖ ≤ ‖localSchurAmplification w a ι‖ := by
  apply (finiteSectionSchurSandwichContinuous_opNorm_le_iff w a ι (norm_nonneg _)).mpr
  apply finiteSectionSchur_sandwich_bound w a _ (norm_nonneg _)
  intro Z
  exact (localSchurAmplification w a ι).le_opNorm
    ((schattenFourSpaceLinearEquiv (ι := A × ι) (κ := A × ι)).symm Z)

end FiniteMaps

section LocalAmplifications

variable {G A : Type*} [Group G] [Fintype A]

/-- The concrete Schur amplification on the finite sandwich space. -/
def localSchurSandwichAmplification (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    SchattenFourSandwichSpace A ι →L[ℂ] SchattenFourSandwichSpace A ι :=
  finiteSectionSchurSandwichContinuous w a ι

theorem localSchurSandwichAmplification_opNorm_le_schattenFour
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖localSchurSandwichAmplification w a ι‖ ≤ ‖localSchurAmplification w a ι‖ :=
  finiteSectionSchurSandwichContinuous_opNorm_le_schattenFour w a ι

/-- Actual operator norms at all finite block sizes. -/
def localSchurSandwichNormValues (w : A → G) (a : G → ℂ) : Set ℝ :=
  Set.range (fun k : ℕ => ‖localSchurSandwichAmplification w a (Fin k)‖)

theorem localSchurSandwichNormValues_nonempty (w : A → G) (a : G → ℂ) :
    (localSchurSandwichNormValues w a).Nonempty :=
  ⟨_, ⟨0, rfl⟩⟩

theorem localSchurSandwichNormValues_bddAbove (w : A → G) (a : G → ℂ) :
    BddAbove (localSchurSandwichNormValues w a) := by
  refine ⟨localSchurAmplifiedNorm w a, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (localSchurSandwichAmplification_opNorm_le_schattenFour w a (Fin k)).trans
    (localSchurAmplification_opNorm_le w a k)

/-- Supremum of the operator norms of the actual finite sandwich Schur maps. -/
def localSchurSandwichAmplifiedNorm (w : A → G) (a : G → ℂ) : ℝ :=
  sSup (localSchurSandwichNormValues w a)

theorem localSchurSandwichAmplification_opNorm_le
    (w : A → G) (a : G → ℂ) (k : ℕ) :
    ‖localSchurSandwichAmplification w a (Fin k)‖ ≤ localSchurSandwichAmplifiedNorm w a :=
  le_csSup (localSchurSandwichNormValues_bddAbove w a) ⟨k, rfl⟩

theorem localSchurSandwichAmplifiedNorm_nonneg (w : A → G) (a : G → ℂ) :
    0 ≤ localSchurSandwichAmplifiedNorm w a :=
  (norm_nonneg _).trans (localSchurSandwichAmplification_opNorm_le w a 0)

/-- The exact least common bound on all finite sandwich amplifications. -/
theorem localSchurSandwichAmplifiedNorm_le_iff (w : A → G) (a : G → ℂ) {D : ℝ} :
    localSchurSandwichAmplifiedNorm w a ≤ D ↔
      ∀ k : ℕ, ‖localSchurSandwichAmplification w a (Fin k)‖ ≤ D := by
  constructor
  · intro h k
    exact (localSchurSandwichAmplification_opNorm_le w a k).trans h
  · intro h
    apply csSup_le (localSchurSandwichNormValues_nonempty w a)
    rintro _ ⟨k, rfl⟩
    exact h k

theorem localSchurSandwichAmplifiedNorm_le_schattenFour (w : A → G) (a : G → ℂ) :
    localSchurSandwichAmplifiedNorm w a ≤ localSchurAmplifiedNorm w a := by
  apply (localSchurSandwichAmplifiedNorm_le_iff w a).mpr
  intro k
  exact (localSchurSandwichAmplification_opNorm_le_schattenFour w a (Fin k)).trans
    (localSchurAmplification_opNorm_le w a k)

theorem localSchurSandwichAmplifiedNorm_bound (w : A → G) (a : G → ℂ)
    (k : ℕ) (X : Matrix (A × Fin k) (A × Fin k) ℂ) :
    schattenFourSandwichNorm (finiteSectionSchur (fun u : A × Fin k => w u.1) a X) ≤
      localSchurSandwichAmplifiedNorm w a * schattenFourSandwichNorm X :=
  (finiteSectionSchurSandwichContinuous_opNorm_le_iff w a (Fin k)
    (localSchurSandwichAmplifiedNorm_nonneg w a)).mp
      (localSchurSandwichAmplification_opNorm_le w a k) X

theorem localSchurSandwichAmplifiedNorm_le_finiteSchurTestNorm
    (w : A → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty) :
    localSchurSandwichAmplifiedNorm w a ≤ finiteSchurTestNorm a :=
  (localSchurSandwichAmplifiedNorm_le_schattenFour w a).trans
    (localSchurAmplifiedNorm_le_finiteSchurTestNorm w a hne)

end LocalAmplifications

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exact local sandwich Schur norm on the free word ball. -/
def freeBallSchurSandwichAmplifiedNorm (N : ℕ) (a : FreeGroup α → ℂ) : ℝ :=
  localSchurSandwichAmplifiedNorm (fun g : FreeWordBall α N => g.val) a

theorem freeBallSchurSandwichAmplifiedNorm_nonneg (N : ℕ) (a : FreeGroup α → ℂ) :
    0 ≤ freeBallSchurSandwichAmplifiedNorm N a :=
  localSchurSandwichAmplifiedNorm_nonneg _ a

theorem freeBallSchurSandwichAmplifiedNorm_le_schattenFour
    (N : ℕ) (a : FreeGroup α → ℂ) :
    freeBallSchurSandwichAmplifiedNorm N a ≤ freeBallSchurAmplifiedNorm N a :=
  localSchurSandwichAmplifiedNorm_le_schattenFour _ a

theorem freeWordBallSchur_sandwichAmplified_bound
    (N : ℕ) (a : FreeGroup α → ℂ) (k : ℕ)
    (X : Matrix (FreeWordBall α N × Fin k) (FreeWordBall α N × Fin k) ℂ) :
    schattenFourSandwichNorm (freeWordBallSchur N a X) ≤
      freeBallSchurSandwichAmplifiedNorm N a * schattenFourSandwichNorm X :=
  localSchurSandwichAmplifiedNorm_bound _ a k X

theorem freeBallSchurSandwichAmplifiedNorm_le_global
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallSchurSandwichAmplifiedNorm N a ≤ finiteSchurTestNorm a :=
  (freeBallSchurSandwichAmplifiedNorm_le_schattenFour N a).trans
    (freeBallSchurAmplifiedNorm_le_global N a ha)

end FreeBall

end Parcet.Recovery
