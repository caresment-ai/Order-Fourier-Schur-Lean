import Parcet.Recovery.SchattenFourThirdSpace

/-!
# Exact Schur transpose norms on the finite trace-dual matrix spaces

The sesquilinear trace pairing represents every continuous S4 functional.
Consequently the concrete Schur map on the four-thirds matrix carrier has
exactly the norm of the conjugate-symbol S4 map. Taking all amplification
sizes preserves this equality. The matrix fractional-moment formula is
proved separately in `SchattenFourThirdFormula`.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis

variable {G A : Type*} [Group G] [Fintype A]

theorem schattenFourTraceFunctional_schur
    (w : A → G) (a : G → ℂ) (Y : Matrix A A ℂ) :
    schattenFourTraceFunctional (finiteSectionSchur w a Y) =
      banachTranspose (finiteSectionSchurContinuous w (fun g => star (a g)))
        (schattenFourTraceFunctional Y) := by
  ext X
  simp only [banachTranspose_apply, schattenFourTraceFunctional_sum,
    finiteSectionSchurContinuous_matrix, finiteSectionSchur, star_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def finiteSectionSchurFourThirdLinear (w : A → G) (a : G → ℂ) :
    SchattenFourThirdSpace A →ₗ[ℂ] SchattenFourThirdSpace A where
  toFun X := (schattenFourThirdSpaceLinearEquiv (A := A)).symm
    (finiteSectionSchur w a (schattenFourThirdSpaceLinearEquiv X))
  map_add' X Y := by
    apply (schattenFourThirdSpaceLinearEquiv (A := A)).injective
    ext i j
    simp [finiteSectionSchur, mul_add]
  map_smul' c X := by
    apply (schattenFourThirdSpaceLinearEquiv (A := A)).injective
    ext i j
    simp [finiteSectionSchur, mul_left_comm]

def finiteSectionSchurFourThirdContinuous (w : A → G) (a : G → ℂ) :
    SchattenFourThirdSpace A →L[ℂ] SchattenFourThirdSpace A :=
  LinearMap.toContinuousLinearMap (finiteSectionSchurFourThirdLinear w a)

theorem finiteSectionSchurFourThirdContinuous_matrix
    (w : A → G) (a : G → ℂ) (X : SchattenFourThirdSpace A) :
    schattenFourThirdSpaceLinearEquiv (finiteSectionSchurFourThirdContinuous w a X) =
      finiteSectionSchur w a (schattenFourThirdSpaceLinearEquiv X) := rfl

theorem finiteSectionSchurFourThirdContinuous_opNorm_le_conj
    (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurFourThirdContinuous w a‖ ≤
      ‖finiteSectionSchurContinuous w (fun g => star (a g))‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  change ‖schattenFourTraceFunctional
      (finiteSectionSchur w a (schattenFourThirdSpaceLinearEquiv X))‖ ≤
    ‖finiteSectionSchurContinuous w (fun g => star (a g))‖ *
      ‖schattenFourTraceFunctional (schattenFourThirdSpaceLinearEquiv X)‖
  rw [schattenFourTraceFunctional_schur]
  simpa only [banachTranspose_opNorm] using
    (banachTranspose (finiteSectionSchurContinuous w (fun g => star (a g)))).le_opNorm
      (schattenFourTraceFunctional (schattenFourThirdSpaceLinearEquiv X))

/-- Surjectivity of the finite trace pairing gives equality, not only a transpose bound. -/
theorem finiteSectionSchurFourThirdContinuous_opNorm_eq_conj
    (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurFourThirdContinuous w a‖ =
      ‖finiteSectionSchurContinuous w (fun g => star (a g))‖ := by
  apply le_antisymm (finiteSectionSchurFourThirdContinuous_opNorm_le_conj w a)
  rw [← banachTranspose_opNorm (finiteSectionSchurContinuous w (fun g => star (a g)))]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  obtain ⟨Y, rfl⟩ := schattenFourTraceFunctional_surjective f
  rw [← schattenFourTraceFunctional_schur]
  exact (finiteSectionSchurFourThirdContinuous w a).le_opNorm
    ((schattenFourThirdSpaceLinearEquiv (A := A)).symm Y)

/-- Entrywise conjugation removes the conjugated symbol without changing its norm. -/
theorem finiteSectionSchurFourThirdContinuous_opNorm_eq
    (w : A → G) (a : G → ℂ) :
    ‖finiteSectionSchurFourThirdContinuous w a‖ = ‖finiteSectionSchurContinuous w a‖ := by
  rw [finiteSectionSchurFourThirdContinuous_opNorm_eq_conj,
    finiteSectionSchurContinuous_conj_opNorm]

def localSchurFourThirdAmplification (w : A → G) (a : G → ℂ)
    (ι : Type*) [Fintype ι] :
    SchattenFourThirdSpace (A × ι) →L[ℂ] SchattenFourThirdSpace (A × ι) :=
  finiteSectionSchurFourThirdContinuous (fun u : A × ι => w u.1) a

theorem localSchurFourThirdAmplification_opNorm_eq
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖localSchurFourThirdAmplification w a ι‖ = ‖localSchurAmplification w a ι‖ :=
  finiteSectionSchurFourThirdContinuous_opNorm_eq _ a

def localSchurFourThirdAmplifiedNorm (w : A → G) (a : G → ℂ) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖localSchurFourThirdAmplification w a (Fin k)‖))

theorem localSchurFourThirdAmplifiedNorm_eq (w : A → G) (a : G → ℂ) :
    localSchurFourThirdAmplifiedNorm w a = localSchurAmplifiedNorm w a := by
  simp only [localSchurFourThirdAmplifiedNorm, localSchurAmplifiedNorm,
    localSchurNormValues, localSchurFourThirdAmplification_opNorm_eq]

theorem localSchurFourThirdAmplification_bound
    (w : A → G) (a : G → ℂ) {ι : Type*} [Fintype ι]
    (X : SchattenFourThirdSpace (A × ι)) :
    ‖localSchurFourThirdAmplification w a ι X‖ ≤
      localSchurFourThirdAmplifiedNorm w a * ‖X‖ := by
  rw [localSchurFourThirdAmplifiedNorm_eq]
  exact ((localSchurFourThirdAmplification w a ι).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right
      ((localSchurFourThirdAmplification_opNorm_eq w a ι).trans_le
        (localSchurAmplification_opNorm_le_all w a ι)) (norm_nonneg X))

end Parcet.Recovery

namespace Parcet.Recovery

section Global

variable {G : Type*} [Group G]

/-- The global finite-test bounds for the actual four-thirds matrix maps. -/
def finiteSchurFourThirdUpperBounds (a : G → ℂ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∀ (n : ℕ) (w : Fin n → G) (X : SchattenFourThirdSpace (Fin n)),
    ‖finiteSectionSchurFourThirdContinuous w a X‖ ≤ D * ‖X‖}

/-- Exact finite-level duality identifies the entire admissible-bound sets. -/
theorem finiteSchurFourThirdUpperBounds_eq (a : G → ℂ) :
    finiteSchurFourThirdUpperBounds a = finiteSchurUpperBounds a := by
  ext D
  constructor
  · intro hD
    refine ⟨hD.1, ?_⟩
    intro n w
    apply (finiteSectionSchurContinuous_opNorm_le_iff w a hD.1).mp
    rw [← finiteSectionSchurFourThirdContinuous_opNorm_eq]
    exact ContinuousLinearMap.opNorm_le_bound _ hD.1 (hD.2 n w)
  · intro hD
    refine ⟨hD.1, ?_⟩
    intro n w X
    have hnorm : ‖finiteSectionSchurFourThirdContinuous w a‖ ≤ D := by
      rw [finiteSectionSchurFourThirdContinuous_opNorm_eq]
      exact (finiteSectionSchurContinuous_opNorm_le_iff w a hD.1).mpr (hD.2 n w)
    exact ((finiteSectionSchurFourThirdContinuous w a).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg X))

def finiteSchurFourThirdTestNorm (a : G → ℂ) : ℝ :=
  sInf (finiteSchurFourThirdUpperBounds a)

theorem finiteSchurFourThirdTestNorm_eq (a : G → ℂ) :
    finiteSchurFourThirdTestNorm a = finiteSchurTestNorm a := by
  simp only [finiteSchurFourThirdTestNorm, finiteSchurTestNorm,
    finiteSchurFourThirdUpperBounds_eq]

end Global

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

def freeBallSchurFourThirdAmplifiedNorm (N : ℕ) (a : FreeGroup α → ℂ) : ℝ :=
  localSchurFourThirdAmplifiedNorm (fun g : FreeWordBall α N => g.val) a

theorem freeBallSchurFourThirdAmplifiedNorm_eq (N : ℕ) (a : FreeGroup α → ℂ) :
    freeBallSchurFourThirdAmplifiedNorm N a = freeBallSchurAmplifiedNorm N a :=
  localSchurFourThirdAmplifiedNorm_eq _ a

theorem freeBallSchurFourThirdAmplifiedNorm_le_global
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallSchurFourThirdAmplifiedNorm N a ≤ finiteSchurFourThirdTestNorm a := by
  rw [freeBallSchurFourThirdAmplifiedNorm_eq, finiteSchurFourThirdTestNorm_eq]
  exact freeBallSchurAmplifiedNorm_le_global N a ha

end FreeBall

end Parcet.Recovery
