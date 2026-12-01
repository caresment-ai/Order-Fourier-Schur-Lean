import Parcet.Recovery.KernelFourThirdSchurCompletion
import Parcet.Recovery.GlobalKernelSchurNorm

/-!
# The global four-thirds Schur norm on its own kernel completion

The supremum here is formed from actual operator norms on the separate
four-thirds completions. Isometric embeddings of repeated finite labels
prove equality with the actual finite four-thirds Schur test norm.
-/

noncomputable section

namespace Parcet.Recovery

variable {G : Type*} [Group G]

def kernelFourThirdSchurAmplification (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (k : ℕ) :
    KernelSchattenFourThirdCompletion (G × Fin k) →L[ℂ]
      KernelSchattenFourThirdCompletion (G × Fin k) :=
  kernelFourThirdSchur Prod.fst a hne

theorem kernelFourThirdSchurAmplification_opNorm_le (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (k : ℕ) :
    ‖kernelFourThirdSchurAmplification a hne k‖ ≤ finiteSchurFourThirdTestNorm a :=
  kernelFourThirdSchur_opNorm_le Prod.fst a hne

def kernelFourThirdSchurAmplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖kernelFourThirdSchurAmplification a hne k‖))

theorem kernelFourThirdSchurNormValues_bddAbove (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    BddAbove (Set.range (fun k : ℕ => ‖kernelFourThirdSchurAmplification a hne k‖)) := by
  refine ⟨finiteSchurFourThirdTestNorm a, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact kernelFourThirdSchurAmplification_opNorm_le a hne k

theorem kernelFourThirdSchurAmplification_le_amplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (k : ℕ) :
    ‖kernelFourThirdSchurAmplification a hne k‖ ≤ kernelFourThirdSchurAmplifiedNorm a hne :=
  le_csSup (kernelFourThirdSchurNormValues_bddAbove a hne) ⟨k, rfl⟩

theorem kernelFourThirdSchurAmplifiedNorm_nonneg (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    0 ≤ kernelFourThirdSchurAmplifiedNorm a hne :=
  (norm_nonneg _).trans (kernelFourThirdSchurAmplification_le_amplifiedNorm a hne 0)

theorem kernelFourThirdSchurAmplifiedNorm_le_finiteSchurFourThirdTestNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    kernelFourThirdSchurAmplifiedNorm a hne ≤ finiteSchurFourThirdTestNorm a := by
  apply csSup_le (⟨_, ⟨0, rfl⟩⟩ :
    (Set.range (fun k : ℕ => ‖kernelFourThirdSchurAmplification a hne k‖)).Nonempty)
  rintro _ ⟨k, rfl⟩
  exact kernelFourThirdSchurAmplification_opNorm_le a hne k

theorem finiteSectionSchurFourThird_bound_by_kernelAmplification (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ)
    (w : Fin n → G) (X : SchattenFourThirdSpace (Fin n)) :
    ‖finiteSectionSchurFourThirdContinuous w a X‖ ≤
      ‖kernelFourThirdSchurAmplification a hne n‖ * ‖X‖ := by
  let e := finiteSchurLabelEmbedding w
  have h := (kernelFourThirdSchurAmplification a hne n).le_opNorm
    (kernelSchattenFourThirdInclusion
      (finiteKernelFromMatrix e (schattenFourThirdSpaceLinearEquiv X)))
  change ‖kernelFourThirdSchur Prod.fst a hne
      (kernelSchattenFourThirdInclusion
        (finiteKernelFromMatrix e (schattenFourThirdSpaceLinearEquiv X)))‖ ≤ _ at h
  rw [kernelFourThirdSchur_fromMatrix, kernelSchattenFourThirdInclusion_fromMatrix_norm,
    kernelSchattenFourThirdInclusion_fromMatrix_norm] at h
  exact h

theorem finiteSchurFourThirdTestNorm_le_kernelFourThirdSchurAmplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    finiteSchurFourThirdTestNorm a ≤ kernelFourThirdSchurAmplifiedNorm a hne := by
  apply finiteSchurFourThirdTestNorm_le a
  refine ⟨kernelFourThirdSchurAmplifiedNorm_nonneg a hne, ?_⟩
  intro n w X
  exact (finiteSectionSchurFourThird_bound_by_kernelAmplification a hne n w X).trans
    (mul_le_mul_of_nonneg_right
      (kernelFourThirdSchurAmplification_le_amplifiedNorm a hne n) (norm_nonneg X))

/-- A proved equality between actual completed operator norms and finite tests. -/
theorem kernelFourThirdSchurAmplifiedNorm_eq_finiteSchurFourThirdTestNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    kernelFourThirdSchurAmplifiedNorm a hne = finiteSchurFourThirdTestNorm a :=
  le_antisymm (kernelFourThirdSchurAmplifiedNorm_le_finiteSchurFourThirdTestNorm a hne)
    (finiteSchurFourThirdTestNorm_le_kernelFourThirdSchurAmplifiedNorm a hne)

theorem kernelFourThirdSchurAmplifiedNorm_eq_kernelSchurAmplifiedNorm (a : G → ℂ)
    (hq : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (h4 : (finiteSchurUpperBounds a).Nonempty) :
    kernelFourThirdSchurAmplifiedNorm a hq = kernelSchurAmplifiedNorm a h4 := by
  rw [kernelFourThirdSchurAmplifiedNorm_eq_finiteSchurFourThirdTestNorm,
    finiteSchurFourThirdTestNorm_eq, kernelSchurAmplifiedNorm_eq_finiteSchurTestNorm]

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem freeBallFourThirdSchurBounds_nonempty (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    (finiteSchurFourThirdUpperBounds a).Nonempty := by
  rw [finiteSchurFourThirdUpperBounds_eq]
  exact ⟨finiteSchurTestNorm a, finiteSchurTestNorm_freeBall_mem N a ha⟩

def freeBallKernelFourThirdSchurNorm (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  kernelFourThirdSchurAmplifiedNorm a (freeBallFourThirdSchurBounds_nonempty N a ha)

theorem freeBallKernelFourThirdSchurNorm_eq (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallKernelFourThirdSchurNorm N a ha = finiteSchurFourThirdTestNorm a :=
  kernelFourThirdSchurAmplifiedNorm_eq_finiteSchurFourThirdTestNorm a _

theorem freeBallSchurFourThirdAmplifiedNorm_le_kernelSchur (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallSchurFourThirdAmplifiedNorm N a ≤ freeBallKernelFourThirdSchurNorm N a ha := by
  rw [freeBallKernelFourThirdSchurNorm_eq]
  exact freeBallSchurFourThirdAmplifiedNorm_le_global N a ha

end FreeBall

end Parcet.Recovery
