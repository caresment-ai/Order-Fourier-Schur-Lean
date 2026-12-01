import Parcet.Recovery.KernelSchurCompletion
import Parcet.Recovery.LocalSchurNorm

/-!
# The global completed kernel norm equals the uniform finite Schur norm

The completion at size k has actual kernel index G × Fin k. Every finite
labelled test embeds isometrically at size n by i ↦ (w i, i), even when the
group labels repeat. This proves both directions of the global norm equality.
The result concerns the concrete completion of finite kernels, with no claim
about a separately constructed compact-operator or operator-space realization.
-/

noncomputable section

namespace Parcet.Recovery

variable {G : Type*} [Group G]

def kernelSchurAmplification (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (k : ℕ) :
    KernelSchattenFourCompletion (G × Fin k) →L[ℂ] KernelSchattenFourCompletion (G × Fin k) :=
  kernelSchur Prod.fst a hne

theorem kernelSchurAmplification_opNorm_le (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (k : ℕ) :
    ‖kernelSchurAmplification a hne k‖ ≤ finiteSchurTestNorm a :=
  kernelSchur_opNorm_le Prod.fst a hne

def kernelSchurAmplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖kernelSchurAmplification a hne k‖))

theorem kernelSchurNormValues_bddAbove (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    BddAbove (Set.range (fun k : ℕ => ‖kernelSchurAmplification a hne k‖)) := by
  refine ⟨finiteSchurTestNorm a, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact kernelSchurAmplification_opNorm_le a hne k

theorem kernelSchurAmplification_le_amplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (k : ℕ) :
    ‖kernelSchurAmplification a hne k‖ ≤ kernelSchurAmplifiedNorm a hne :=
  le_csSup (kernelSchurNormValues_bddAbove a hne) ⟨k, rfl⟩

theorem kernelSchurAmplifiedNorm_nonneg (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) : 0 ≤ kernelSchurAmplifiedNorm a hne :=
  (norm_nonneg _).trans (kernelSchurAmplification_le_amplifiedNorm a hne 0)

theorem kernelSchurAmplifiedNorm_le_finiteSchurTestNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    kernelSchurAmplifiedNorm a hne ≤ finiteSchurTestNorm a := by
  apply csSup_le (⟨_, ⟨0, rfl⟩⟩ :
    (Set.range (fun k : ℕ => ‖kernelSchurAmplification a hne k‖)).Nonempty)
  rintro _ ⟨k, rfl⟩
  exact kernelSchurAmplification_opNorm_le a hne k

def finiteSchurLabelEmbedding {A : Type*} (w : A → G) : A ↪ G × A where
  toFun i := (w i, i)
  inj' _ _ h := congrArg Prod.snd h

theorem finiteSectionSchur_bound_by_kernelAmplification (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ)
    (w : Fin n → G) (X : Matrix (Fin n) (Fin n) ℂ) :
    schattenFour (finiteSectionSchur w a X) ≤
      ‖kernelSchurAmplification a hne n‖ * schattenFour X := by
  let e := finiteSchurLabelEmbedding w
  have h := (kernelSchurAmplification a hne n).le_opNorm
    (kernelSchattenFourInclusion (finiteKernelFromMatrix e X))
  change ‖kernelSchur Prod.fst a hne
      (kernelSchattenFourInclusion (finiteKernelFromMatrix e X))‖ ≤ _ at h
  rw [kernelSchur_fromMatrix, kernelSchattenFourInclusion_fromMatrix_norm,
    kernelSchattenFourInclusion_fromMatrix_norm] at h
  exact h

theorem finiteSchurTestNorm_le_kernelSchurAmplifiedNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    finiteSchurTestNorm a ≤ kernelSchurAmplifiedNorm a hne := by
  apply finiteSchurTestNorm_le a
  refine ⟨kernelSchurAmplifiedNorm_nonneg a hne, ?_⟩
  intro n w X
  exact (finiteSectionSchur_bound_by_kernelAmplification a hne n w X).trans
    (mul_le_mul_of_nonneg_right (kernelSchurAmplification_le_amplifiedNorm a hne n)
      (schattenFour_nonneg X))

/-- Exact equality with the actual global completed Schur amplification norm. -/
theorem kernelSchurAmplifiedNorm_eq_finiteSchurTestNorm (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) :
    kernelSchurAmplifiedNorm a hne = finiteSchurTestNorm a :=
  le_antisymm (kernelSchurAmplifiedNorm_le_finiteSchurTestNorm a hne)
    (finiteSchurTestNorm_le_kernelSchurAmplifiedNorm a hne)

section FreeBall

variable {α : Type*} [Fintype α] [DecidableEq α]

def freeBallKernelSchurNorm (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  kernelSchurAmplifiedNorm a ⟨finiteSchurTestNorm a, finiteSchurTestNorm_freeBall_mem N a ha⟩

theorem freeBallKernelSchurNorm_eq (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallKernelSchurNorm N a ha = finiteSchurTestNorm a :=
  kernelSchurAmplifiedNorm_eq_finiteSchurTestNorm a _

theorem freeBallSchurAmplifiedNorm_le_kernelSchur (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallSchurAmplifiedNorm N a ≤ freeBallKernelSchurNorm N a ha := by
  rw [freeBallKernelSchurNorm_eq]
  exact freeBallSchurAmplifiedNorm_le_global N a ha

end FreeBall

end Parcet.Recovery
