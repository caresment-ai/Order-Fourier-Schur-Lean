import Parcet.GroupTrace.TracialL4TraceDual
import Parcet.Recovery.SchurConjugation

/-!
# The completion of bounded trace functionals and its Fourier multiplier

On a separate copy of the represented algebra, use the exact norm of the
trace functional on L4. Its norm axioms follow from the injective,
conjugate-linear trace pairing. This is the trace-functional construction
of the tracial 4/3 core. The exact fractional-moment formula is proved in
`TracialFourThirdsMoment`; it is not a definitional renaming of the full Banach dual.

The conjugate-symbol transpose identity gives the finite-symbol multiplier
on this normed core and its completion, with the exact local amplified
Schur constant. No surjectivity onto the entire Banach dual is asserted.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

section Completion

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- A separate vector-space copy of the bounded represented algebra. -/
abbrev representedTracialFourThirdsCore (G : Type*) [Group G]
    (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  WithLp (4 / 3) (matrixActionRange (G := G) (ι := ι))

/-- The exact trace-functional norm on the copied core. -/
noncomputable instance representedTracialFourThirdsCoreNorm :
    Norm (representedTracialFourThirdsCore G ι) where
  norm X := ‖representedTracialL4TraceFunctional
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖

theorem representedTracialFourThirdsCore_norm
    (X : representedTracialFourThirdsCore G ι) :
    ‖X‖ = ‖representedTracialL4TraceFunctional
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖ := rfl

private def representedTracialFourThirdsNormCore :
    NormedSpace.Core ℂ (representedTracialFourThirdsCore G ι) where
  norm_nonneg X := by
    change 0 ≤ ‖representedTracialL4TraceFunctional
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖
    exact norm_nonneg _
  norm_smul c X := by
    change ‖representedTracialL4TraceFunctional
      (c • (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖ =
      ‖c‖ * ‖representedTracialL4TraceFunctional
        ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖
    rw [representedTracialL4TraceFunctional_smul]
    calc
      _ = ‖star c‖ * ‖representedTracialL4TraceFunctional
        ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖ :=
        norm_smul (star c) (representedTracialL4TraceFunctional
          ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X))
      _ = _ := by rw [norm_star]
  norm_triangle X Y := by
    change ‖representedTracialL4TraceFunctional
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X +
        (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y)‖ ≤ _
    rw [representedTracialL4TraceFunctional_add]
    exact norm_add_le _ _
  norm_eq_zero_iff X := by
    change ‖representedTracialL4TraceFunctional
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖ = 0 ↔
      (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X = 0
    rw [norm_eq_zero]
    constructor
    · intro h
      apply representedTracialL4TraceFunctional_injective
      rw [h, representedTracialL4TraceFunctional_zero]
    · intro h
      rw [h, representedTracialL4TraceFunctional_zero]

noncomputable instance representedTracialFourThirdsNormedAddCommGroup :
    NormedAddCommGroup (representedTracialFourThirdsCore G ι) :=
  NormedAddCommGroup.ofCore (representedTracialFourThirdsNormCore (G := G) (ι := ι))

noncomputable instance representedTracialFourThirdsNormedSpace :
    NormedSpace ℂ (representedTracialFourThirdsCore G ι) :=
  NormedSpace.ofCore (representedTracialFourThirdsNormCore (G := G) (ι := ι))

/-- The Banach completion of the trace-functional core. -/
abbrev representedTracialFourThirdsCompletion :=
  UniformSpace.Completion (representedTracialFourThirdsCore G ι)

theorem representedTracialFourThirdsCompletion_completeSpace :
    CompleteSpace (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  inferInstance

def representedTracialFourThirdsCoreToCompletion :
    representedTracialFourThirdsCore G ι →ₗᵢ[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  UniformSpace.Completion.toComplₗᵢ

theorem representedTracialFourThirdsCoreToCompletion_dense :
    DenseRange (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)) :=
  UniformSpace.Completion.denseRange_coe

def representedTracialFourThirdsInclusion
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))).symm Y :
    representedTracialFourThirdsCompletion (G := G) (ι := ι))

theorem representedTracialFourThirdsInclusion_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialFourThirdsInclusion Y‖ =
      ‖representedTracialL4TraceFunctional Y‖ := by
  rw [representedTracialFourThirdsInclusion, UniformSpace.Completion.norm_coe]
  rfl

theorem representedTracialFourThirdsInclusion_injective :
    Function.Injective (representedTracialFourThirdsInclusion (G := G) (ι := ι)) := by
  intro Y Z h
  apply (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))).symm.injective
  exact (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).injective h

end Completion

section FourierMultiplier

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem representedTracialL4SymbolLocal_transpose_traceFunctional
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha)
        (representedTracialL4TraceFunctional Y) =
      representedTracialL4TraceFunctional
        (representedFreeSymbolOutput N (fun g => star (a g)) Y) := by
  rw [representedTracialL4SymbolLocal_eq_global]
  exact representedTracialL4SymbolGlobalFinite_transpose_traceFunctional N a ha Y

/-- The complex-linear Fourier action transported to the trace-dual normed copy. -/
def representedTracialFourThirdsSymbolLinear (N : ℕ) (a : FreeGroup α → ℂ) :
    representedTracialFourThirdsCore (FreeGroup α) ι →ₗ[ℂ]
      representedTracialFourThirdsCore (FreeGroup α) ι :=
  (WithLp.linearEquiv (4 / 3) ℂ
    (matrixActionRange (G := FreeGroup α) (ι := ι))).symm.toLinearMap.comp
      ((representedFreeSymbolLinear (α := α) (ι := ι) N a).comp
        (WithLp.linearEquiv (4 / 3) ℂ
          (matrixActionRange (G := FreeGroup α) (ι := ι))).toLinearMap)

/-- The conjugate-symbol transpose identity yields the sharp local constant. -/
theorem representedTracialFourThirdsSymbolLinear_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (X : representedTracialFourThirdsCore (FreeGroup α) ι) :
    ‖representedTracialFourThirdsSymbolLinear (α := α) (ι := ι) N a X‖ ≤
      (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a) * ‖X‖ := by
  let Y := (WithLp.equiv (4 / 3) (matrixActionRange (G := FreeGroup α) (ι := ι))) X
  let b : FreeGroup α → ℂ := fun g => star (a g)
  have hb : ∀ g, N < g.toWord.length → b g = 0 := freeBallSymbol_conj_support N a ha
  have hconj : (fun g => star (b g)) = a := by
    funext g
    exact star_star (a g)
  have htrans := representedTracialL4SymbolLocal_transpose_traceFunctional N b hb Y
  rw [hconj] at htrans
  change ‖representedTracialL4TraceFunctional (representedFreeSymbolOutput N a Y)‖ ≤
    (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a) *
      ‖representedTracialL4TraceFunctional Y‖
  rw [← htrans]
  calc
    _ ≤ ‖banachTranspose (representedTracialL4SymbolLocal (ι := ι) N b hb)‖ *
        ‖representedTracialL4TraceFunctional Y‖ :=
      (banachTranspose (representedTracialL4SymbolLocal (ι := ι) N b hb)).le_opNorm _
    _ = ‖representedTracialL4SymbolLocal (ι := ι) N b hb‖ *
        ‖representedTracialL4TraceFunctional Y‖ := by rw [banachTranspose_opNorm]
    _ ≤ (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N b) *
        ‖representedTracialL4TraceFunctional Y‖ :=
      mul_le_mul_of_nonneg_right (representedTracialL4SymbolLocal_opNorm_le N b hb)
        (norm_nonneg _)
    _ = _ := by rw [show freeBallSchurAmplifiedNorm N b =
      freeBallSchurAmplifiedNorm N a from freeBallSchurAmplifiedNorm_conj N a]

def representedTracialFourThirdsSymbolCore
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsCore (FreeGroup α) ι →L[ℂ]
      representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι) :=
  ((representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)).toLinearMap.comp
    (representedTracialFourThirdsSymbolLinear (α := α) (ι := ι) N a)).mkContinuous
      (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a)
      (fun X => by
        change ‖representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)
          (representedTracialFourThirdsSymbolLinear (α := α) (ι := ι) N a X)‖ ≤ _
        rw [(representedTracialFourThirdsCoreToCompletion
          (G := FreeGroup α) (ι := ι)).norm_map]
        exact representedTracialFourThirdsSymbolLinear_bound N a ha X)

theorem representedTracialFourThirdsSymbolCore_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSymbolCore (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (freeBallSchurAmplifiedNorm_nonneg N a))
  intro X
  change ‖representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)
    (representedTracialFourThirdsSymbolLinear (α := α) (ι := ι) N a X)‖ ≤ _
  rw [(representedTracialFourThirdsCoreToCompletion
    (G := FreeGroup α) (ι := ι)).norm_map]
  exact representedTracialFourThirdsSymbolLinear_bound N a ha X

/-- The continuous multiplier on the Banach completion of the trace-dual core. -/
def representedTracialFourThirdsSymbol
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι) →L[ℂ]
      representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι) :=
  (representedTracialFourThirdsSymbolCore (ι := ι) N a ha).extend
    (representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)).isometry.isUniformInducing

theorem representedTracialFourThirdsSymbol_inclusion
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialFourThirdsSymbol (ι := ι) N a ha (representedTracialFourThirdsInclusion Y) =
      representedTracialFourThirdsInclusion (representedFreeSymbolOutput N a Y) :=
  ContinuousLinearMap.extend_eq
    (representedTracialFourThirdsSymbolCore (ι := ι) N a ha)
    (representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)).isometry.isUniformInducing
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := FreeGroup α) (ι := ι))).symm Y)

theorem representedTracialFourThirdsSymbol_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSymbol (ι := ι) N a ha‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallSchurAmplifiedNorm N a := by
  have hext := ContinuousLinearMap.opNorm_extend_le
    (representedTracialFourThirdsSymbolCore (ι := ι) N a ha)
    (representedTracialFourThirdsCoreToCompletion (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (N := 1) (fun X => by
      rw [NNReal.coe_one, one_mul]
      exact ((representedTracialFourThirdsCoreToCompletion
        (G := FreeGroup α) (ι := ι)).norm_map X).symm.le)
  have hnorm : ‖representedTracialFourThirdsSymbol (ι := ι) N a ha‖ ≤
      ‖representedTracialFourThirdsSymbolCore (ι := ι) N a ha‖ := by
    simpa only [NNReal.coe_one, one_mul, representedTracialFourThirdsSymbol] using hext
  exact hnorm.trans (representedTracialFourThirdsSymbolCore_opNorm_le N a ha)

end FourierMultiplier

end Parcet.GroupTrace
