import Parcet.GroupTrace.TracialFourthMarginalFactorization
import Parcet.GroupTrace.TracialL4SandwichMultiplier

/-!
# Exact Fourier norms in the tracial L4 and sandwich carriers

Marginal factorization gives the inverse norm comparison on the bounded
core. Continuity and density transfer it to the actual L4 completion.
Scalar naturality then identifies the Fourier operator norms at every
finite level and their suprema.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery Filter Topology

theorem representedTracialL4_naturalMap_core_bound_of_sandwich
    {G H ι : Type*} [Group G] [DecidableEq G] [Group H] [DecidableEq H]
    [Fintype ι] [DecidableEq ι]
    (T : representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := H) (ι := ι))
    (D : ℝ) (hD : 0 ≤ D)
    (hnatural : ∀ (L R : Matrix ι ι ℂ) (x : representedTracialL4Completion (G := G) (ι := ι)),
      T (representedTracialL4ScalarSandwich (G := G) L R x) =
        representedTracialL4ScalarSandwich (G := H) L R (T x))
    (hbound : ∀ x, representedTracialL4SandwichNorm (G := H) (T x) ≤
      D * representedTracialL4SandwichNorm (G := G) x)
    (S : matrixActionRange (G := G) (ι := ι)) :
    ‖T (representedTracialL4Inclusion S)‖ ≤ D * representedTracialFourthRoot S := by
  have ht := ((representedPartialTraceEighthWeight_normProduct_tendsto S).const_mul D).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let a := representedPartialTraceLeftEighthWeight S δ
  let b := representedPartialTraceRightEighthWeight S δ
  let U := representedTracialL4Inclusion (representedPartialTraceNormalizedFourth S δ)
  have hU : representedTracialL4SandwichNorm (G := H) (T U) ≤ D := by
    exact (hbound U).trans ((mul_le_mul_of_nonneg_left
      (representedPartialTraceNormalizedFourth_sandwichNorm_le S hδ) hD).trans_eq (mul_one D))
  have hTX : T (representedTracialL4Inclusion S) =
      representedTracialL4ScalarSandwich (G := H) a b (T U) := by
    calc
      _ = T (representedTracialL4ScalarSandwich (G := G) a b U) :=
        congrArg T (representedPartialTraceNormalizedFourth_completed_reconstruction S hδ).symm
      _ = _ := hnatural a b U
  calc
    ‖T (representedTracialL4Inclusion S)‖ =
        ‖representedTracialL4ScalarSandwich (G := H) a b (T U)‖ := by rw [hTX]
    _ ≤ representedTracialL4SandwichNorm (G := H) (T U) * schattenEight a * schattenEight b :=
      representedTracialL4SandwichNorm_bound (G := H) (T U) a b
    _ ≤ D * schattenEight a * schattenEight b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU (schattenEight_nonneg a)) (schattenEight_nonneg b)
    _ = D * (schattenEight (representedPartialTraceLeftEighthWeight S δ) *
        schattenEight (representedPartialTraceRightEighthWeight S δ)) := by ring

theorem representedTracialL4_naturalMap_opNorm_le_of_sandwich
    {G H ι : Type*} [Group G] [DecidableEq G] [Group H] [DecidableEq H]
    [Fintype ι] [DecidableEq ι]
    (T : representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := H) (ι := ι))
    (D : ℝ) (hD : 0 ≤ D)
    (hnatural : ∀ (L R : Matrix ι ι ℂ) (x : representedTracialL4Completion (G := G) (ι := ι)),
      T (representedTracialL4ScalarSandwich (G := G) L R x) =
        representedTracialL4ScalarSandwich (G := H) L R (T x))
    (hbound : ∀ x, representedTracialL4SandwichNorm (G := H) (T x) ≤
      D * representedTracialL4SandwichNorm (G := G) x) :
    ‖T‖ ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound T hD
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm))
  intro X
  let S := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X
  change ‖T (representedTracialL4Inclusion S)‖ ≤ D * ‖representedTracialL4Inclusion S‖
  rw [representedTracialL4Inclusion_norm]
  exact representedTracialL4_naturalMap_core_bound_of_sandwich T D hD hnatural hbound S

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem representedTracialL4SandwichSymbol_opNorm_eq_L4
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialL4SandwichSymbol (ι := ι) N a ha‖ =
      ‖representedTracialL4SymbolLocal (ι := ι) N a ha‖ := by
  apply le_antisymm (representedTracialL4SandwichSymbol_opNorm_le_L4 N a ha)
  apply representedTracialL4_naturalMap_opNorm_le_of_sandwich
    (representedTracialL4SymbolLocal (ι := ι) N a ha)
    ‖representedTracialL4SandwichSymbol (ι := ι) N a ha‖ (norm_nonneg _)
  · exact representedTracialL4SymbolLocal_scalarSandwich N a ha
  · intro x
    exact (representedTracialL4SandwichSymbol (ι := ι) N a ha).le_opNorm
      ((representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := ι)).symm x)

omit [Fintype ι] [DecidableEq ι] in
theorem representedTracialL4SandwichAmplifiedNorm_eq_L4
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedTracialL4SandwichAmplifiedNorm N a ha = representedTracialL4AmplifiedNorm N a ha := by
  unfold representedTracialL4SandwichAmplifiedNorm representedTracialL4AmplifiedNorm
  simp_rw [representedTracialL4SandwichSymbol_opNorm_eq_L4]

end Parcet.GroupTrace
