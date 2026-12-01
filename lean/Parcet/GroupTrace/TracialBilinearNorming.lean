import Parcet.GroupTrace.TracialFourThirdsTraceEmbedding

/-!
# The completed tracial pairing is norming in both variables

The isometric q-to-L4-dual embedding has an actual flipped continuous
bilinear map. The cubic fourth-moment witness proves that its restriction
to the bounded L4 core has the exact L4 norm; density gives the same on
the L4 completion. Thus both directions are linear isometries into the
opposite Banach duals, with no dual-surjectivity assertion.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance tracialBilinearNormingSpectralOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrder _
local instance tracialBilinearNormingStarOrderedRing :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing _

/-- The same completed trace pairing, with its L4 variable first. -/
def representedTracialL4BilinearTraceMap :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      NormedSpace.Dual ℂ
        (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (representedTracialFourThirdsTraceMap (G := G) (ι := ι)).flip

theorem representedTracialL4BilinearTraceMap_apply
    (x : representedTracialL4Completion (G := G) (ι := ι))
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialL4BilinearTraceMap (G := G) (ι := ι) x y =
      representedTracialFourThirdsTraceMap (G := G) (ι := ι) y x := rfl

theorem representedTracialL4BilinearTraceMap_norm_le
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖representedTracialL4BilinearTraceMap (G := G) (ι := ι) x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro y
  rw [representedTracialL4BilinearTraceMap_apply]
  calc
    _ ≤ ‖representedTracialFourThirdsTraceMap (G := G) (ι := ι) y‖ * ‖x‖ :=
      (representedTracialFourThirdsTraceMap (G := G) (ι := ι) y).le_opNorm x
    _ = ‖x‖ * ‖y‖ := by rw [representedTracialFourThirdsTraceMap_norm, mul_comm]

/-- The cubic witness makes the bounded L4 core normed by actual q elements. -/
theorem representedTracialFourthRoot_le_bilinearTraceMap_norm
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot X ≤
      ‖representedTracialL4BilinearTraceMap (G := G) (ι := ι)
        (representedTracialL4Inclusion X)‖ := by
  apply fourth_root_bound_of_dual_pairing
    (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι)) X
    ‖representedTracialL4BilinearTraceMap (G := G) (ι := ι)
      (representedTracialL4Inclusion X)‖ (norm_nonneg _)
  intro Z
  have h := (representedTracialL4BilinearTraceMap (G := G) (ι := ι)
    (representedTracialL4Inclusion X)).le_opNorm (representedTracialFourThirdsInclusion Z)
  rw [representedTracialL4BilinearTraceMap_apply,
    representedTracialFourThirdsTraceMap_inclusion_apply,
    representedTracialFourThirdsInclusion_norm_moment] at h
  change ‖representedTrace (X * Z)‖ ≤ _
  calc
    _ = ‖representedTrace (Z * X)‖ := congrArg norm (representedTrace_mul X Z)
    _ ≤ ‖representedTracialL4BilinearTraceMap (G := G) (ι := ι)
        (representedTracialL4Inclusion X)‖ * representedTracialFourThirdsRoot Z := h
    _ = _ := by
      rw [← representedTracialFourThirdsRoot_star Z]
      simp only [representedTracialFourThirdsRoot, representedTracialFourThirdsMoment, star_star]
      ring

/-- Both completed variables have exactly the operator norm supplied by the pairing. -/
theorem representedTracialL4BilinearTraceMap_norm
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖representedTracialL4BilinearTraceMap (G := G) (ι := ι) x‖ = ‖x‖ := by
  apply le_antisymm (representedTracialL4BilinearTraceMap_norm_le x)
  apply isClosed_property
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_le continuous_norm
      (representedTracialL4BilinearTraceMap (G := G) (ι := ι)).continuous.norm) _ x
  intro Z
  let X := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) Z
  change ‖representedTracialL4Inclusion X‖ ≤ _
  rw [representedTracialL4Inclusion_norm]
  exact representedTracialFourthRoot_le_bilinearTraceMap_norm X

/-- The reverse embedding is again an isometry, without assuming reflexivity. -/
def representedTracialL4BilinearTraceEmbedding :
    representedTracialL4Completion (G := G) (ι := ι) →ₗᵢ[ℂ]
      NormedSpace.Dual ℂ
        (representedTracialFourThirdsCompletion (G := G) (ι := ι)) where
  toLinearMap := (representedTracialL4BilinearTraceMap (G := G) (ι := ι)).toLinearMap
  norm_map' := representedTracialL4BilinearTraceMap_norm

theorem representedTracialL4BilinearTraceMap_injective :
    Function.Injective (representedTracialL4BilinearTraceMap (G := G) (ι := ι)) :=
  (representedTracialL4BilinearTraceEmbedding (G := G) (ι := ι)).injective

end Parcet.GroupTrace
