import Parcet.Analysis.NormingDualSurjectivity
import Parcet.GroupTrace.TracialL4Smoothness
import Parcet.GroupTrace.TracialBilinearNorming

/-!
# The actual tracial four-thirds completion is the entire L4 Banach dual

The previously constructed bilinear trace embedding is already isometric and
norming in the reverse variable. The proved quadratic smoothness of the actual
L4 completion now makes its closed range all of the continuous dual. Thus every
continuous functional has one and only one completed trace density, with exactly
the same norm. The construction works at every finite tracial matrix level,
including the empty level.

This is ordinary Banach duality. Identification of the canonical operator-space
matrix norms remains a separate theorem, and is not built into this equivalence.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- Every continuous L4 functional is a completed bilinear trace density. -/
theorem representedTracialFourThirdsTraceEmbedding_surjective :
    Function.Surjective (representedTracialFourThirdsTraceEmbedding (G := G) (ι := ι)) := by
  apply norming_isometry_surjective_of_quadratic_smoothness
    (representedTracialFourThirdsTraceEmbedding (G := G) (ι := ι))
  · intro x
    exact representedTracialL4BilinearTraceMap_norm x
  · exact representedTracialL4Completion_quadratic_smoothness

/-- The concrete continuous trace map, not just an abstract isometry, is onto. -/
theorem representedTracialFourThirdsTraceMap_surjective :
    Function.Surjective (representedTracialFourThirdsTraceMap (G := G) (ι := ι)) :=
  representedTracialFourThirdsTraceEmbedding_surjective

/-- The ordinary L4 dual is realized isometrically by the genuine fractional
trace completion. Surjectivity is proved, not assumed or installed by definition. -/
def representedTracialFourThirdsFullDualEquiv :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) ≃ₗᵢ[ℂ]
      NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  LinearIsometryEquiv.ofSurjective
    (representedTracialFourThirdsTraceEmbedding (G := G) (ι := ι))
    representedTracialFourThirdsTraceEmbedding_surjective

@[simp] theorem representedTracialFourThirdsFullDualEquiv_apply
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsFullDualEquiv (G := G) (ι := ι) y =
      representedTracialFourThirdsTraceMap (G := G) (ι := ι) y := rfl

/-- The full-dual equivalence preserves the literal trace pairing on bounded inputs. -/
theorem representedTracialFourThirdsFullDualEquiv_inclusion_apply
    (Y X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsFullDualEquiv (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y) (representedTracialL4Inclusion X) =
      representedTrace (Y * X) :=
  representedTracialFourThirdsTraceMap_inclusion_apply Y X

/-- Each continuous functional has a unique actual q element representing it. -/
theorem representedTracialL4Dual_existsUnique_trace
    (f : NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι))) :
    ∃! y : representedTracialFourThirdsCompletion (G := G) (ι := ι),
      representedTracialFourThirdsTraceMap (G := G) (ι := ι) y = f := by
  obtain ⟨y, hy⟩ := representedTracialFourThirdsTraceMap_surjective (G := G) (ι := ι) f
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact representedTracialFourThirdsTraceMap_injective (hz.trans hy.symm)

/-- The inverse realization has the ordinary functional norm, with no dimension factor. -/
theorem representedTracialFourThirdsFullDualEquiv_symm_norm
    (f : NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι))) :
    ‖(representedTracialFourThirdsFullDualEquiv (G := G) (ι := ι)).symm f‖ = ‖f‖ :=
  (representedTracialFourThirdsFullDualEquiv (G := G) (ι := ι)).symm.norm_map f

/-- Bounded trace functionals are dense in the entire L4 dual. -/
theorem representedTracialL4BoundedTrace_closure_eq_univ :
    closure (Set.range (fun Y : matrixActionRange (G := G) (ι := ι) =>
      representedTracialL4TraceFunctional (star Y))) = Set.univ := by
  rw [← representedTracialFourThirdsTraceMap_range]
  exact Set.range_eq_univ.mpr representedTracialFourThirdsTraceMap_surjective

end Parcet.GroupTrace
