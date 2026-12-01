import Parcet.GroupTrace.TracialFourThirdsMoment

/-!
# The completed bilinear trace embedding of tracial L(4/3) into the L4 dual

The bounded core map sends `Y` to the actual functional `X ↦ τ(Y * X)`.
It is complex linear because it is the previously constructed sesquilinear
functional evaluated at `star Y`. The proved adjoint invariance of the
fractional trace norm makes this map isometric. Its extension to the
completion is again a linear isometry, with closed range equal to the
closure of the bounded trace functionals.

This is a Banach-space embedding. Neither surjectivity onto the full dual
nor a complete isometry of canonical operator-space structures is asserted.
-/

noncomputable section

namespace Parcet.GroupTrace

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- The complex-linear, isometric bilinear trace map on the bounded q core. -/
def representedTracialFourThirdsTraceCore :
    representedTracialFourThirdsCore G ι →ₗᵢ[ℂ]
      NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι)) where
  toFun X := representedTracialL4TraceFunctional
    (star ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X))
  map_add' X Y := by
    change representedTracialL4TraceFunctional (star
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X +
        (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y)) = _
    rw [star_add, representedTracialL4TraceFunctional_add]
  map_smul' c X := by
    change representedTracialL4TraceFunctional (star
      (c • (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)) = _
    rw [star_smul, representedTracialL4TraceFunctional_smul, star_star]
    rfl
  norm_map' X := by
    change ‖representedTracialL4TraceFunctional (star
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X))‖ =
      ‖representedTracialL4TraceFunctional
        ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)‖
    exact representedTracialL4TraceFunctional_star_norm _

/-- The bilinear trace functional extends continuously from q to the L4 dual. -/
def representedTracialFourThirdsTraceMap :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (representedTracialFourThirdsTraceCore (G := G) (ι := ι)).toContinuousLinearMap.extend
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

theorem representedTracialFourThirdsTraceMap_core
    (X : representedTracialFourThirdsCore G ι) :
    representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι) X) =
      representedTracialFourThirdsTraceCore (G := G) (ι := ι) X :=
  ContinuousLinearMap.extend_eq
    (representedTracialFourThirdsTraceCore (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing X

theorem representedTracialFourThirdsTraceMap_inclusion
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y) =
      representedTracialL4TraceFunctional (star Y) :=
  representedTracialFourThirdsTraceMap_core
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))).symm Y)

/-- On bounded inputs the completed pairing is literally the bilinear trace. -/
theorem representedTracialFourThirdsTraceMap_inclusion_apply
    (Y X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y) (representedTracialL4Inclusion X) =
      representedTrace (Y * X) := by
  rw [representedTracialFourThirdsTraceMap_inclusion,
    representedTracialL4TraceFunctional_inclusion, star_star]

/-- The exact q norm survives completion, rather than merely giving a contraction. -/
theorem representedTracialFourThirdsTraceMap_norm
    (x : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    ‖representedTracialFourThirdsTraceMap (G := G) (ι := ι) x‖ = ‖x‖ := by
  apply isClosed_property
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (representedTracialFourThirdsTraceMap (G := G) (ι := ι)).continuous.norm
      continuous_norm) _ x
  intro X
  rw [representedTracialFourThirdsTraceMap_core,
    (representedTracialFourThirdsTraceCore (G := G) (ι := ι)).norm_map,
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).norm_map]

/-- The actual completed tracial q space embeds linearly and isometrically in L4*. -/
def representedTracialFourThirdsTraceEmbedding :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →ₗᵢ[ℂ]
      NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := ι)) where
  toLinearMap := (representedTracialFourThirdsTraceMap (G := G) (ι := ι)).toLinearMap
  norm_map' := representedTracialFourThirdsTraceMap_norm

theorem representedTracialFourThirdsTraceMap_injective :
    Function.Injective (representedTracialFourThirdsTraceMap (G := G) (ι := ι)) :=
  (representedTracialFourThirdsTraceEmbedding (G := G) (ι := ι)).injective

theorem representedTracialFourThirdsTraceMap_closed_range :
    IsClosed (Set.range (representedTracialFourThirdsTraceMap (G := G) (ι := ι))) :=
  (representedTracialFourThirdsTraceEmbedding (G := G) (ι := ι)).isometry.isClosedEmbedding.isClosed_range

/-- The realized dual subspace is exactly the closure of bounded bilinear trace functionals. -/
theorem representedTracialFourThirdsTraceMap_range :
    Set.range (representedTracialFourThirdsTraceMap (G := G) (ι := ι)) =
      closure (Set.range (fun Y : matrixActionRange (G := G) (ι := ι) =>
        representedTracialL4TraceFunctional (star Y))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    apply isClosed_property
      (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
      (isClosed_closure.preimage
        (representedTracialFourThirdsTraceMap (G := G) (ι := ι)).continuous) _ x
    intro X
    rw [representedTracialFourThirdsTraceMap_core]
    exact subset_closure ⟨
      (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X, rfl⟩
  · apply closure_minimal
    · rintro _ ⟨Y, rfl⟩
      exact ⟨representedTracialFourThirdsInclusion Y,
        representedTracialFourThirdsTraceMap_inclusion Y⟩
    · exact representedTracialFourThirdsTraceMap_closed_range

/-- Equality of continuous q maps can be checked on bounded represented inputs. -/
theorem representedTracialFourThirds_continuousLinearMap_ext
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ] E}
    (h : ∀ Y : matrixActionRange (G := G) (ι := ι),
      f (representedTracialFourThirdsInclusion Y) =
        g (representedTracialFourThirdsInclusion Y)) : f = g := by
  apply DFunLike.coe_injective
  apply (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι)).equalizer
    f.continuous g.continuous
  funext X
  exact h ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X)

end Parcet.GroupTrace
