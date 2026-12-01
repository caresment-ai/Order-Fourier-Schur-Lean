import Parcet.GroupTrace.TracialL4SandwichTopology

/-!
# Extending an independently normed realization from the bounded core

A linear map into a complete space which has the actual sandwich norm on
bounded operators extends uniquely to the existing L4 completion. The
extension is an isometry for the separate sandwich carrier. Its range is
the closure of the original core image; no ambient surjectivity is assumed.
-/

noncomputable section
namespace Parcet.GroupTrace

variable {G ι E F : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

local instance sandwichRealizationRangeCStar :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance sandwichRealizationRangeModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance sandwichRealizationCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule

variable (L : matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] E)
variable (hL : ∀ T : matrixActionRange (G := G) (ι := ι),
  ‖L T‖ = representedTracialL4SandwichNorm (G := G) (ι := ι)
    (representedTracialL4Inclusion (G := G) (ι := ι) T))

omit [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- The independently given core map is bounded for the original fourth norm. -/
def representedSandwichRealizationCore : representedTracialL4Core G ι →L[ℂ] E :=
  (L.comp (WithLp.linearEquiv 4 ℂ (matrixActionRange (G := G) (ι := ι))).toLinearMap).mkContinuous
    1 (fun X => by
      rw [one_mul]
      change ‖L ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)‖ ≤ ‖X‖
      rw [hL]
      exact (representedTracialL4SandwichNorm_le_norm (G := G) (ι := ι) _).trans_eq
        (representedTracialL4Inclusion_norm (G := G) (ι := ι) _))

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- The unique continuous extension into the independently complete target. -/
def representedSandwichRealization :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ] E :=
  (representedSandwichRealizationCore L hL).extend
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
theorem representedSandwichRealization_core (X : representedTracialL4Core G ι) :
    representedSandwichRealization L hL
        (representedTracialL4CoreToCompletion (G := G) (ι := ι) X) =
      representedSandwichRealizationCore L hL X :=
  ContinuousLinearMap.extend_eq (representedSandwichRealizationCore L hL)
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing X

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- The extension agrees with the original map on each actual bounded operator. -/
theorem representedSandwichRealization_inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedSandwichRealization L hL (representedTracialL4Inclusion (G := G) (ι := ι) T) =
      L T :=
  representedSandwichRealization_core L hL
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))).symm T)

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- Density carries the exact independent norm equality to every completed element. -/
theorem representedSandwichRealization_norm
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖representedSandwichRealization L hL x‖ =
      representedTracialL4SandwichNorm (G := G) (ι := ι) x := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (representedSandwichRealization L hL).continuous.norm
      (representedTracialL4SandwichNorm_continuous (G := G) (ι := ι))) _ x
  intro X
  rw [representedSandwichRealization_core]
  exact hL ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- The existing completed sandwich space realizes isometrically in the independent target. -/
def representedSandwichRealizationIsometry : representedTracialL4SandwichSpace G ι →ₗᵢ[ℂ] E where
  toLinearMap := (representedSandwichRealization L hL).toLinearMap.comp
    (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).toLinearMap
  norm_map' x := representedSandwichRealization_norm L hL
    (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι) x)

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
theorem representedSandwichRealizationIsometry_inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedSandwichRealizationIsometry L hL
      ((representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).symm
        (representedTracialL4Inclusion (G := G) (ι := ι) T)) = L T :=
  representedSandwichRealization_inclusion L hL T

/-- Equality with a second continuous evaluation follows from equality on the bounded core. -/
theorem representedSandwichRealization_commutes
    (K : E →L[ℂ] F)
    (J : representedTracialL4Completion (G := G) (ι := ι) →L[ℂ] F)
    (hcore : ∀ T : matrixActionRange (G := G) (ι := ι),
      K (L T) = J (representedTracialL4Inclusion (G := G) (ι := ι) T))
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    K (representedSandwichRealization L hL x) = J x := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (K.continuous.comp (representedSandwichRealization L hL).continuous)
      J.continuous) _ x
  intro X
  simp only [Function.comp_apply]
  rw [representedSandwichRealization_core]
  exact hcore ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)

end Parcet.GroupTrace
