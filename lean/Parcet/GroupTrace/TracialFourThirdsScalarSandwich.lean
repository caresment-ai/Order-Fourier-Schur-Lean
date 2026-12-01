import Parcet.GroupTrace.TracialBilinearNorming
import Parcet.GroupTrace.TracialL4ScalarSandwich
import Parcet.GroupTrace.RepresentedScalarCompression

/-!
# Actual rectangular scalar actions on the tracial four-thirds completion

The bilinear trace identity realizes the bounded-core action as the
transpose of the proved L4 scalar action. This proves its q norm bound,
then extends the literal action to the actual q completion. The completed
transpose identity is proved by density; it is not an assumed
operator-space duality or a surjectivity assertion.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis
open scoped Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The trace functional of the actual q sandwich is the reverse L4 transpose. -/
theorem representedTracialFourThirdsTraceMap_scalarSandwich_inclusion
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := κ)
        (representedTracialFourThirdsInclusion (representedScalarSandwich A B Y)) =
      banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)
        (representedTracialFourThirdsTraceMap (G := G) (ι := ι)
          (representedTracialFourThirdsInclusion Y)) := by
  apply representedTracialL4_continuousLinearMap_ext
  intro X
  simp only [banachTranspose_apply, representedTracialL4ScalarSandwich_inclusion,
    representedTracialFourThirdsTraceMap_inclusion_apply]
  exact (representedScalarSandwich_trace_transpose B A Y X).symm

/-- The dimension-independent q bound follows from the proved trace isometry. -/
theorem representedTracialFourThirdsInclusion_scalarSandwich_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialFourThirdsInclusion (representedScalarSandwich A B Y)‖ ≤
      (‖A‖ * ‖B‖) * ‖representedTracialFourThirdsInclusion Y‖ := by
  rw [← representedTracialFourThirdsTraceMap_norm,
    representedTracialFourThirdsTraceMap_scalarSandwich_inclusion]
  calc
    _ ≤ ‖banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)‖ *
        ‖representedTracialFourThirdsTraceMap (G := G) (ι := ι)
          (representedTracialFourThirdsInclusion Y)‖ :=
      (banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)).le_opNorm _
    _ = ‖representedTracialL4ScalarSandwich (G := G) B A‖ *
        ‖representedTracialFourThirdsInclusion Y‖ := by
      rw [banachTranspose_opNorm, representedTracialFourThirdsTraceMap_norm]
    _ ≤ (‖A‖ * ‖B‖) * ‖representedTracialFourThirdsInclusion Y‖ := by
      have h := representedTracialL4ScalarSandwich_opNorm_le (G := G) B A
      rw [mul_comm ‖B‖ ‖A‖] at h
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The literal bounded-core action with its output in the actual q completion. -/
def representedTracialFourThirdsScalarSandwichLinear
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialFourThirdsCore G ι →ₗ[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := κ) :=
  (representedTracialFourThirdsCoreToCompletion (G := G) (ι := κ)).toLinearMap.comp
    ((WithLp.linearEquiv (4 / 3) ℂ (matrixActionRange (G := G) (ι := κ))).symm.toLinearMap.comp
      ((representedScalarSandwichLinear (G := G) A B).comp
        (WithLp.linearEquiv (4 / 3) ℂ (matrixActionRange (G := G) (ι := ι))).toLinearMap))

theorem representedTracialFourThirdsScalarSandwichLinear_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (X : representedTracialFourThirdsCore G ι) :
    ‖representedTracialFourThirdsScalarSandwichLinear (G := G) A B X‖ ≤
      (‖A‖ * ‖B‖) * ‖X‖ := by
  let Y := (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X
  change ‖representedTracialFourThirdsInclusion (representedScalarSandwich A B Y)‖ ≤ _
  have hn : ‖representedTracialFourThirdsInclusion Y‖ = ‖X‖ :=
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).norm_map X
  exact (representedTracialFourThirdsInclusion_scalarSandwich_bound A B Y).trans_eq
    (by rw [hn])

def representedTracialFourThirdsScalarSandwichCore
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialFourThirdsCore G ι →L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := κ) :=
  (representedTracialFourThirdsScalarSandwichLinear (G := G) A B).mkContinuous
    (‖A‖ * ‖B‖) (representedTracialFourThirdsScalarSandwichLinear_bound (G := G) A B)

/-- The actual rectangular scalar action on completed tracial L4/3. -/
def representedTracialFourThirdsScalarSandwich
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := κ) :=
  (representedTracialFourThirdsScalarSandwichCore (G := G) A B).extend
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

theorem representedTracialFourThirdsScalarSandwich_core
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (X : representedTracialFourThirdsCore G ι) :
    representedTracialFourThirdsScalarSandwich (G := G) A B
        (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι) X) =
      representedTracialFourThirdsScalarSandwichCore (G := G) A B X :=
  ContinuousLinearMap.extend_eq
    (representedTracialFourThirdsScalarSandwichCore (G := G) A B)
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing X

/-- On bounded represented inputs the completed action is the literal matrix product. -/
theorem representedTracialFourThirdsScalarSandwich_inclusion
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsScalarSandwich (G := G) A B
        (representedTracialFourThirdsInclusion Y) =
      representedTracialFourThirdsInclusion (representedScalarSandwich A B Y) :=
  representedTracialFourThirdsScalarSandwich_core (G := G) A B
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))).symm Y)

/-- The completed trace embedding intertwines the actual q action and L4 transpose. -/
theorem representedTracialFourThirdsTraceMap_scalarSandwich
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := κ)
        (representedTracialFourThirdsScalarSandwich (G := G) A B y) =
      banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)
        (representedTracialFourThirdsTraceMap (G := G) (ι := ι) y) := by
  have he : (representedTracialFourThirdsTraceMap (G := G) (ι := κ)).comp
      (representedTracialFourThirdsScalarSandwich (G := G) A B) =
      (banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)).comp
        (representedTracialFourThirdsTraceMap (G := G) (ι := ι)) := by
    apply representedTracialFourThirds_continuousLinearMap_ext
    intro Y
    simp only [ContinuousLinearMap.comp_apply, representedTracialFourThirdsScalarSandwich_inclusion]
    exact representedTracialFourThirdsTraceMap_scalarSandwich_inclusion A B Y
  exact congrArg (fun T => T y) he

/-- The completed scalar action retains the sharp operator-norm ideal bound. -/
theorem representedTracialFourThirdsScalarSandwich_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    ‖representedTracialFourThirdsScalarSandwich (G := G) A B y‖ ≤
      (‖A‖ * ‖B‖) * ‖y‖ := by
  rw [← representedTracialFourThirdsTraceMap_norm, representedTracialFourThirdsTraceMap_scalarSandwich]
  calc
    _ ≤ ‖banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)‖ *
        ‖representedTracialFourThirdsTraceMap (G := G) (ι := ι) y‖ :=
      (banachTranspose (representedTracialL4ScalarSandwich (G := G) B A)).le_opNorm _
    _ = ‖representedTracialL4ScalarSandwich (G := G) B A‖ * ‖y‖ := by
      rw [banachTranspose_opNorm, representedTracialFourThirdsTraceMap_norm]
    _ ≤ (‖A‖ * ‖B‖) * ‖y‖ := by
      have h := representedTracialL4ScalarSandwich_opNorm_le (G := G) B A
      rw [mul_comm ‖B‖ ‖A‖] at h
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem representedTracialFourThirdsScalarSandwich_opNorm_le
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖representedTracialFourThirdsScalarSandwich (G := G) A B‖ ≤ ‖A‖ * ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    (representedTracialFourThirdsScalarSandwich_bound (G := G) A B)

end Parcet.GroupTrace
