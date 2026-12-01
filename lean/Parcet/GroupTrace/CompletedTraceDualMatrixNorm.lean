import Parcet.GroupTrace.TracialTraceDualMatrixNorm
import Parcet.GroupTrace.TracialFourThirdsMatrixTranspose
import Parcet.GroupTrace.TracialFourThirdsSandwichTopology

/-!
# Completed matrix trace duality and its actual cb supremum

The trace amplifications are extended linearly and continuously in the q
variable. Their same-size operator norm is exactly the independently
defined S8/3 sandwich supremum of the literal coordinate transpose.
Every finite amplification is controlled by that same-size norm, so the
supremum at Fin n is attained at amplification n. These are the actual
completed trace maps, with no surjectivity or canonical compatibility
assumption.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance completedTraceDualTargetNormedAddCommGroup :
    NormedAddCommGroup
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance completedTraceDualTargetSeminormedAddCommGroup :
    SeminormedAddCommGroup
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  (completedTraceDualTargetNormedAddCommGroup (G := G) (ι := ι) (κ := κ)).toSeminormedAddCommGroup
local instance completedTraceDualTargetNormedSpace :
    NormedSpace ℂ
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance completedTraceDualCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore G ι)).toModule

omit [DecidableEq G] in
theorem representedEntryPairingAmplification_add_right
    (X : matrixActionRange (G := G) (ι := κ))
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    representedEntryPairingAmplification X (Y + Z) =
      representedEntryPairingAmplification X Y + representedEntryPairingAmplification X Z := by
  apply Matrix.ext
  intro u v
  simp only [representedEntryPairingAmplification_apply, representedMatrix_add,
    Matrix.add_apply, add_mul]
  exact (canonicalTraceLinear (G := G)).map_add _ _

omit [DecidableEq G] in
theorem representedEntryPairingAmplification_smul_right
    (c : ℂ) (X : matrixActionRange (G := G) (ι := κ))
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedEntryPairingAmplification X (c • Y) =
      c • representedEntryPairingAmplification X Y := by
  apply Matrix.ext
  intro u v
  simp only [representedEntryPairingAmplification_apply, representedMatrix_smul,
    Matrix.smul_apply, smul_mul_assoc]
  exact (canonicalTraceLinear (G := G)).map_smul c _

theorem representedEntryPairingL4_add
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    representedEntryPairingL4 (κ := κ) (Y + Z) =
      representedEntryPairingL4 (κ := κ) Y + representedEntryPairingL4 (κ := κ) Z := by
  apply representedTracialL4_continuousLinearMap_ext
  intro X
  simp only [ContinuousLinearMap.add_apply, representedEntryPairingL4_inclusion,
    representedEntryPairingAmplification_add_right]

theorem representedEntryPairingL4_smul
    (c : ℂ) (Y : matrixActionRange (G := G) (ι := ι)) :
    representedEntryPairingL4 (κ := κ) (c • Y) = c • representedEntryPairingL4 (κ := κ) Y := by
  apply representedTracialL4_continuousLinearMap_ext
  intro X
  simp only [ContinuousLinearMap.smul_apply, representedEntryPairingL4_inclusion,
    representedEntryPairingAmplification_smul_right]

theorem representedTraceDualAmplification_add
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    representedTraceDualAmplification (κ := κ) (Y + Z) =
      representedTraceDualAmplification (κ := κ) Y +
        representedTraceDualAmplification (κ := κ) Z := by
  apply ContinuousLinearMap.ext
  intro x
  change representedEntryPairingL4 (κ := κ) (Y + Z) _ =
    representedEntryPairingL4 (κ := κ) Y _ + representedEntryPairingL4 (κ := κ) Z _
  rw [representedEntryPairingL4_add, ContinuousLinearMap.add_apply]

theorem representedTraceDualAmplification_smul
    (c : ℂ) (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTraceDualAmplification (κ := κ) (c • Y) =
      c • representedTraceDualAmplification (κ := κ) Y := by
  apply ContinuousLinearMap.ext
  intro x
  change representedEntryPairingL4 (κ := κ) (c • Y) _ =
    c • representedEntryPairingL4 (κ := κ) Y _
  rw [representedEntryPairingL4_smul, ContinuousLinearMap.smul_apply]

/-- The actual amplification, algebraically linear in its bounded q argument. -/
def representedTraceDualCoreLinear :
    representedTracialFourThirdsCore G ι →ₗ[ℂ]
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) where
  toFun Y := representedTraceDualAmplification (κ := κ)
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y)
  map_add' Y Z := representedTraceDualAmplification_add
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y)
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Z)
  map_smul' c Y := representedTraceDualAmplification_smul c
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y)

theorem representedTraceDualCoreLinear_bound
    (Y : representedTracialFourThirdsCore G ι) :
    ‖representedTraceDualCoreLinear (G := G) (κ := κ) Y‖ ≤
      ‖representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)‖ * ‖Y‖ := by
  let T := (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y
  calc
    _ ≤ representedTraceDualMatrixNorm T :=
      representedTraceDualAmplification_norm_le_matrixNorm T
    _ = representedTracialFourThirdsSandwichNorm
        (representedTracialFourThirdsInclusion (representedMatrixTranspose T)) :=
      representedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose T
    _ ≤ ‖representedTracialFourThirdsInclusion (representedMatrixTranspose T)‖ :=
      representedTracialFourThirdsSandwichNorm_le_norm _
    _ = ‖representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion T)‖ := by
      rw [representedTracialFourThirdsMatrixTranspose_inclusion]
    _ ≤ ‖representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)‖ *
        ‖representedTracialFourThirdsInclusion T‖ :=
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)).le_opNorm _
    _ = _ := by
      congr 1
      exact (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).norm_map Y

def representedTraceDualCore :
    representedTracialFourThirdsCore G ι →L[ℂ]
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  (representedTraceDualCoreLinear (G := G) (ι := ι) (κ := κ)).mkContinuous
    (𝕜 := ℂ) (𝕜₂ := ℂ)
    (F := representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ)
    ‖representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)‖
    (representedTraceDualCoreLinear_bound (G := G) (ι := ι) (κ := κ))

/-- The actual entrywise trace amplification for every completed q input. -/
def representedCompletedTraceDualAmplification :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  (representedTraceDualCore (G := G) (ι := ι) (κ := κ)).extend
    (𝕜 := ℂ) (𝕜₂ := ℂ)
    (F := representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ)
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

theorem representedCompletedTraceDualAmplification_inclusion
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedCompletedTraceDualAmplification (G := G) (κ := κ)
        (representedTracialFourThirdsInclusion Y) = representedTraceDualAmplification (κ := κ) Y :=
  ContinuousLinearMap.extend_eq (𝕜 := ℂ) (𝕜₂ := ℂ)
    (F := representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ)
    (representedTraceDualCore (G := G) (ι := ι) (κ := κ))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))).symm Y)

/-- The same-size operator norm of the actual completed trace amplification. -/
def representedCompletedTraceDualMatrixNorm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) : ℝ :=
  ‖representedCompletedTraceDualAmplification (G := G) (κ := ι) y‖

omit [Fintype κ] [DecidableEq κ] in
/-- Exact completed matrix-dual identification, with the actual opposite/transpose convention. -/
theorem representedCompletedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedCompletedTraceDualMatrixNorm y = representedTracialFourThirdsSandwichNorm
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) := by
  apply isClosed_property (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq
      (representedCompletedTraceDualAmplification (G := G) (ι := ι) (κ := ι)).continuous.norm
      (representedTracialFourThirdsSandwichNorm_continuous.comp
        (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)).continuous)) ?_ y
  intro Y
  let T := (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y
  change ‖representedCompletedTraceDualAmplification (G := G) (κ := ι)
      (representedTracialFourThirdsInclusion T)‖ =
    representedTracialFourThirdsSandwichNorm
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion T))
  rw [representedCompletedTraceDualAmplification_inclusion,
    representedTracialFourThirdsMatrixTranspose_inclusion]
  exact representedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose T

/-- All finite amplifications are bounded by the proved same-size matrix norm. -/
theorem representedCompletedTraceDualAmplification_norm_le_matrixNorm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    ‖representedCompletedTraceDualAmplification (G := G) (κ := κ) y‖ ≤
      representedCompletedTraceDualMatrixNorm y := by
  apply isClosed_property (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_le
      (representedCompletedTraceDualAmplification (G := G) (ι := ι) (κ := κ)).continuous.norm
      (representedCompletedTraceDualAmplification (G := G) (ι := ι) (κ := ι)).continuous.norm) ?_ y
  intro Y
  let T := (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y
  change ‖representedCompletedTraceDualAmplification (G := G) (κ := κ)
      (representedTracialFourThirdsInclusion T)‖ ≤
    ‖representedCompletedTraceDualAmplification (G := G) (κ := ι)
      (representedTracialFourThirdsInclusion T)‖
  rw [representedCompletedTraceDualAmplification_inclusion,
    representedCompletedTraceDualAmplification_inclusion]
  exact representedTraceDualAmplification_norm_le_matrixNorm T

end Parcet.GroupTrace
