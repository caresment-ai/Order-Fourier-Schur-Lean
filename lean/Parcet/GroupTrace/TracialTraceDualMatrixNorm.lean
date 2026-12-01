import Parcet.GroupTrace.TracialMatrixDualLowerBound
import Parcet.GroupTrace.TracialFourThirdsSandwichTests

/-!
# The actual trace-dual matrix norm of the completed L4 matrix family

Each entrywise trace amplification is extended from its literal bounded
matrix formula, then given its actual operator norm on the completed S8
sandwich carrier. The same-size norm equals the independently defined
S8/3 sandwich supremum of the literal transpose. It controls every other
finite amplification; hence, at Fin n, it is exactly the cb supremum.

The dual element here is in the bounded represented core. No full Banach
dual surjectivity or independent canonical interpolation identification
is assumed. Extension in the q variable is a separate construction.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The literal entrywise pairing, linear in its bounded L4 input. -/
def representedEntryPairingCoreLinear
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Core G κ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X := representedEntryPairingAmplification
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) X) Y
  map_add' X Z := by
    change representedEntryPairingAmplification
        ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) X +
          (WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) Z) Y = _
    apply Matrix.ext
    intro u v
    simp only [representedEntryPairingAmplification_apply, representedMatrix_add,
      Matrix.add_apply, mul_add]
    exact (canonicalTraceLinear (G := G)).map_add _ _
  map_smul' c X := by
    change representedEntryPairingAmplification
        (c • (WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) X) Y = _
    apply Matrix.ext
    intro u v
    simp only [representedEntryPairingAmplification_apply, representedMatrix_smul,
      Matrix.smul_apply, mul_smul_comm, RingHom.id_apply]
    exact (canonicalTraceLinear (G := G)).map_smul c _

theorem representedEntryPairingCoreLinear_bound
    (Y : matrixActionRange (G := G) (ι := ι)) (X : representedTracialL4Core G κ) :
    ‖representedEntryPairingCoreLinear Y X‖ ≤
      representedTracialFourThirdsSandwichNorm
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) * ‖X‖ := by
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) X
  have hq : ∀ C F : Matrix ι ι ℂ,
      ‖representedTracialFourThirdsInclusion
        (representedScalarSandwich C F (representedMatrixTranspose Y))‖ ≤
      representedTracialFourThirdsSandwichNorm
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) *
          schattenEightThird C * schattenEightThird F := by
    intro C F
    simpa only [representedTracialFourThirdsScalarSandwich_inclusion] using
      representedTracialFourThirdsSandwichNorm_bound
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) C F
  have h := representedEntryPairingAmplification_bound_of_fourThirds_tests Y _
    (representedTracialFourThirdsSandwichNorm_nonneg _) hq T
  calc
    _ ≤ representedTracialFourThirdsSandwichNorm
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) *
          representedTracialL4SandwichNorm (representedTracialL4Inclusion T) := h
    _ ≤ representedTracialFourThirdsSandwichNorm
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) *
          ‖representedTracialL4Inclusion T‖ :=
      mul_le_mul_of_nonneg_left (representedTracialL4SandwichNorm_le_norm _)
        (representedTracialFourThirdsSandwichNorm_nonneg _)
    _ = _ := by
      congr 1
      exact (representedTracialL4CoreToCompletion (G := G) (ι := κ)).norm_map X

def representedEntryPairingCore
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Core G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  (representedEntryPairingCoreLinear (κ := κ) Y).mkContinuous
    (representedTracialFourThirdsSandwichNorm
      (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)))
    (representedEntryPairingCoreLinear_bound Y)

/-- The actual continuous entrywise amplification on the original L4 completion. -/
def representedEntryPairingL4
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Completion (G := G) (ι := κ) →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  (representedEntryPairingCore (κ := κ) Y).extend
    (representedTracialL4CoreToCompletion (G := G) (ι := κ)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := κ))
    (representedTracialL4CoreToCompletion (G := G) (ι := κ)).isometry.isUniformInducing

theorem representedEntryPairingL4_inclusion
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    representedEntryPairingL4 Y (representedTracialL4Inclusion X) =
      representedEntryPairingAmplification X Y :=
  ContinuousLinearMap.extend_eq (representedEntryPairingCore (κ := κ) Y)
    (representedTracialL4CoreToCompletion (G := G) (ι := κ)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := κ))
    (representedTracialL4CoreToCompletion (G := G) (ι := κ)).isometry.isUniformInducing
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))).symm X)

/-- The same entrywise amplification on the actual completed sandwich matrix carrier. -/
def representedTraceDualAmplification
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  (representedEntryPairingL4 (κ := κ) Y).comp
    (representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).toContinuousLinearMap

theorem representedTraceDualAmplification_core
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    representedTraceDualAmplification Y
        ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm
          (representedTracialL4Inclusion X)) = representedEntryPairingAmplification X Y := by
  simp only [representedTraceDualAmplification, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    representedEntryPairingL4_inclusion]

/-- Bounds on the literal dense core are exactly bounds on this actual operator norm. -/
theorem representedTraceDualAmplification_norm_le_iff
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    ‖representedTraceDualAmplification (κ := κ) Y‖ ≤ K ↔
      ∀ X : matrixActionRange (G := G) (ι := κ),
        ‖representedEntryPairingAmplification X Y‖ ≤
          K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X) := by
  constructor
  · intro h X
    have ht := (representedTraceDualAmplification (κ := κ) Y).le_opNorm
      ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm
        (representedTracialL4Inclusion X))
    rw [representedTraceDualAmplification_core] at ht
    have hn : ‖(representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm
        (representedTracialL4Inclusion X)‖ =
        representedTracialL4SandwichNorm (representedTracialL4Inclusion X) := rfl
    rw [hn] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right h (representedTracialL4SandwichNorm_nonneg _))
  · intro h
    have hall : ∀ x : representedTracialL4Completion (G := G) (ι := κ),
        ‖representedEntryPairingL4 (κ := κ) Y x‖ ≤ K * representedTracialL4SandwichNorm x := by
      apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := κ))
        (isClosed_le (representedEntryPairingL4 (κ := κ) Y).continuous.norm
          (continuous_const.mul representedTracialL4SandwichNorm_continuous))
      intro X
      let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) X
      change ‖representedEntryPairingL4 (κ := κ) Y (representedTracialL4Inclusion T)‖ ≤ _
      rw [representedEntryPairingL4_inclusion]
      exact h T
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro x
    exact hall ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)) x)

/-- Independently defined same-size matrix norm of the actual trace amplification. -/
def representedTraceDualMatrixNorm
    (Y : matrixActionRange (G := G) (ι := ι)) : ℝ :=
  ‖representedTraceDualAmplification (κ := ι) Y‖

/-- Exact matrix-dual identification on the bounded core, with the actual transpose. -/
theorem representedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTraceDualMatrixNorm Y = representedTracialFourThirdsSandwichNorm
      (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) := by
  apply le_antisymm
  · apply (representedTraceDualAmplification_norm_le_iff Y _
      (representedTracialFourThirdsSandwichNorm_nonneg _)).mpr
    intro X
    apply representedEntryPairingAmplification_bound_of_fourThirds_tests Y _
      (representedTracialFourThirdsSandwichNorm_nonneg _)
    intro C F
    simpa only [representedTracialFourThirdsScalarSandwich_inclusion] using
      representedTracialFourThirdsSandwichNorm_bound
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) C F
  · have hK : 0 ≤ representedTraceDualMatrixNorm Y :=
      norm_nonneg (representedTraceDualAmplification (κ := ι) Y)
    apply representedTracialFourThirdsSandwichNorm_le _ (representedTraceDualMatrixNorm Y) hK
    intro C F
    rw [representedTracialFourThirdsScalarSandwich_inclusion]
    apply representedFourThirds_tests_bound_of_entryPairingAmplification Y _ hK
    exact (representedTraceDualAmplification_norm_le_iff (κ := ι) Y _ hK).mp le_rfl

/-- Every amplification is bounded by the same-size matrix norm; this is proved, not assumed. -/
theorem representedTraceDualAmplification_norm_le_matrixNorm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceDualAmplification (κ := κ) Y‖ ≤ representedTraceDualMatrixNorm Y := by
  rw [representedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose]
  apply (representedTraceDualAmplification_norm_le_iff Y _
    (representedTracialFourThirdsSandwichNorm_nonneg _)).mpr
  intro X
  apply representedEntryPairingAmplification_bound_of_fourThirds_tests Y _
    (representedTracialFourThirdsSandwichNorm_nonneg _)
  intro C F
  simpa only [representedTracialFourThirdsScalarSandwich_inclusion] using
    representedTracialFourThirdsSandwichNorm_bound
      (representedTracialFourThirdsInclusion (representedMatrixTranspose Y)) C F

end Parcet.GroupTrace
