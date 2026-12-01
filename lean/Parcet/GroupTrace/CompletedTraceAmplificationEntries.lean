import Parcet.GroupTrace.TracialTraceDualCbSupremum
import Parcet.GroupTrace.TracialL4MatrixCoordinates

/-!
# The completed maps are literal entrywise amplifications

Every scalar entry of the completed trace map is the already constructed
completed scalar trace pairing of the corresponding q and L4 entries.
Thus these maps form genuine amplifications of a single scalar pairing.
The opposite convention is also given explicitly, with indices reversed
in the q matrix and with exactly its S8/3 sandwich norm.
-/

noncomputable section
namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance completedTraceEntriesTargetNormedAddCommGroup :
    NormedAddCommGroup
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance completedTraceEntriesTargetSeminormedAddCommGroup :
    SeminormedAddCommGroup
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  (completedTraceEntriesTargetNormedAddCommGroup (G := G) (ι := ι) (κ := κ)).toSeminormedAddCommGroup
local instance completedTraceEntriesTargetNormedSpace :
    NormedSpace ℂ
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance completedTraceEntriesCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore G ι)).toModule


/-- The bounded q trace map already has the completed scalar entry formula. -/
theorem representedEntryPairingL4_entry
    (Y : matrixActionRange (G := G) (ι := ι))
    (x : representedTracialL4Completion (G := G) (ι := κ)) (u v : ι × κ) :
    representedEntryPairingL4 (κ := κ) Y x u v =
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) u.1 v.1
          (representedTracialFourThirdsInclusion Y))
        (representedTracialL4Entry (G := G) u.2 v.2 x) := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := κ))
    (isClosed_eq ((representedEntryPairingL4 (κ := κ) Y).continuous.matrix_elem u v)
      (((representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
          (representedTracialFourThirdsEntry (G := G) u.1 v.1
            (representedTracialFourThirdsInclusion Y))).continuous).comp
        (representedTracialL4Entry (G := G) u.2 v.2).continuous)) ?_ x
  intro X
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := κ))) X
  change representedEntryPairingL4 (κ := κ) Y (representedTracialL4Inclusion T) u v =
    representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
      (representedTracialFourThirdsEntry (G := G) u.1 v.1 (representedTracialFourThirdsInclusion Y))
      (representedTracialL4Entry (G := G) u.2 v.2 (representedTracialL4Inclusion T))
  rw [representedEntryPairingL4_inclusion, representedTracialFourThirdsEntry_inclusion,
    representedTracialL4Entry_inclusion, representedTracialFourThirdsTraceMap_inclusion_apply,
    representedEntryPairingAmplification_apply, representedTrace, representedMatrix_mul]
  simp only [matrixTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply,
    representedScalarEntry_matrix]

private theorem completedTraceEntry_continuous
    (x : representedTracialL4Completion (G := G) (ι := κ)) (u v : ι × κ) :
    Continuous (fun y : representedTracialFourThirdsCompletion (G := G) (ι := ι) =>
      representedCompletedTraceDualAmplification (G := G) (κ := κ) y
        ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm x) u v) :=
  (((representedCompletedTraceDualAmplification (G := G) (ι := ι) (κ := κ)).continuous.clm_apply
    continuous_const).matrix_elem u v)

private theorem completedScalarTraceEntry_continuous
    (x : representedTracialL4Completion (G := G) (ι := κ)) (u v : ι × κ) :
    Continuous (fun y : representedTracialFourThirdsCompletion (G := G) (ι := ι) =>
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) u.1 v.1 y)
        (representedTracialL4Entry (G := G) u.2 v.2 x)) :=
  ((representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)).continuous.comp
    (representedTracialFourThirdsEntry (G := G) u.1 v.1).continuous).clm_apply continuous_const

private theorem completedTraceEntry_inclusion
    (Y : matrixActionRange (G := G) (ι := ι))
    (x : representedTracialL4Completion (G := G) (ι := κ)) (u v : ι × κ) :
    representedCompletedTraceDualAmplification (G := G) (κ := κ)
        (representedTracialFourThirdsInclusion Y)
        ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm x) u v =
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) u.1 v.1 (representedTracialFourThirdsInclusion Y))
        (representedTracialL4Entry (G := G) u.2 v.2 x) := by
  rw [representedCompletedTraceDualAmplification_inclusion]
  change representedEntryPairingL4 (κ := κ) Y
      ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ))
        ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm x)) u v = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact representedEntryPairingL4_entry Y x u v

/-- Literal entrywise formula on both completed variables. -/
theorem representedCompletedTraceDualAmplification_entry
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι))
    (x : representedTracialL4Completion (G := G) (ι := κ)) (u v : ι × κ) :
    representedCompletedTraceDualAmplification (G := G) (κ := κ) y
        ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm x) u v =
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) u.1 v.1 y)
        (representedTracialL4Entry (G := G) u.2 v.2 x) := by
  apply isClosed_property (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (completedTraceEntry_continuous x u v)
      (completedScalarTraceEntry_continuous x u v)) ?_ y
  intro Y
  exact completedTraceEntry_inclusion
    ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) Y) x u v

omit [Fintype κ] [DecidableEq κ] in
theorem representedTracialFourThirdsMatrixTranspose_entry
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (i j : ι) :
    representedTracialFourThirdsEntry (G := G) i j
        (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) =
      representedTracialFourThirdsEntry (G := G) j i y := by
  have h := congrArg (fun M => M i j)
    (representedTracialFourThirdsMatrixTranspose_coordinates y)
  exact h

/-- The actual opposite trace convention: q matrix indices are reversed. -/
def representedOppositeTraceDualAmplification :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) →L[ℂ]
      (representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) :=
  (representedCompletedTraceDualAmplification (G := G) (ι := ι) (κ := κ)).comp
    (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι))

theorem representedOppositeTraceDualAmplification_entry
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι))
    (x : representedTracialL4Completion (G := G) (ι := κ)) (u v : ι × κ) :
    representedOppositeTraceDualAmplification (G := G) (κ := κ) y
        ((representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).symm x) u v =
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) v.1 u.1 y)
        (representedTracialL4Entry (G := G) u.2 v.2 x) := by
  change representedCompletedTraceDualAmplification (G := G) (κ := κ)
    (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) _ u v = _
  rw [representedCompletedTraceDualAmplification_entry,
    representedTracialFourThirdsMatrixTranspose_entry]

omit [Fintype κ] [DecidableEq κ] in
/-- The same-size opposite amplification has exactly the genuine q sandwich norm. -/
theorem representedOppositeTraceDualAmplification_norm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    ‖representedOppositeTraceDualAmplification (G := G) (κ := ι) y‖ =
      representedTracialFourThirdsSandwichNorm y := by
  change representedCompletedTraceDualMatrixNorm
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) = _
  rw [representedCompletedTraceDualMatrixNorm_eq_fourThirdsSandwichTranspose,
    representedTracialFourThirdsMatrixTranspose_transpose]

/-- Every opposite amplification is controlled by the same q sandwich norm. -/
theorem representedOppositeTraceDualAmplification_norm_le
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    ‖representedOppositeTraceDualAmplification (G := G) (κ := κ) y‖ ≤
      representedTracialFourThirdsSandwichNorm y := by
  calc
    _ ≤ ‖representedOppositeTraceDualAmplification (G := G) (κ := ι) y‖ :=
      representedCompletedTraceDualAmplification_norm_le_matrixNorm (G := G) (ι := ι) (κ := κ)
        (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y)
    _ = _ := representedOppositeTraceDualAmplification_norm y

/-- Literal cb supremum for the opposite entrywise trace map. -/
def representedOppositeTraceDualCbNorm {n : ℕ}
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    ‖representedOppositeTraceDualAmplification (G := G) (κ := Fin k) y‖))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The opposite trace embedding has exactly the true q sandwich matrix norm. -/
theorem representedOppositeTraceDualCbNorm_eq_sandwich {n : ℕ}
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedOppositeTraceDualCbNorm y = representedTracialFourThirdsSandwichNorm y := by
  change representedTraceDualCbNorm
      (representedTracialFourThirdsMatrixTranspose (G := G) (ι := Fin n) y) = _
  rw [representedTraceDualCbNorm_eq_fourThirdsSandwichTranspose,
    representedTracialFourThirdsMatrixTranspose_transpose]

end Parcet.GroupTrace
