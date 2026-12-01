import Parcet.GroupTrace.TracialFourThirdsFullDual
import Parcet.GroupTrace.CompletedTraceAmplificationEntries

/-!
# Literal matrix dual norms on the entire scalar L4 dual

The scalar full-dual theorem makes every matrix of continuous L4
functionals a matrix of actual completed trace densities. Its finite
amplifications are defined here by literal evaluation on matrix entries;
neither the amplification nor its supremum is defined using a q norm.

The ordinary amplification has exactly the q sandwich norm of the
transposed density. Equivalently, the opposite amplification, or the
ordinary amplification in transposed density coordinates, has exactly
the q sandwich norm. No isometry of partial matrix transposition is
asserted. The source matrix norms in this module are the proved L4
sandwich norms; their independent Calderon identification is separate.
-/

noncomputable section
namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm

attribute [local instance] completedTraceEntriesTargetNormedAddCommGroup
  completedTraceEntriesTargetSeminormedAddCommGroup completedTraceEntriesTargetNormedSpace
  completedTraceEntriesCompletionModule

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Actual density coordinates onto matrices over the entire scalar L4 dual. -/
def representedTracialFourThirdsFullDualCoordinates :
    representedTracialFourThirdsCompletion (G := G) (ι := ι) ≃L[ℂ]
      Matrix ι ι (NormedSpace.Dual ℂ
        (representedTracialL4Completion (G := G) (ι := Fin 1))) :=
  (representedTracialFourThirdsMatrixCoordinatesEquiv (G := G) (ι := ι)).trans
    (ContinuousLinearEquiv.piCongrRight (fun _ : ι =>
      ContinuousLinearEquiv.piCongrRight (fun _ : ι =>
        (representedTracialFourThirdsFullDualEquiv (G := G) (ι := Fin 1)).toContinuousLinearEquiv)))

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem representedTracialFourThirdsFullDualCoordinates_entry
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (i j : ι) :
    representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι) y i j =
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) i j y) := rfl

omit [Fintype κ] [DecidableEq κ] in
/-- Surjectivity has no trace-range or closed-core premise. -/
theorem representedTracialFourThirdsFullDualCoordinates_surjective :
    Function.Surjective (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι)) :=
  (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι)).surjective

omit [Fintype κ] [DecidableEq κ] in
theorem representedTracialFourThirdsFullDualCoordinates_transpose
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι)
        (representedTracialFourThirdsMatrixTranspose (G := G) (ι := ι) y) =
      (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι) y).transpose := by
  ext i j
  simp only [representedTracialFourThirdsFullDualCoordinates_entry,
    representedTracialFourThirdsMatrixTranspose_entry, Matrix.transpose_apply]

/-- The ordinary finite amplification evaluates the functional at the same matrix indices. -/
def representedFullDualAmplification
    (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun x u v := Y u.1 v.1
    (representedTracialL4Entry (G := G) u.2 v.2
      (representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ) x))
  map_add' x z := by
    ext u v
    simp only [map_add, Matrix.add_apply]
  map_smul' c x := by
    ext u v
    simp only [map_smul, Matrix.smul_apply, RingHom.id_apply]
  cont := continuous_matrix fun u v =>
    (Y u.1 v.1).continuous.comp
      ((representedTracialL4Entry (G := G) u.2 v.2).continuous.comp
        (representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)).continuous)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem representedFullDualAmplification_entry
    (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1))))
    (x : representedTracialL4SandwichSpace G κ) (u v : ι × κ) :
    representedFullDualAmplification (G := G) (κ := κ) Y x u v =
      Y u.1 v.1 (representedTracialL4Entry (G := G) u.2 v.2
        (representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ) x)) := rfl

/-- The opposite convention is explicit transposition of the functional matrix. -/
def representedFullDualOppositeAmplification
    (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedTracialL4SandwichSpace G κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  representedFullDualAmplification (G := G) (κ := κ) Y.transpose

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem representedFullDualOppositeAmplification_entry
    (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1))))
    (x : representedTracialL4SandwichSpace G κ) (u v : ι × κ) :
    representedFullDualOppositeAmplification (G := G) (κ := κ) Y x u v =
      Y v.1 u.1 (representedTracialL4Entry (G := G) u.2 v.2
        (representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ) x)) := rfl

/-- Literal evaluation agrees with the already proved completed trace amplification. -/
theorem representedFullDualAmplification_coordinates
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedFullDualAmplification (G := G) (κ := κ)
        (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι) y) =
      representedCompletedTraceDualAmplification (G := G) (κ := κ) y := by
  apply ContinuousLinearMap.ext
  intro x
  apply Matrix.ext
  intro u v
  let e := representedTracialL4SandwichSpaceEquiv (G := G) (ι := κ)
  exact ((congrArg (fun t : representedTracialL4SandwichSpace G κ =>
    representedCompletedTraceDualAmplification (G := G) (κ := κ) y t u v)
      (e.symm_apply_apply x)).symm.trans
    (representedCompletedTraceDualAmplification_entry (G := G) (ι := ι) (κ := κ)
      y (e x) u v)).symm

theorem representedFullDualOppositeAmplification_coordinates
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedFullDualOppositeAmplification (G := G) (κ := κ)
        (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := ι) y) =
      representedOppositeTraceDualAmplification (G := G) (κ := κ) y := by
  unfold representedFullDualOppositeAmplification
  rw [← representedTracialFourThirdsFullDualCoordinates_transpose,
    representedFullDualAmplification_coordinates]
  rfl

/-- The ordinary dual matrix norm is the supremum of its literal finite amplification norms. -/
def representedFullDualMatrixNorm {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) : ℝ :=
  sSup (Set.range (fun k : ℕ =>
    ‖representedFullDualAmplification (G := G) (κ := Fin k) Y‖))

/-- The opposite dual matrix norm, with its transpose convention visible in the definition. -/
def representedFullDualOppositeMatrixNorm {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) : ℝ :=
  representedFullDualMatrixNorm (G := G) Y.transpose

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Full-dual surjectivity proves finiteness for every matrix of functionals. -/
theorem representedFullDualCbValues_bddAbove {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    BddAbove (Set.range (fun k : ℕ =>
      ‖representedFullDualAmplification (G := G) (κ := Fin k) Y‖)) := by
  obtain ⟨y, rfl⟩ := representedTracialFourThirdsFullDualCoordinates_surjective (G := G) Y
  simpa only [representedFullDualAmplification_coordinates] using
    representedTraceDualCbValues_bddAbove y

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem representedFullDualOppositeCbValues_bddAbove {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    BddAbove (Set.range (fun k : ℕ =>
      ‖representedFullDualOppositeAmplification (G := G) (κ := Fin k) Y‖)) :=
  representedFullDualCbValues_bddAbove Y.transpose

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The cb supremum is attained at the matrix size for every functional matrix. -/
theorem representedFullDualMatrixNorm_eq_same_level {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedFullDualMatrixNorm (G := G) Y =
      ‖representedFullDualAmplification (G := G) (κ := Fin n) Y‖ := by
  obtain ⟨y, rfl⟩ := representedTracialFourThirdsFullDualCoordinates_surjective (G := G) Y
  unfold representedFullDualMatrixNorm
  simp only [representedFullDualAmplification_coordinates]
  exact representedTraceDualCbNorm_eq_matrixNorm y

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The ordinary convention requires transposition of the density. -/
theorem representedFullDualMatrixNorm_coordinates {n : ℕ}
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedFullDualMatrixNorm (G := G)
        (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n) y) =
      representedTracialFourThirdsSandwichNorm
        (representedTracialFourThirdsMatrixTranspose (G := G) (ι := Fin n) y) := by
  unfold representedFullDualMatrixNorm
  simp only [representedFullDualAmplification_coordinates]
  exact representedTraceDualCbNorm_eq_fourThirdsSandwichTranspose y

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Transposed density coordinates have exactly the q sandwich norm in the ordinary dual. -/
theorem representedFullDualMatrixNorm_transposed_coordinates {n : ℕ}
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedFullDualMatrixNorm (G := G)
        (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n) y).transpose =
      representedTracialFourThirdsSandwichNorm y := by
  rw [← representedTracialFourThirdsFullDualCoordinates_transpose,
    representedFullDualMatrixNorm_coordinates, representedTracialFourThirdsMatrixTranspose_transpose]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Untransposed density coordinates have the same norm in the explicit opposite dual. -/
theorem representedFullDualOppositeMatrixNorm_coordinates {n : ℕ}
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedFullDualOppositeMatrixNorm (G := G)
        (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n) y) =
      representedTracialFourThirdsSandwichNorm y :=
  representedFullDualMatrixNorm_transposed_coordinates y

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualAmplification_add
    (Y Z : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedFullDualAmplification (G := G) (κ := κ) (Y + Z) =
      representedFullDualAmplification (G := G) (κ := κ) Y +
        representedFullDualAmplification (G := G) (κ := κ) Z := by
  ext x u v
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem representedFullDualAmplification_smul
    (c : ℂ) (Y : Matrix ι ι (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedFullDualAmplification (G := G) (κ := κ) (c • Y) =
      c • representedFullDualAmplification (G := G) (κ := κ) Y := by
  ext x u v
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem representedFullDualMatrixNorm_nonneg {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    0 ≤ representedFullDualMatrixNorm (G := G) Y := by
  rw [representedFullDualMatrixNorm_eq_same_level]
  exact norm_nonneg _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem representedFullDualMatrixNorm_add_le {n : ℕ}
    (Y Z : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedFullDualMatrixNorm (G := G) (Y + Z) ≤
      representedFullDualMatrixNorm (G := G) Y + representedFullDualMatrixNorm (G := G) Z := by
  simp only [representedFullDualMatrixNorm_eq_same_level, representedFullDualAmplification_add]
  exact norm_add_le _ _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem representedFullDualMatrixNorm_smul {n : ℕ}
    (c : ℂ) (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedFullDualMatrixNorm (G := G) (c • Y) =
      ‖c‖ * representedFullDualMatrixNorm (G := G) Y := by
  simp only [representedFullDualMatrixNorm_eq_same_level, representedFullDualAmplification_smul,
    norm_smul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem representedFullDualMatrixNorm_eq_zero_iff {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedFullDualMatrixNorm (G := G) Y = 0 ↔ Y = 0 := by
  obtain ⟨y, rfl⟩ := representedTracialFourThirdsFullDualCoordinates_surjective (G := G) Y
  rw [representedFullDualMatrixNorm_coordinates, representedTracialFourThirdsSandwichNorm_eq_zero_iff]
  constructor
  · intro h
    have hy : y = 0 := by
      have ht := congrArg (representedTracialFourThirdsMatrixTranspose (G := G) (ι := Fin n)) h
      simpa only [representedTracialFourThirdsMatrixTranspose_transpose, map_zero] using ht
    simp only [hy, map_zero]
  · intro h
    have hy : y = 0 :=
      (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n)).injective
        (h.trans (map_zero _).symm)
    simp only [hy, map_zero]

end Parcet.GroupTrace
