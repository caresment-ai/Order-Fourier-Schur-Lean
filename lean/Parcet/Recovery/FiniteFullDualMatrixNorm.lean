import Parcet.Recovery.FiniteFullDualMatrixPairing
import Parcet.Recovery.FiniteFullDualMatrixSandwich
import Parcet.Recovery.FiniteCalderonIdentification
import Parcet.Analysis.IsometricDualTransport

/-!
# Matrix dual norms defined on the independent Calderón quotients

An arbitrary matrix of full scalar S4 functionals is amplified by literal
entry evaluation. The source of each amplification is the entire
independent Calderón quotient at that matrix level. Its cb supremum is
proved finite and equal to the genuine S8/3--S4/3 sandwich norm in
explicitly transposed density coordinates. The supremum is attained at
the size of the functional matrix. No partial-transpose isometry is used.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {A : Type*} [Fintype A] [DecidableEq A] {n k : ℕ}

/-- Literal evaluation transported onto the entire independently constructed quotient. -/
def finiteCalderonFullDualAmplification
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A)))
    (k : ℕ) : finiteSchattenFourCalderonSpace A k →L[ℂ]
      Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ :=
  isometricOperatorTransport (finiteSchattenFourCalderonEquiv (A := A) k)
    (finiteFullDualAmplification (κ := Fin k) Y)

@[simp] theorem finiteCalderonFullDualAmplification_apply
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A)))
    (X : SchattenFourSandwichSpace A (Fin k)) :
    finiteCalderonFullDualAmplification Y k (finiteSchattenFourCalderonEquiv k X) =
      finiteFullDualAmplification (κ := Fin k) Y X := by
  simp only [finiteCalderonFullDualAmplification, isometricOperatorTransport_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem finiteCalderonFullDualAmplification_norm
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) (k : ℕ) :
    ‖finiteCalderonFullDualAmplification Y k‖ = ‖finiteFullDualAmplification (κ := Fin k) Y‖ :=
  (isometricOperatorTransport (finiteSchattenFourCalderonEquiv (A := A) k)).norm_map _

/-- The cb supremum is defined using the actual canonical Calderón matrix domains. -/
def finiteFullDualMatrixNorm
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖finiteCalderonFullDualAmplification Y k‖))

theorem finiteFullDualAmplification_transposed_opNorm_le
    (Y : Matrix (A × Fin n) (A × Fin n) ℂ) (k : ℕ) :
    ‖finiteFullDualAmplification (κ := Fin k)
      (finiteSchattenFourFullDualCoordinates Y).transpose‖ ≤ finiteFourThirdSandwichNorm Y := by
  apply ContinuousLinearMap.opNorm_le_bound _ (finiteFourThirdSandwichNorm_nonneg Y)
  intro X
  rw [finiteFullDualAmplification_transposed_coordinates]
  exact finiteEntryPairingAmplification_bound_of_fourThirds_tests Y _
    (finiteFourThirdSandwichNorm_nonneg Y) (finiteFourThirdSandwichNorm_bound Y)
      (schattenFourSandwichSpaceLinearEquiv X)

theorem finiteFourThirdSandwichNorm_le_fullDualAmplification
    (Y : Matrix (A × Fin n) (A × Fin n) ℂ) :
    finiteFourThirdSandwichNorm Y ≤ ‖finiteFullDualAmplification (κ := Fin n)
      (finiteSchattenFourFullDualCoordinates Y).transpose‖ := by
  refine finiteFourThirdSandwichNorm_le Y _ (norm_nonneg _) ?_
  apply finiteFourThirds_tests_bound_of_entryPairingAmplification Y _ (norm_nonneg _)
  intro X
  let U := (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm X
  have h := (finiteFullDualAmplification (κ := Fin n)
    (finiteSchattenFourFullDualCoordinates Y).transpose).le_opNorm U
  rw [finiteFullDualAmplification_transposed_coordinates] at h
  exact h

theorem finiteFullDualAmplification_transposed_opNorm
    (Y : Matrix (A × Fin n) (A × Fin n) ℂ) :
    ‖finiteFullDualAmplification (κ := Fin n)
      (finiteSchattenFourFullDualCoordinates Y).transpose‖ = finiteFourThirdSandwichNorm Y :=
  le_antisymm (finiteFullDualAmplification_transposed_opNorm_le Y n)
    (finiteFourThirdSandwichNorm_le_fullDualAmplification Y)

omit [DecidableEq A] in
/-- Full finite Banach duality represents every functional matrix, including size zero. -/
theorem finiteFullDualTransposedCoordinates_surjective :
    Function.Surjective (fun Y : Matrix (A × Fin n) (A × Fin n) ℂ =>
      (finiteSchattenFourFullDualCoordinates Y).transpose) := by
  intro Y
  refine ⟨finiteSchattenFourFullDualCoordinates.symm Y.transpose, ?_⟩
  simp only [LinearEquiv.apply_symm_apply, Matrix.transpose_transpose]

theorem finiteFullDualCbValues_bddAbove
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    BddAbove (Set.range (fun k : ℕ => ‖finiteCalderonFullDualAmplification Y k‖)) := by
  obtain ⟨Z, rfl⟩ := finiteFullDualTransposedCoordinates_surjective Y
  refine ⟨finiteFourThirdSandwichNorm Z, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [finiteCalderonFullDualAmplification_norm]
  exact finiteFullDualAmplification_transposed_opNorm_le Z k

/-- The independently defined cb supremum equals the concrete q norm, with transpose visible. -/
theorem finiteFullDualMatrixNorm_transposed_coordinates
    (Y : Matrix (A × Fin n) (A × Fin n) ℂ) :
    finiteFullDualMatrixNorm (finiteSchattenFourFullDualCoordinates Y).transpose =
      finiteFourThirdSandwichNorm Y := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [finiteCalderonFullDualAmplification_norm]
    exact finiteFullDualAmplification_transposed_opNorm_le Y k
  · have h := le_csSup
      (finiteFullDualCbValues_bddAbove (finiteSchattenFourFullDualCoordinates Y).transpose)
      (Set.mem_range_self n)
    rw [finiteCalderonFullDualAmplification_norm,
      finiteFullDualAmplification_transposed_opNorm] at h
    exact h

theorem finiteFullDualMatrixNorm_eq_same_level
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    finiteFullDualMatrixNorm Y = ‖finiteFullDualAmplification (κ := Fin n) Y‖ := by
  obtain ⟨Z, rfl⟩ := finiteFullDualTransposedCoordinates_surjective Y
  rw [finiteFullDualMatrixNorm_transposed_coordinates,
    finiteFullDualAmplification_transposed_opNorm]

omit [DecidableEq A] in
theorem finiteFullDualAmplification_add
    (Y Z : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    finiteFullDualAmplification (κ := Fin k) (Y + Z) =
      finiteFullDualAmplification (κ := Fin k) Y + finiteFullDualAmplification (κ := Fin k) Z := by
  ext X u v
  rfl

omit [DecidableEq A] in
theorem finiteFullDualAmplification_smul (c : ℂ)
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    finiteFullDualAmplification (κ := Fin k) (c • Y) =
      c • finiteFullDualAmplification (κ := Fin k) Y := by
  ext X u v
  rfl

theorem finiteFullDualMatrixNorm_nonneg
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    0 ≤ finiteFullDualMatrixNorm Y := by
  rw [finiteFullDualMatrixNorm_eq_same_level]
  exact norm_nonneg _

theorem finiteFullDualMatrixNorm_add_le
    (Y Z : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    finiteFullDualMatrixNorm (Y + Z) ≤ finiteFullDualMatrixNorm Y + finiteFullDualMatrixNorm Z := by
  simp only [finiteFullDualMatrixNorm_eq_same_level, finiteFullDualAmplification_add]
  exact norm_add_le _ _

theorem finiteFullDualMatrixNorm_smul (c : ℂ)
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    finiteFullDualMatrixNorm (c • Y) = ‖c‖ * finiteFullDualMatrixNorm Y := by
  simp only [finiteFullDualMatrixNorm_eq_same_level, finiteFullDualAmplification_smul, norm_smul]
  exact norm_smul c (finiteFullDualAmplification (κ := Fin n) Y)

@[simp] theorem finiteFullDualMatrixNorm_eq_zero_iff
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    finiteFullDualMatrixNorm Y = 0 ↔ Y = 0 := by
  obtain ⟨Z, rfl⟩ := finiteFullDualTransposedCoordinates_surjective Y
  rw [finiteFullDualMatrixNorm_transposed_coordinates, finiteFourThirdSandwichNorm_eq_zero_iff]
  constructor
  · rintro rfl
    simp only [map_zero, Matrix.transpose_zero]
  · intro h
    apply finiteSchattenFourFullDualCoordinates.injective
    have ht := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_transpose, Matrix.transpose_zero, map_zero] using ht

end Parcet.Recovery
