import Parcet.GroupTrace.TracialCalderonCoordinates
import Parcet.GroupTrace.TracialFullDualMatrixFourier
import Parcet.GroupTrace.TracialL4SandwichScalarLevel
import Parcet.Analysis.IsometricDualTransport

/-!
# Full dual matrix norms evaluated on the independent Calderón spaces

Every scalar functional is present, by full trace duality. Each literal
amplification is transported onto the entire independent matrix quotient.
Its genuine cb supremum equals the previously constructed full-dual
matrix norm, so the q realization has no trace-range restriction and no
assumed matrix-norm compatibility. The scalar L4 space is independently
identified with its level-one quarter quotient as well.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis
open scoped Matrix.L2OpNorm
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedRing
  calderonDirectRangeNormedGroup calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexNormedAlgebra calderonDirectRangeComplexModule
  calderonDirectRangeComplexNormedSpace calderonDirectDualNormedGroup
  calderonDirectDualSeminormedGroup calderonDirectDualComplexNormedSpace
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

attribute [local instance] representedTracialCalderonNormedGroup
  representedTracialCalderonSeminormedGroup representedTracialCalderonAddCommGroup
  representedTracialCalderonAddCommMonoid representedTracialCalderonNorm
  representedTracialCalderonNormedSpace representedTracialCalderonModule
  representedTracialCalderonComplete

variable {G : Type*} [Group G] [DecidableEq G] {n k : ℕ}

/-- At scalar level the whole quotient has the exact original completed L4 norm. -/
noncomputable def representedScalarCalderonEquiv :
    representedTracialL4Completion (G := G) (ι := Fin 1) ≃ₗᵢ[ℂ]
      representedTracialCalderonSpace G (Fin 1) :=
  (show representedTracialL4Completion (G := G) (ι := Fin 1) ≃ₗᵢ[ℂ]
      representedTracialL4SandwichSpace G (Fin 1) from
    { toLinearEquiv := (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := Fin 1)).symm
      norm_map' x := representedTracialL4SandwichNorm_finOne x }).trans
    (representedTracialCalderonEquiv (G := G) (ι := Fin 1))

/-- The entire Banach dual transports isometrically onto the scalar Calderón dual. -/
noncomputable def representedScalarCalderonDualEquiv :
    NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := Fin 1)) ≃ₗᵢ[ℂ]
      NormedSpace.Dual ℂ (representedTracialCalderonSpace G (Fin 1)) :=
  isometricDualTransport
    (E := representedTracialL4Completion (G := G) (ι := Fin 1))
    (F := representedTracialCalderonSpace G (Fin 1))
    (representedScalarCalderonEquiv (G := G))

theorem representedScalarCalderonDualEquiv_apply
    (f : NormedSpace.Dual ℂ (representedTracialL4Completion (G := G) (ι := Fin 1)))
    (x : representedTracialCalderonSpace G (Fin 1)) :
    representedScalarCalderonDualEquiv (G := G) f x =
      f (representedTracialCalderonCompletionEquiv (G := G) 1 x) := rfl

/-- An arbitrary full-dual matrix acts on the entire independently normed matrix quotient. -/
noncomputable def representedCalderonFullDualAmplification
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) (k : ℕ) :
    representedTracialCalderonSpace G (Fin k) →L[ℂ]
      Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ :=
  isometricOperatorTransport
    (E := representedTracialL4SandwichSpace G (Fin k))
    (F := representedTracialCalderonSpace G (Fin k))
    (Z := Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)
    (representedTracialCalderonEquiv (G := G) (ι := Fin k))
    (representedFullDualAmplification (G := G) (κ := Fin k) Y)

theorem representedCalderonFullDualAmplification_entry
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1))))
    (x : representedTracialL4SandwichSpace G (Fin k)) (u v : Fin n × Fin k) :
    representedCalderonFullDualAmplification Y k (representedTracialCalderonEquiv x) u v =
      Y u.1 v.1 (representedTracialL4Entry (G := G) u.2 v.2
        (representedTracialL4SandwichSpaceEquiv (G := G) (ι := Fin k) x)) := by
  simp only [representedCalderonFullDualAmplification, isometricOperatorTransport_apply,
    LinearIsometryEquiv.symm_apply_apply, representedFullDualAmplification_entry]

theorem representedCalderonFullDualAmplification_norm
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) (k : ℕ) :
    ‖representedCalderonFullDualAmplification Y k‖ =
      ‖representedFullDualAmplification (G := G) (κ := Fin k) Y‖ :=
  (isometricOperatorTransport (representedTracialCalderonEquiv (G := G) (ι := Fin k))).norm_map _

theorem representedCalderonFullDualAmplification_entry_all
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1))))
    (x : representedTracialCalderonSpace G (Fin k)) (u v : Fin n × Fin k) :
    representedCalderonFullDualAmplification Y k x u v =
      Y u.1 v.1 (representedTracialL4MatrixCoordinatesEquiv (G := G) (ι := Fin k)
        (representedTracialCalderonCompletionEquiv (G := G) k x) u.2 v.2) :=
  representedFullDualAmplification_entry (G := G) (ι := Fin n) (κ := Fin k) Y
    ((representedTracialCalderonEquiv (G := G) (ι := Fin k)).symm x) u v

/-- Literal amplification of arbitrary functionals on the same scalar Calderón space. -/
theorem representedCalderonFullDualAmplification_canonical_entry
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1))))
    (x : representedTracialCalderonSpace G (Fin k)) (u v : Fin n × Fin k) :
    representedCalderonFullDualAmplification Y k x u v =
      representedScalarCalderonDualEquiv (G := G) (Y u.1 v.1)
        (representedTracialCalderonMatrixCoordinatesEquiv (G := G) k x u.2 v.2) :=
  (representedCalderonFullDualAmplification_entry_all (G := G) (n := n) (k := k) Y x u v).trans
    ((congrArg (Y u.1 v.1)
      (representedTracialCalderonMatrixCoordinatesEquiv_completion
        (G := G) (n := k) x u.2 v.2)).symm.trans
        (representedScalarCalderonDualEquiv_apply (G := G) (Y u.1 v.1)
          (representedTracialCalderonMatrixCoordinatesEquiv (G := G) k x u.2 v.2)).symm)

/-- The independent cb supremum over the actual Calderón domains. -/
noncomputable def representedCalderonFullDualMatrixNorm
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖representedCalderonFullDualAmplification Y k‖))

theorem representedCalderonFullDualMatrixNorm_eq
    (Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
      (representedTracialL4Completion (G := G) (ι := Fin 1)))) :
    representedCalderonFullDualMatrixNorm Y = representedFullDualMatrixNorm (G := G) Y := by
  unfold representedCalderonFullDualMatrixNorm representedFullDualMatrixNorm
  simp only [representedCalderonFullDualAmplification_norm]

theorem representedCalderonFullDualMatrixNorm_transposed_coordinates
    (y : representedTracialFourThirdsCompletion (G := G) (ι := Fin n)) :
    representedCalderonFullDualMatrixNorm
        (representedTracialFourThirdsFullDualCoordinates (G := G) (ι := Fin n) y).transpose =
      representedTracialFourThirdsSandwichNorm y := by
  rw [representedCalderonFullDualMatrixNorm_eq,
    representedFullDualMatrixNorm_transposed_coordinates]

/-- The already complete carrier has exactly the independently specified canonical dual norm. -/
theorem representedFullDualMatrixSpace_norm_eq_calderon
    (Y : representedFullDualMatrixSpace G n) :
    ‖Y‖ = representedCalderonFullDualMatrixNorm
      (representedFullDualMatrixSpaceLinearEquiv (G := G) (n := n) Y) := by
  rw [representedCalderonFullDualMatrixNorm_eq]
  rfl

/-- The canonical q coordinates use the opposite matrix order explicitly. -/
theorem representedTracialFourThirdsFullDualMatrixEquiv_entry
    (y : representedTracialFourThirdsSandwichSpace G (Fin n)) (i j : Fin n) :
    representedFullDualMatrixSpaceLinearEquiv (G := G) (n := n)
        (representedTracialFourThirdsFullDualMatrixEquiv (G := G) (n := n) y) i j =
      representedTracialFourThirdsTraceMap (G := G) (ι := Fin 1)
        (representedTracialFourThirdsEntry (G := G) j i
          (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := Fin n) y)) :=
  (congrArg (fun Y : Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ
    (representedTracialL4Completion (G := G) (ι := Fin 1))) => Y i j)
      (representedTracialFourThirdsFullDualMatrixEquiv_coordinates (G := G) (n := n) y)).trans
        (representedTracialFourThirdsFullDualCoordinates_entry (G := G) (ι := Fin n)
          (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := Fin n) y) j i)

end Parcet.GroupTrace
