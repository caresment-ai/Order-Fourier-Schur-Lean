import Parcet.Recovery.FiniteL1CbSpace
import Parcet.Recovery.FiniteCalderonDirect

/-! # Concrete finite predual endpoints at every canonical matrix size -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Every integer matrix level uses the actual supremum of trace-functional amplifications. -/
theorem finiteL1CbToDual_endpoint (n : ℕ) (y : finiteL1CbSpace A (Fin n))
    (L R : Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (A × Fin n) (A × Fin n) ℂ) :
    ‖finiteL1CbToDual A (Fin n) y (scalarBlockSandwich R L Q)‖ ≤
      ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖ := by
  let Y := finiteL1CbSpaceEquiv A (Fin n) y
  have h := (finiteL1Amplification_norm_le_iff_tests Y (finiteL1CbNorm Y)
    (finiteL1CbNorm_nonneg Y)).mp (finiteL1Amplification_le_cbNorm Y n) L R
  rw [finiteL1CbToDual_apply, ← scalarBlockSandwich_trace_transpose]
  calc
    _ ≤ ‖finiteTraceDensityFunctional (scalarBlockSandwich L R Y)‖ * ‖Q‖ :=
      (finiteTraceDensityFunctional (scalarBlockSandwich L R Y)).le_opNorm Q
    _ ≤ (finiteL1CbNorm Y * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R)) * ‖Q‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg Q)
    _ = _ := rfl

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

/-- The direct comparison has no endpoint hypothesis: its carrier is the actual finite cb predual. -/
theorem finiteCalderon_sandwich_le_core (n : ℕ)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    schattenFourSandwichNorm X ≤
      ‖calderonCore (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ) X‖ :=
  finiteCalderon_sandwich_le_core_of_endpoint
    (finiteL1CbInclusion A (Fin n)) (finiteL1CbToDual A (Fin n))
    (finiteL1CbToDual_inclusion) (finiteL1CbToDual_endpoint n) X

end Parcet.Recovery
