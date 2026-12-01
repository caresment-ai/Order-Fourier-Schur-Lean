import Parcet.Recovery.FiniteInverseQuarterAmplifications
import Parcet.Recovery.FiniteInverseQuarterZero
import Parcet.Analysis.CalderonCoreNorm

/-!
# The inverse quarter interpolation bound from genuine scalar marginals

The endpoint interface is the proved implication from uniform norms of
actual matrix amplifications to the norm of the L1 endpoint inclusion.
For every endpoint satisfying that interface, the explicit regularized
family and its continuous cost give the independent Calderón bound.
The intended concrete endpoint is instantiated separately.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace Filter Set
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] finiteMatrixCStarAlgebra
local instance finiteCalderonInverseOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance finiteCalderonInverseStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

local instance finiteCalderonInverseFamilyGroup
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁) :
    NormedAddCommGroup (CalderonFamily j) := calderonFamilyGroup j
local instance finiteCalderonInverseFamilySeminormed
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁) :
    SeminormedAddCommGroup (CalderonFamily j) :=
  (finiteCalderonInverseFamilyGroup j).toSeminormedAddCommGroup
local instance finiteCalderonInverseFamilyNorm
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁) : Norm (CalderonFamily j) :=
  (finiteCalderonInverseFamilyGroup j).toNorm

theorem finite_positive_log_exp {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    NormedSpace.exp ℂ (scalarBlockLift (A := A) (CFC.log a)) =
      scalarBlockLift (A := A) a := by
  rw [scalarBlockLift_exp, positiveMatrix_exp_log ha]

theorem finite_inverseQuarter_right_of_amplifications
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (hendpoint : ∀ (F : Matrix (A × ι) (A × ι) ℂ) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : Matrix (A × Fin k) (A × Fin k) ℂ,
        ‖finiteL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (a b : Matrix ι ι ℂ) (U : Matrix (A × ι) (A × ι) ℂ)
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (hz : z.re = 1) :
    ‖j (inverseQuarterFamily (scalarBlockLift (A := A) (CFC.log a))
      (scalarBlockLift (A := A) (CFC.log b)) U δ z)‖ ≤
      finiteInverseQuarterCost a b U δ := by
  apply hendpoint _ _ (finiteInverseQuarterCost_pos a b U hδ).le
  intro k Y
  exact finiteInverseQuarterFamily_amplification_bound a b U hδ z hz Y

/-- Removal of the source regularization before using the optimized margins. -/
theorem finite_calderonCoreNorm_le_inverse_cost
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    {a b : Matrix ι ι ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X U : Matrix (A × ι) (A × ι) ℂ)
    (hU : U = scalarBlockLift (A := A) a * X * scalarBlockLift (A := A) b)
    (hright : ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, z.re = 1 →
      ‖j (inverseQuarterFamily (scalarBlockLift (A := A) (CFC.log a))
        (scalarBlockLift (A := A) (CFC.log b)) U δ z)‖ ≤
          finiteInverseQuarterCost a b U δ) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤
      finiteInverseQuarterCost a b U 0 ^ (1 / 4 : ℝ) := by
  have hU' : U =
      NormedSpace.exp ℂ (scalarBlockLift (A := A) (CFC.log a)) * X *
        NormedSpace.exp ℂ (scalarBlockLift (A := A) (CFC.log b)) := by
    rw [finite_positive_log_exp ha, finite_positive_log_exp hb]
    exact hU
  exact inverseQuarterFamily_reconstructed_coreNorm_limit
    (A := Matrix (A × ι) (A × ι) ℂ) (E₁ := E₁) j
    (scalarBlockLift (A := A) (CFC.log a))
    (scalarBlockLift (A := A) (CFC.log b)) X U hU'
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint a))
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint b))
    (finiteInverseQuarterCost a b U)
    (finiteInverseQuarterCost_continuous a b U).continuousAt
    (fun _ hδ => finiteInverseQuarterCost_pos a b U hδ) hright

/-- Genuine inverse interpolation estimate, with only the explicit L1
endpoint norm interface remaining for its separately constructed carrier. -/
theorem finite_calderonCoreNorm_le_of_marginals
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (hendpoint : ∀ (F : Matrix (A × ι) (A × ι) ℂ) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : Matrix (A × Fin k) (A × Fin k) ℂ,
        ‖finiteL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    {a b : Matrix ι ι ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X U : Matrix (A × ι) (A × ι) ℂ)
    (hU : U = scalarBlockLift (A := A) a * X * scalarBlockLift (A := A) b)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hrow : scalarPartialTrace (A := A) ((U * star U) ^ 2) ≤ (lam : ℂ) • a ^ 8)
    (hcol : scalarPartialTrace (A := A) ((star U * U) ^ 2) ≤ (lam : ℂ) • b ^ 8) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤ lam ^ (1 / 4 : ℝ) := by
  have hlim := finite_calderonCoreNorm_le_inverse_cost j ha hb X U hU
    (fun _ hδ z hz => finite_inverseQuarter_right_of_amplifications
      j hendpoint a b U hδ z hz)
  have hc0 : 0 ≤ finiteInverseQuarterCost a b U 0 := by
    simp only [finiteInverseQuarterCost, add_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact hlim.trans (Real.rpow_le_rpow hc0
    (finiteInverseQuarterCost_zero_le ha hb U hlam hrow hcol) (by norm_num))

end Parcet.Recovery
