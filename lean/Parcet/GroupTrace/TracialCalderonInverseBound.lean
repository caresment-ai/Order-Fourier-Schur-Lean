import Parcet.GroupTrace.TracialInverseQuarterAmplifications
import Parcet.GroupTrace.TracialInverseQuarterZero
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
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery Filter Set
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] rectangularTraceFactorRangeCStar rectangularTraceFactorRangeSemigroup
  rectangularTraceFactorRangeStarMul rectangularTraceFactorRangeModule
  rectangularTraceFactorRangeGroup rectangularTraceFactorRangeSeminormed
  rectangularTraceFactorRangeSpace rectangularTraceFactorOrder rectangularTraceFactorStarOrder
  rectangularTraceFactorScalarOrder rectangularTraceFactorScalarStarOrder
  rectangularTraceFactorOperatorRealSMul

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

local instance tracialCalderonInverseRangeRing :
    NormedRing (matrixActionRange (G := G) (ι := ι)) :=
  (rectangularTraceFactorRangeCStar (G := G) (n := ι)).toNormedRing
local instance tracialCalderonInverseRangeGroup :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) :=
  { (rectangularTraceFactorRangeCStar (G := G) (n := ι)).toNormedRing with }
local instance tracialCalderonInverseRangeSeminormed :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) :=
  tracialCalderonInverseRangeGroup.toSeminormedAddCommGroup
local instance tracialCalderonInverseRangeNorm :
    Norm (matrixActionRange (G := G) (ι := ι)) :=
  tracialCalderonInverseRangeGroup.toNorm
local instance tracialCalderonInverseRangeAlgebra :
    NormedAlgebra ℂ (matrixActionRange (G := G) (ι := ι)) :=
  (rectangularTraceFactorRangeCStar (G := G) (n := ι)).toNormedAlgebra
local instance tracialCalderonInverseRangeModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) :=
  tracialCalderonInverseRangeAlgebra.toAlgebra.toModule
local instance tracialCalderonInverseRangeSpace :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := ι)) :=
  NormedAlgebra.toNormedSpace (matrixActionRange (G := G) (ι := ι))

local instance tracialCalderonInverseOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) := StarOrderedRing.toIsOrderedAddMonoid
local instance tracialCalderonInverseFamilyGroup
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁) :
    NormedAddCommGroup (CalderonFamily j) := calderonFamilyGroup j
local instance tracialCalderonInverseFamilySeminormed
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁) :
    SeminormedAddCommGroup (CalderonFamily j) :=
  (tracialCalderonInverseFamilyGroup j).toSeminormedAddCommGroup
local instance tracialCalderonInverseFamilyNorm
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁) : Norm (CalderonFamily j) :=
  (tracialCalderonInverseFamilyGroup j).toNorm

theorem represented_positive_log_exp {a : Matrix ι ι ℂ} (ha : a.PosDef) :
    NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log a)) =
      representedScalarMatrix (G := G) a := by
  rw [← representedScalarMatrix_exp, positiveMatrix_exp_log ha]

theorem represented_inverseQuarter_right_of_amplifications
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (hendpoint : ∀ (F : matrixActionRange (G := G) (ι := ι)) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
        ‖representedL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    (a b : Matrix ι ι ℂ) (U : matrixActionRange (G := G) (ι := ι))
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (hz : z.re = 1) :
    ‖j (inverseQuarterFamily (representedScalarMatrix (G := G) (CFC.log a))
      (representedScalarMatrix (G := G) (CFC.log b)) U δ z)‖ ≤
      representedInverseQuarterCost a b U δ := by
  apply hendpoint _ _ (representedInverseQuarterCost_pos a b U hδ).le
  intro k Y
  exact representedInverseQuarterFamily_amplification_bound a b U hδ z hz Y

/-- Removal of the source regularization before using the optimized margins. -/
theorem represented_calderonCoreNorm_le_inverse_cost
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    {a b : Matrix ι ι ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X U : matrixActionRange (G := G) (ι := ι))
    (hU : U = representedScalarMatrix (G := G) a * X * representedScalarMatrix (G := G) b)
    (hright : ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, z.re = 1 →
      ‖j (inverseQuarterFamily (representedScalarMatrix (G := G) (CFC.log a))
        (representedScalarMatrix (G := G) (CFC.log b)) U δ z)‖ ≤
          representedInverseQuarterCost a b U δ) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤
      representedInverseQuarterCost a b U 0 ^ (1 / 4 : ℝ) := by
  have hU' : U =
      NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log a)) * X *
        NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log b)) := by
    rw [represented_positive_log_exp ha, represented_positive_log_exp hb]
    exact hU
  exact inverseQuarterFamily_reconstructed_coreNorm_limit
    (A := matrixActionRange (G := G) (ι := ι)) (E₁ := E₁) j
    (representedScalarMatrix (G := G) (CFC.log a))
    (representedScalarMatrix (G := G) (CFC.log b)) X U hU'
    (representedScalarMatrix_selfAdjoint _ (finiteMatrixLog_selfAdjoint a))
    (representedScalarMatrix_selfAdjoint _ (finiteMatrixLog_selfAdjoint b))
    (representedInverseQuarterCost a b U)
    (representedInverseQuarterCost_continuous a b U).continuousAt
    (fun _ hδ => representedInverseQuarterCost_pos a b U hδ) hright

/-- Genuine inverse interpolation estimate, with only the explicit L1
endpoint norm interface remaining for its separately constructed carrier. -/
theorem represented_calderonCoreNorm_le_of_marginals
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (hendpoint : ∀ (F : matrixActionRange (G := G) (ι := ι)) (K : ℝ), 0 ≤ K →
      (∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
        ‖representedL1EntryAmplification F X‖ ≤ K * ‖X‖) → ‖j F‖ ≤ K)
    {a b : Matrix ι ι ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (X U : matrixActionRange (G := G) (ι := ι))
    (hU : U = representedScalarMatrix (G := G) a * X * representedScalarMatrix (G := G) b)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hrow : representedScalarPartialTrace (G := G) (ι := ι) ((U * star U) ^ 2) ≤ (lam : ℂ) • a ^ 8)
    (hcol : representedScalarPartialTrace (G := G) (ι := ι) ((star U * U) ^ 2) ≤ (lam : ℂ) • b ^ 8) :
    calderonCoreNorm j ((1 / 4 : ℝ) : ℂ) X ≤ lam ^ (1 / 4 : ℝ) := by
  have hlim := represented_calderonCoreNorm_le_inverse_cost j ha hb X U hU
    (fun _ hδ z hz => represented_inverseQuarter_right_of_amplifications
      j hendpoint a b U hδ z hz)
  have hc0 : 0 ≤ representedInverseQuarterCost a b U 0 := by
    simp only [representedInverseQuarterCost, add_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact hlim.trans (Real.rpow_le_rpow hc0
    (representedInverseQuarterCost_zero_le ha hb U hlam hrow hcol) (by norm_num))

end Parcet.GroupTrace
