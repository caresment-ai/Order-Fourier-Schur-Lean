import Parcet.Recovery.SchattenFourThirdSpace
import Parcet.Analysis.DualNormingWitness
import Parcet.Analysis.IntegratedPairingLimit
import Parcet.GroupTrace.ConcreteCutInterpolation

/-!
# The fractional-moment formula for the finite four-thirds norm

This identifies the trace-functional norm with the actual fractional
trace root of the matrix row Gram. The upper bound is the proved
four/four-thirds Holder inequality; the converse uses the regularized
norming witnesses, including singular and zero Gram matrices.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm

variable {A : Type*} [Fintype A] [DecidableEq A]

attribute [local instance] finiteMatrixCStarAlgebra

local instance finiteFourThirdSpectralOrder : PartialOrder (Matrix A A ℂ) :=
  CStarAlgebra.spectralOrder _

local instance finiteFourThirdStarOrderedRing : StarOrderedRing (Matrix A A ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- The fractional row-Gram trace moment, before taking its three-quarter power. -/
def schattenFourThirdMoment (Y : Matrix A A ℂ) : ℝ :=
  dualTraceMoment (finiteMatrixTraceCLM (σ := A)).toLinearMap Y.conjTranspose 0

theorem schattenFourThirdMoment_nonneg (Y : Matrix A A ℂ) :
    0 ≤ schattenFourThirdMoment Y :=
  dualTraceMoment_nonneg (finiteMatrixTraceCLM (σ := A)).toLinearMap
    finiteMatrixTraceCLM_positive Y.conjTranspose

/-- The concrete fractional trace root, written with square roots for comparison. -/
def schattenFourThird (Y : Matrix A A ℂ) : ℝ :=
  Real.sqrt (schattenFourThirdMoment Y) * Real.sqrt (Real.sqrt (schattenFourThirdMoment Y))

theorem schattenFourThird_nonneg (Y : Matrix A A ℂ) : 0 ≤ schattenFourThird Y :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem schattenFourTraceFunctional_norm_le (Y : Matrix A A ℂ) :
    ‖schattenFourTraceFunctional Y‖ ≤ schattenFourThird Y := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · have hY : Y = 0 := Subsingleton.elim _ _
    rw [hY, schattenFourTraceFunctional_zero, norm_zero]
    exact schattenFourThird_nonneg _
  · apply ContinuousLinearMap.opNorm_le_bound _ (schattenFourThird_nonneg Y)
    intro X
    let F := schattenFourSpaceLinearEquiv X
    have h := actual_pairing_unregularized (finiteMatrixTraceCLM (σ := A))
      finiteMatrixTraceCLM_positive finiteMatrixTraceCLM_cauchy_schwarz
      finiteMatrixTraceCLM_absolute_pairing F Y.conjTranspose
    have hcol :
        Real.sqrt (Real.sqrt (finiteMatrixTraceCLM
          ((star F * F) * (star F * F))).re) = schattenFour F := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        schattenFour_conjTranspose] using
        (finiteMatrixTraceCLM_fourth_root F.conjTranspose)
    rw [hcol] at h
    exact h

theorem schattenFourThird_le_traceFunctional_norm (Y : Matrix A A ℂ) :
    schattenFourThird Y ≤ ‖schattenFourTraceFunctional Y‖ := by
  apply dual_trace_root_le_of_pairing_bound
    (finiteMatrixTraceCLM (σ := A)).toLinearMap finiteMatrixTraceCLM_positive
    Y.conjTranspose ‖schattenFourTraceFunctional Y‖ (norm_nonneg _)
  intro F
  have hrow : Real.sqrt (Real.sqrt (finiteMatrixTraceCLM ((F * star F) ^ 2)).re) =
      schattenFour F := by
    simpa only [pow_two] using finiteMatrixTraceCLM_fourth_root F
  simp only [ContinuousLinearMap.coe_coe]
  rw [hrow]
  exact (schattenFourTraceFunctional Y).le_opNorm
    ((schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm F)

/-- Exact norm equality: no pairing, density, or norm-identification hypothesis remains. -/
theorem schattenFourTraceFunctional_norm (Y : Matrix A A ℂ) :
    ‖schattenFourTraceFunctional Y‖ = schattenFourThird Y :=
  le_antisymm (schattenFourTraceFunctional_norm_le Y)
    (schattenFourThird_le_traceFunctional_norm Y)

theorem schattenFourThirdSpace_norm_formula (X : SchattenFourThirdSpace A) :
    ‖X‖ = schattenFourThird (schattenFourThirdSpaceLinearEquiv X) :=
  schattenFourTraceFunctional_norm _

/-- The scalar function is exactly the two-thirds power on the positive spectrum. -/
theorem schattenFourThirdMoment_eq_cfc (Y : Matrix A A ℂ) :
    schattenFourThirdMoment Y =
      (Matrix.trace (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ))
        (Y * Y.conjTranspose))).re := by
  unfold schattenFourThirdMoment dualTraceMoment
  simp only [add_zero, ContinuousLinearMap.coe_coe, finiteMatrixTraceCLM_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  congr 2
  change cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (Y * Y.conjTranspose) = _
  apply cfc_congr
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (mul_star_self_nonneg Y) hx
  change (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = x ^ (2 / 3 : ℝ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
  norm_num

theorem schattenFourThird_eq_rpow (Y : Matrix A A ℂ) :
    schattenFourThird Y = (schattenFourThirdMoment Y) ^ (3 / 4 : ℝ) := by
  unfold schattenFourThird
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (schattenFourThirdMoment_nonneg Y)]
  rw [← Real.rpow_add_of_nonneg (schattenFourThirdMoment_nonneg Y)
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ))]
  norm_num

/-- The usual finite Schatten 4/3 formula, with the unnormalized matrix trace. -/
theorem schattenFourThirdSpace_norm_cfc (X : SchattenFourThirdSpace A) :
    ‖X‖ = (Matrix.trace (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ))
      (schattenFourThirdSpaceLinearEquiv X *
        (schattenFourThirdSpaceLinearEquiv X).conjTranspose))).re ^ (3 / 4 : ℝ) := by
  rw [schattenFourThirdSpace_norm_formula, schattenFourThird_eq_rpow,
    schattenFourThirdMoment_eq_cfc]

end Parcet.Recovery
