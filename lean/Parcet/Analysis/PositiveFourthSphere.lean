import Parcet.Analysis.PositiveMatrixLogPowers
import Parcet.Recovery.SchattenOperatorComparison
import Parcet.Recovery.SchattenSandwichPositiveTests
import Mathlib.Topology.Order.Compact

/-!
# Compact positive fourth-norm spheres

The scalar weights used in the canonical interpolation optimizer range
over a genuine compact set of positive matrices. This file records its
nonemptiness, exact fourth trace, positive trace, and a uniform trace
bound. It uses the actual finite operator-norm topology throughout.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance positiveFourthSphereOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance positiveFourthSphereStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

theorem positiveMatrix_posSemidef_iff_nonneg (C : Matrix ι ι ℂ) :
    C.PosSemidef ↔ 0 ≤ C := by
  refine ⟨positiveMatrix_nonneg, fun hC => ?_⟩
  have hstar : star (CFC.sqrt C) = CFC.sqrt C :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := C))).star_eq
  have hsq : star (CFC.sqrt C) * CFC.sqrt C = C := by
    rw [hstar, CFC.sqrt_mul_sqrt_self C hC]
  rw [← hsq, Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem positiveMatrix_isClosed :
    IsClosed {C : Matrix ι ι ℂ | C.PosSemidef} := by
  simp_rw [positiveMatrix_posSemidef_iff_nonneg]
  exact isClosed_le continuous_const continuous_id

omit [DecidableEq ι] in
theorem continuous_schattenFour_matrix :
    Continuous (schattenFour : Matrix ι ι ℂ → ℝ) := by
  let e := (schattenFourSpaceLinearEquiv (ι := ι) (κ := ι)).symm.toContinuousLinearEquiv
  exact e.continuous.norm

/-- Positive matrices of exact fourth norm one, in their original coordinates. -/
def positiveFourthSphere (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {C | C.PosSemidef ∧ schattenFour C = 1}

theorem positiveFourthSphere_isClosed : IsClosed (positiveFourthSphere ι) :=
  positiveMatrix_isClosed.inter (isClosed_eq continuous_schattenFour_matrix continuous_const)

theorem positiveFourthSphere_norm_le {C : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) : ‖C‖ ≤ 1 :=
  (matrix_opNorm_le_schattenFour C).trans_eq hC.2

theorem positiveFourthSphere_isCompact : IsCompact (positiveFourthSphere ι) := by
  apply (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset
    positiveFourthSphere_isClosed
  intro C hC
  simpa only [Metric.mem_closedBall, dist_zero_right] using positiveFourthSphere_norm_le hC

theorem positiveFourthSphere_nonempty [Nonempty ι] : (positiveFourthSphere ι).Nonempty := by
  have hnorm : 0 < schattenFour (1 : Matrix ι ι ℂ) :=
    lt_of_le_of_ne (schattenFour_nonneg _) (Ne.symm
      (fun h => one_ne_zero ((schattenFour_eq_zero_iff _).mp h)))
  let r : ℝ := (schattenFour (1 : Matrix ι ι ℂ))⁻¹
  have hr : 0 < r := inv_pos.mpr hnorm
  refine ⟨(r : ℂ) • (1 : Matrix ι ι ℂ), (matrix_posDef_real_smul_one r hr).posSemidef, ?_⟩
  rw [schattenFour_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact inv_mul_cancel₀ (ne_of_gt hnorm)

theorem positiveFourthSphere_trace_pow_four {C : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) : (Matrix.trace (C ^ 4)).re = 1 := by
  have h := schattenFour_pow_four C
  rw [hC.2, one_pow, fourthMoment_eq_trace, rowGram, hC.1.isHermitian.eq] at h
  simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using h.symm

theorem positiveFourthSphere_trace_pos {C : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) : 0 < (Matrix.trace C).re := by
  have hCne : C ≠ 0 := by
    intro hz
    have h := hC.2
    rw [hz, schattenFour_zero] at h
    exact zero_ne_one h
  have hsne : hC.1.sqrt ≠ 0 := by
    intro hs
    apply hCne
    rw [← hC.1.sqrt_mul_self, hs, zero_mul]
  have ht : (Matrix.trace C).re = frobeniusSq hC.1.sqrt := by
    rw [frobeniusSq_eq_trace, hC.1.posSemidef_sqrt.isHermitian.eq, hC.1.sqrt_mul_self]
  rw [ht]
  exact lt_of_le_of_ne (frobeniusSq_nonneg _)
    (Ne.symm (fun h => hsne ((frobeniusSq_eq_zero_iff _).mp h)))

/-- A size-dependent finite constant is enough for removing the scalar
regularization; the exact dimension constant is unnecessary. -/
theorem positiveFourthSphere_trace_le {C : Matrix ι ι ℂ}
    (hC : C ∈ positiveFourthSphere ι) :
    (Matrix.trace C).re ≤ ‖finiteMatrixTraceCLM (σ := ι)‖ := by
  calc
    _ ≤ ‖Matrix.trace C‖ := Complex.re_le_norm _
    _ ≤ ‖finiteMatrixTraceCLM (σ := ι)‖ * ‖C‖ :=
      (finiteMatrixTraceCLM (σ := ι)).le_opNorm C
    _ ≤ ‖finiteMatrixTraceCLM (σ := ι)‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (positiveFourthSphere_norm_le hC) (norm_nonneg (finiteMatrixTraceCLM (σ := ι)))

/-- Every continuous objective has a genuine maximizing pair of positive
fourth-normalized matrices. -/
theorem exists_positiveFourthSphere_max [Nonempty ι]
    (f : Matrix ι ι ℂ × Matrix ι ι ℂ → ℝ) (hf : Continuous f) :
    ∃ C ∈ positiveFourthSphere ι, ∃ D ∈ positiveFourthSphere ι,
      ∀ C' ∈ positiveFourthSphere ι, ∀ D' ∈ positiveFourthSphere ι,
        f (C', D') ≤ f (C, D) := by
  obtain ⟨⟨C, D⟩, hCD, hmax⟩ :=
    (positiveFourthSphere_isCompact (ι := ι)).prod positiveFourthSphere_isCompact
      |>.exists_isMaxOn (positiveFourthSphere_nonempty.prod positiveFourthSphere_nonempty)
        hf.continuousOn
  exact ⟨C, hCD.1, D, hCD.2, fun C' hC' D' hD' => hmax ⟨hC', hD'⟩⟩

end Parcet.Analysis
