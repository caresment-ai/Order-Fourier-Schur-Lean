import Parcet.GroupTrace.TracialFourThirdsCompletion
import Parcet.Analysis.DualNormingWitness
import Parcet.GroupTrace.ConcreteAbsolutePairing

/-!
# The trace-functional norm is the genuine tracial four-thirds moment

The upper bound is the previously proved noncommutative Holder inequality.
The converse uses actual regularized CFC norming witnesses, including
singular Gram operators. Hence the copied norm is exactly the fractional
trace root, not merely a Banach-dual norm with a suggestive name.
We use the row-Gram convention, with the original unnormalized trace.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

private theorem cfc_cubeRoot_sq_eq_rpow {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (P : A) (hP : 0 ≤ P) :
    cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) P =
      cfc (fun x : ℝ => x ^ (2 / 3 : ℝ)) P := by
  apply cfc_congr
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hP hx
  change (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = x ^ (2 / 3 : ℝ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
  norm_num

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance tracialFourThirdsMomentSpectralOrder : PartialOrder (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrder _
local instance tracialFourThirdsMomentStarOrderedRing : StarOrderedRing (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing _

/-- The exact fractional trace moment before its three-quarter power. -/
def representedTracialFourThirdsMoment
    (Y : matrixActionRange (G := G) (ι := ι)) : ℝ :=
  dualTraceMoment (representedTraceCLM (G := G) (ι := ι)).toLinearMap (star Y) 0

theorem representedTracialFourThirdsMoment_nonneg
    (Y : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ representedTracialFourThirdsMoment Y :=
  dualTraceMoment_nonneg (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι)) (star Y)

/-- The row-Gram tracial four-thirds root, with no normalization of the trace. -/
def representedTracialFourThirdsRoot
    (Y : matrixActionRange (G := G) (ι := ι)) : ℝ :=
  Real.sqrt (representedTracialFourThirdsMoment Y) *
    Real.sqrt (Real.sqrt (representedTracialFourThirdsMoment Y))

theorem representedTracialFourThirdsRoot_nonneg
    (Y : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ representedTracialFourThirdsRoot Y :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The underlying moment is exactly the CFC two-thirds power of the row Gram. -/
theorem representedTracialFourThirdsRoot_row_formula
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsRoot Y =
      Real.sqrt ((representedTraceCLM (G := G) (ι := ι))
        (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (Y * star Y))).re *
      Real.sqrt (Real.sqrt ((representedTraceCLM (G := G) (ι := ι))
        (cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (Y * star Y))).re) := by
  simp only [representedTracialFourThirdsRoot, representedTracialFourThirdsMoment,
    dualTraceMoment, star_star, add_zero,
    ContinuousLinearMap.coe_coe]

private theorem sqrt_mul_fourthRoot_eq_rpow (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt r * Real.sqrt (Real.sqrt r) = r ^ (3 / 4 : ℝ) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hr]
  rw [← Real.rpow_add' hr
    (by norm_num : (1 / (2 : ℝ) + 1 / 2 * (1 / 2)) ≠ 0)]
  norm_num

theorem representedTracialFourThirdsMoment_eq_cfc
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsMoment Y =
      ((representedTraceCLM (G := G) (ι := ι))
        (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ)) (Y * star Y))).re := by
  unfold representedTracialFourThirdsMoment dualTraceMoment
  simp only [star_star, add_zero, ContinuousLinearMap.coe_coe]
  exact congrArg (fun Z : matrixActionRange (G := G) (ι := ι) =>
    ((representedTraceCLM (G := G) (ι := ι)) Z).re)
    (cfc_cubeRoot_sq_eq_rpow (Y * star Y) (mul_star_self_nonneg Y))

theorem representedTracialFourThirdsRoot_rpow_moment
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsRoot Y =
      representedTracialFourThirdsMoment Y ^ (3 / 4 : ℝ) :=
  sqrt_mul_fourthRoot_eq_rpow _ (representedTracialFourThirdsMoment_nonneg Y)

/-- The conventional fractional-power presentation of the same concrete norm. -/
theorem representedTracialFourThirdsRoot_rpow
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsRoot Y =
      ((representedTraceCLM (G := G) (ι := ι))
        (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ)) (Y * star Y))).re ^ (3 / 4 : ℝ) := by
  rw [representedTracialFourThirdsRoot_rpow_moment, representedTracialFourThirdsMoment_eq_cfc]

/-- An exact core characterization of a completed trace functional's norm. -/
theorem representedTracialL4TraceFunctional_norm_le_iff
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    ‖representedTracialL4TraceFunctional Y‖ ≤ K ↔
      ∀ X : matrixActionRange (G := G) (ι := ι),
        ‖representedTrace (star Y * X)‖ ≤ K * representedTracialFourthRoot X := by
  constructor
  · intro h X
    have hb := ((representedTracialL4TraceFunctional Y).le_opNorm
      (representedTracialL4Inclusion X)).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg (representedTracialL4Inclusion X)))
    simpa only [representedTracialL4TraceFunctional_inclusion,
      representedTracialL4Inclusion_norm] using hb
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
      (isClosed_le (representedTracialL4TraceFunctional Y).continuous.norm
        (continuous_const.mul continuous_norm))
    intro Z
    let X := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) Z
    change ‖representedTracialL4TraceFunctional Y (representedTracialL4Inclusion X)‖ ≤
      K * ‖representedTracialL4Inclusion X‖
    rw [representedTracialL4TraceFunctional_inclusion, representedTracialL4Inclusion_norm]
    exact h X

theorem representedTracialL4TraceFunctional_norm_le_root
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL4TraceFunctional Y‖ ≤ representedTracialFourThirdsRoot Y := by
  apply (representedTracialL4TraceFunctional_norm_le_iff Y _
    (representedTracialFourThirdsRoot_nonneg Y)).mpr
  intro X
  by_cases hs : Subsingleton (matrixActionRange (G := G) (ι := ι))
  · letI := hs
    have hX : X = 0 := Subsingleton.elim _ _
    rw [hX, mul_zero, representedTrace_zero, norm_zero]
    exact mul_nonneg (representedTracialFourThirdsRoot_nonneg Y)
      (representedTracialFourthRoot_nonneg
        (0 : matrixActionRange (G := G) (ι := ι)))
  · letI : Nontrivial (matrixActionRange (G := G) (ι := ι)) :=
      not_subsingleton_iff_nontrivial.mp hs
    have h := represented_pairing_unconditional X (star Y)
    rw [representedTraceCLM_column_fourth_moment] at h
    rw [representedTrace_mul (star Y) X]
    exact h

theorem representedTracialFourThirdsRoot_le_traceFunctional_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsRoot Y ≤ ‖representedTracialL4TraceFunctional Y‖ := by
  apply dual_trace_root_le_of_pairing_bound
    (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι)) (star Y)
    ‖representedTracialL4TraceFunctional Y‖ (norm_nonneg _)
  intro F
  have h := (representedTracialL4TraceFunctional Y).le_opNorm
    (representedTracialL4Inclusion F)
  rw [representedTracialL4TraceFunctional_inclusion, representedTracialL4Inclusion_norm] at h
  calc
    _ = ‖representedTrace (star Y * F)‖ :=
      congrArg norm (representedTrace_mul F (star Y))
    _ ≤ ‖representedTracialL4TraceFunctional Y‖ * representedTracialFourthRoot F := h
    _ = _ := by
      simp only [representedTracialFourthRoot, representedTracialFourthPower,
        ContinuousLinearMap.coe_coe, representedTraceCLM_apply, pow_two]

/-- The exact fractional-moment formula is proved in both directions. -/
theorem representedTracialL4TraceFunctional_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL4TraceFunctional Y‖ = representedTracialFourThirdsRoot Y :=
  le_antisymm (representedTracialL4TraceFunctional_norm_le_root Y)
    (representedTracialFourThirdsRoot_le_traceFunctional_norm Y)

/-- The genuine fractional trace norm on the copied bounded core. -/
theorem representedTracialFourThirdsCore_norm_moment
    (X : representedTracialFourThirdsCore G ι) :
    ‖X‖ = representedTracialFourThirdsRoot
      ((WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) X) :=
  representedTracialL4TraceFunctional_norm _

/-- The completed inclusion is isometric for the actual fractional trace root. -/
theorem representedTracialFourThirdsInclusion_norm_moment
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialFourThirdsInclusion Y‖ = representedTracialFourThirdsRoot Y := by
  rw [representedTracialFourThirdsInclusion_norm, representedTracialL4TraceFunctional_norm]

omit [DecidableEq G] in
/-- The faithful represented trace respects adjoints at the scalar norm level. -/
theorem representedTrace_star_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (star Y)‖ = ‖representedTrace Y‖ := by
  rw [representedTrace, representedMatrix_star, matrixTrace_star, Complex.norm_conj]
  rfl

/-- Adjoint preserves the actual tracial fourth-root norm. -/
theorem representedTracialFourthRoot_star
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot (star X) = representedTracialFourthRoot X := by
  change Real.sqrt (Real.sqrt
    (representedTrace ((star X * star (star X)) * (star X * star (star X)))).re) =
    Real.sqrt (Real.sqrt (representedTracialFourthPower X))
  simp only [star_star]
  exact congrArg (fun r : ℝ => Real.sqrt (Real.sqrt r))
    (representedTraceCLM_column_fourth_moment X)

theorem representedTracialL4TraceFunctional_star_norm_le
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL4TraceFunctional (star Y)‖ ≤
      ‖representedTracialL4TraceFunctional Y‖ := by
  apply (representedTracialL4TraceFunctional_norm_le_iff (star Y)
    ‖representedTracialL4TraceFunctional Y‖ (norm_nonneg (representedTracialL4TraceFunctional Y))).mpr
  intro X
  rw [star_star]
  calc
    ‖representedTrace (Y * X)‖ = ‖representedTrace (X * Y)‖ :=
      congrArg norm (representedTrace_mul Y X)
    _ = ‖representedTrace (star (star Y * star X))‖ := by
      simp only [star_mul, star_star]
    _ = ‖representedTrace (star Y * star X)‖ := representedTrace_star_norm _
    _ ≤ ‖representedTracialL4TraceFunctional Y‖ * representedTracialFourthRoot (star X) :=
      (representedTracialL4TraceFunctional_norm_le_iff Y
        ‖representedTracialL4TraceFunctional Y‖
        (norm_nonneg (representedTracialL4TraceFunctional Y))).mp le_rfl (star X)
    _ = _ := by rw [representedTracialFourthRoot_star]

/-- Adjoint preserves the trace-functional norm, proved from trace identities
and actual L4 norming tests, without a fractional-power trace theorem as input. -/
theorem representedTracialL4TraceFunctional_star_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL4TraceFunctional (star Y)‖ =
      ‖representedTracialL4TraceFunctional Y‖ := by
  apply le_antisymm (representedTracialL4TraceFunctional_star_norm_le Y)
  simpa only [star_star] using representedTracialL4TraceFunctional_star_norm_le (star Y)

theorem representedTracialFourThirdsRoot_star
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsRoot (star Y) = representedTracialFourThirdsRoot Y := by
  rw [← representedTracialL4TraceFunctional_norm, ← representedTracialL4TraceFunctional_norm,
    representedTracialL4TraceFunctional_star_norm]

/-- The conventional column-Gram formula agrees with the proved row-Gram norm. -/
theorem representedTracialFourThirdsRoot_column_rpow
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsRoot Y =
      ((representedTraceCLM (G := G) (ι := ι))
        (cfc (fun x : ℝ => x ^ (2 / 3 : ℝ)) (star Y * Y))).re ^ (3 / 4 : ℝ) := by
  calc
    _ = representedTracialFourThirdsRoot (star Y) := (representedTracialFourThirdsRoot_star Y).symm
    _ = _ := by
      rw [representedTracialFourThirdsRoot_rpow, star_star]

end Parcet.GroupTrace
