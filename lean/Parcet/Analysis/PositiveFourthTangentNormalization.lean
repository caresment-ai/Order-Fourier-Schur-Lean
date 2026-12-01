import Parcet.Analysis.PositiveFourthTangentRaw

/-!
# Normalized positive paths and their exact tangent

The actual congruence path is divided by its fourth trace root. Near the
origin this stays on the positive fourth sphere and has tangent
H − Re Tr(C³H) C. The proof includes the inverse normalization derivative
and needs no implicit manifold or Lagrange multiplier theorem.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace Filter
open scoped Matrix.L2OpNorm ComplexOrder Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

/-- Actual fourth-root normalization of the positive congruence path. -/
def positiveFourthTangentNormalizer (C H : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (Matrix.trace ((positiveFourthTangentRaw C H t) ^ 4)).re))⁻¹

/-- The actual normalized positive path. -/
def positiveFourthTangent (C H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (positiveFourthTangentNormalizer C H t : ℂ) • positiveFourthTangentRaw C H t

theorem positiveFourthTangentNormalizer_nonneg (C H : Matrix ι ι ℂ) (t : ℝ) :
    0 ≤ positiveFourthTangentNormalizer C H t :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

@[simp] theorem positiveFourthTangentNormalizer_zero
    (C H : Matrix ι ι ℂ) (hC : C ∈ positiveFourthSphere ι) :
    positiveFourthTangentNormalizer C H 0 = 1 := by
  rw [positiveFourthTangentNormalizer, positiveFourthTangentRaw_zero,
    positiveFourthSphere_trace_pow_four hC]
  norm_num

@[simp] theorem positiveFourthTangent_zero
    (C H : Matrix ι ι ℂ) (hC : C ∈ positiveFourthSphere ι) :
    positiveFourthTangent C H 0 = C := by
  simp only [positiveFourthTangent, positiveFourthTangentNormalizer_zero C H hC,
    Complex.ofReal_one, one_smul, positiveFourthTangentRaw_zero]

/-- The normalizer derivative is the negative third-moment directional trace. -/
theorem positiveFourthTangentNormalizer_hasDerivAt
    (C H : Matrix ι ι ℂ) (hC : C ∈ positiveFourthSphere ι)
    (hCpd : C.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (positiveFourthTangentNormalizer C H) (-(Matrix.trace (C ^ 3 * H)).re) 0 := by
  have hp := positiveFourthTangentRaw_trace_hasDerivAt C H hCpd hH
  have hbase : (Matrix.trace ((positiveFourthTangentRaw C H 0) ^ 4)).re = 1 := by
    rw [positiveFourthTangentRaw_zero, positiveFourthSphere_trace_pow_four hC]
  have hs := hp.sqrt (by rw [hbase]; norm_num)
  have hss := hs.sqrt (by rw [hbase]; norm_num)
  have hi := hss.inv (by rw [hbase]; norm_num)
  convert hi using 1
  simp only [hbase, Real.sqrt_one, one_pow]
  ring

/-- Every Hermitian direction is realized after subtracting the exact normalization component. -/
theorem positiveFourthTangent_hasDerivAt
    (C H : Matrix ι ι ℂ) (hC : C ∈ positiveFourthSphere ι)
    (hCpd : C.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (positiveFourthTangent C H)
      (H - (Matrix.trace (C ^ 3 * H)).re • C) 0 := by
  have hn := positiveFourthTangentNormalizer_hasDerivAt C H hC hCpd hH
  have hr := positiveFourthTangentRaw_hasDerivAt C H hCpd hH
  have hp := hn.smul hr
  change HasDerivAt (fun t : ℝ => positiveFourthTangentNormalizer C H t •
    positiveFourthTangentRaw C H t) (H - (Matrix.trace (C ^ 3 * H)).re • C) 0
  convert hp using 1
  simp only [positiveFourthTangentRaw_zero, positiveFourthTangentNormalizer_zero C H hC,
    one_smul, neg_smul, sub_eq_add_neg, add_comm]

theorem positiveFourth_schattenFour_eq_trace_root
    (T : Matrix ι ι ℂ) (hT : T.PosSemidef) :
    schattenFour T = Real.sqrt (Real.sqrt (Matrix.trace (T ^ 4)).re) := by
  have hm : fourthMoment T = (Matrix.trace (T ^ 4)).re := by
    rw [fourthMoment_eq_trace, rowGram, hT.isHermitian.eq]
    congr 2
    noncomm_ring
  change Real.sqrt (Real.sqrt (fourthMoment T)) = _
  rw [hm]

/-- Wherever its fourth trace is positive, the actual path lies on the exact positive sphere. -/
theorem positiveFourthTangent_mem
    (C H : Matrix ι ι ℂ) (hC : C.PosSemidef) (t : ℝ)
    (ht : 0 < (Matrix.trace ((positiveFourthTangentRaw C H t) ^ 4)).re) :
    positiveFourthTangent C H t ∈ positiveFourthSphere ι := by
  have hraw := positiveFourthTangentRaw_posSemidef C H hC t
  have hn := positiveFourthTangentNormalizer_nonneg C H t
  refine ⟨positiveFourth_real_smul_posSemidef _ hn hraw, ?_⟩
  change schattenFour ((positiveFourthTangentNormalizer C H t : ℂ) •
    positiveFourthTangentRaw C H t) = 1
  rw [schattenFour_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
    positiveFourth_schattenFour_eq_trace_root _ hraw]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht)))

/-- The full real neighborhood of zero is admissible for the maximizing problem. -/
theorem positiveFourthTangent_eventually_mem
    (C H : Matrix ι ι ℂ) (hC : C ∈ positiveFourthSphere ι)
    (hCpd : C.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, positiveFourthTangent C H t ∈ positiveFourthSphere ι := by
  have hd := positiveFourthTangentRaw_trace_hasDerivAt C H hCpd hH
  have hzero : 0 < (Matrix.trace ((positiveFourthTangentRaw C H 0) ^ 4)).re := by
    rw [positiveFourthTangentRaw_zero, positiveFourthSphere_trace_pow_four hC]
    exact zero_lt_one
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hzero)] with t ht
  exact positiveFourthTangent_mem C H hC.1 t ht

end Parcet.Analysis
