import Parcet.Analysis.PositiveFourthKernelDirection
import Parcet.Analysis.FourthKernelNormalizer

/-!
# Strictly positive maximizers of a regularized fourth-norm objective

The regularization is the product of the two ordinary scalar traces.
Its linear gain in a kernel direction excludes singular maximizers.
Only actual compactness, an exact rank-one perturbation, positivity,
quadratic homogeneity, and monotonicity are used.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance positiveFourthOptimizerOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance positiveFourthOptimizerStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

theorem positiveFourth_real_smul_posSemidef (r : ℝ) (hr : 0 ≤ r)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) : ((r : ℂ) • C).PosSemidef := by
  apply (positiveMatrix_posSemidef_iff_nonneg _).mpr
  change 0 ≤ r • C
  exact smul_nonneg hr (positiveMatrix_nonneg hC)

def positiveFourthKernelPath (C P : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (fourthKernelNormalizer t : ℂ) • (C + (t : ℂ) • P)

omit [DecidableEq ι] in
theorem positiveFourthKernelPath_trace (C P : Matrix ι ι ℂ)
    (htr : Matrix.trace P = 1) (t : ℝ) :
    (Matrix.trace (positiveFourthKernelPath C P t)).re =
      fourthKernelNormalizer t * ((Matrix.trace C).re + t) := by
  rw [positiveFourthKernelPath, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htr]
  simp only [smul_eq_mul, mul_one, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem positiveFourthKernelPath_mem
    {C P : Matrix ι ι ℂ} (hC : C ∈ positiveFourthSphere ι)
    (hP : P.PosSemidef) (hPP : P * P = P) (htr : Matrix.trace P = 1)
    (hCP : C * P = 0) (hPC : P * C = 0) (t : ℝ) (ht : 0 ≤ t) :
    positiveFourthKernelPath C P t ∈ positiveFourthSphere ι := by
  have hT : (C + (t : ℂ) • P).PosSemidef :=
    hC.1.add (positiveFourth_real_smul_posSemidef t ht hP)
  have hm : fourthMoment (C + (t : ℂ) • P) = 1 + t ^ 4 := by
    calc
      _ = (Matrix.trace ((C + (t : ℂ) • P) ^ 4)).re := by
        rw [fourthMoment_eq_trace, rowGram, hT.isHermitian.eq]
        congr 2
        noncomm_ring
      _ = _ := by
        rw [kernelProjection_trace_fourth C P hCP hPC hPP htr,
          positiveFourthSphere_trace_pow_four hC]
  refine ⟨positiveFourth_real_smul_posSemidef _ (fourthKernelNormalizer_pos t).le hT, ?_⟩
  change schattenFour ((fourthKernelNormalizer t : ℂ) • (C + (t : ℂ) • P)) = 1
  rw [schattenFour_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (fourthKernelNormalizer_pos t), schattenFour, hm]
  exact fourthKernelNormalizer_mul_root t

/-- A positive linear trace penalty forces every maximizer to be invertible. -/
theorem positiveFourthSphere_max_posDef
    (F : Matrix ι ι ℂ → ℝ) (b : ℝ) (hb : 0 < b)
    (hhom : ∀ (r : ℝ), 0 ≤ r → ∀ A : Matrix ι ι ℂ, A.PosSemidef →
      F ((r : ℂ) • A) = r ^ 2 * F A)
    (hmono : ∀ A P : Matrix ι ι ℂ, A.PosSemidef → P.PosSemidef → F A ≤ F (A + P))
    (C : Matrix ι ι ℂ) (hC : C ∈ positiveFourthSphere ι)
    (hmax : ∀ A ∈ positiveFourthSphere ι,
      F A + b * (Matrix.trace A).re ≤ F C + b * (Matrix.trace C).re) : C.PosDef := by
  by_contra hn
  obtain ⟨P, hP, hPP, htr, hCP, hPC⟩ := exists_positive_kernel_projection hC.1 hn
  obtain ⟨t, ht, hgain⟩ := exists_fourthKernelNormalizer_gain (F C) b (Matrix.trace C).re hb
  let A := positiveFourthKernelPath C P t
  have hA : A ∈ positiveFourthSphere ι :=
    positiveFourthKernelPath_mem hC hP hPP htr hCP hPC t ht.le
  have hT : (C + (t : ℂ) • P).PosSemidef :=
    hC.1.add (positiveFourth_real_smul_posSemidef t ht.le hP)
  have hF : fourthKernelNormalizer t ^ 2 * F C ≤ F A := by
    change _ ≤ F ((fourthKernelNormalizer t : ℂ) • (C + (t : ℂ) • P))
    rw [hhom _ (fourthKernelNormalizer_pos t).le _ hT]
    exact mul_le_mul_of_nonneg_left
      (hmono C ((t : ℂ) • P) hC.1 (positiveFourth_real_smul_posSemidef t ht.le hP))
      (sq_nonneg _)
  have hupper := (add_le_add_right hF (b * (Matrix.trace A).re)).trans (hmax A hA)
  have htrace : (Matrix.trace A).re =
      fourthKernelNormalizer t * ((Matrix.trace C).re + t) :=
    positiveFourthKernelPath_trace C P htr t
  rw [htrace] at hupper
  exact (not_le_of_gt hgain) (by simpa only [mul_assoc] using hupper)

/-- A continuous, separately quadratic, positive-order monotone objective
has a positive definite maximizing pair after trace-product regularization. -/
theorem exists_posDef_fourth_regularized_max [Nonempty ι]
    (f : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ)
    (hf : Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => f p.1 p.2))
    (hhomL : ∀ (r : ℝ), 0 ≤ r → ∀ C D : Matrix ι ι ℂ,
      C.PosSemidef → D.PosSemidef → f ((r : ℂ) • C) D = r ^ 2 * f C D)
    (hhomR : ∀ (r : ℝ), 0 ≤ r → ∀ C D : Matrix ι ι ℂ,
      C.PosSemidef → D.PosSemidef → f C ((r : ℂ) • D) = r ^ 2 * f C D)
    (hmonoL : ∀ C D P : Matrix ι ι ℂ,
      C.PosSemidef → D.PosSemidef → P.PosSemidef → f C D ≤ f (C + P) D)
    (hmonoR : ∀ C D P : Matrix ι ι ℂ,
      C.PosSemidef → D.PosSemidef → P.PosSemidef → f C D ≤ f C (D + P))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C ∈ positiveFourthSphere ι, ∃ D ∈ positiveFourthSphere ι,
      C.PosDef ∧ D.PosDef ∧
      ∀ C' ∈ positiveFourthSphere ι, ∀ D' ∈ positiveFourthSphere ι,
        f C' D' + ε * (Matrix.trace C').re * (Matrix.trace D').re ≤
          f C D + ε * (Matrix.trace C).re * (Matrix.trace D).re := by
  have hτ : Continuous (fun C : Matrix ι ι ℂ => (Matrix.trace C).re) :=
    Complex.continuous_re.comp (finiteMatrixTraceCLM (σ := ι)).continuous
  have hobj : Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ =>
      f p.1 p.2 + ε * (Matrix.trace p.1).re * (Matrix.trace p.2).re) :=
    hf.add ((continuous_const.mul (hτ.comp continuous_fst)).mul (hτ.comp continuous_snd))
  obtain ⟨C, hC, D, hD, hmax⟩ := exists_positiveFourthSphere_max _ hobj
  have hCpd : C.PosDef := by
    apply positiveFourthSphere_max_posDef (fun A => f A D) (ε * (Matrix.trace D).re)
      (mul_pos hε (positiveFourthSphere_trace_pos hD))
      (fun r hr A hA => hhomL r hr A D hA hD.1)
      (fun A P hA hP => hmonoL A D P hA hD.1 hP) C hC
    intro A hA
    simpa only [mul_right_comm ε (Matrix.trace D).re] using hmax A hA D hD
  have hDpd : D.PosDef := by
    apply positiveFourthSphere_max_posDef (fun A => f C A) (ε * (Matrix.trace C).re)
      (mul_pos hε (positiveFourthSphere_trace_pos hC))
      (fun r hr A hA => hhomR r hr C A hC.1 hA)
      (fun A P hA hP => hmonoR C A P hC.1 hA hP) D hD
    intro A hA
    exact hmax C hC A hA
  exact ⟨C, hC, D, hD, hCpd, hDpd, hmax⟩

end Parcet.Analysis
