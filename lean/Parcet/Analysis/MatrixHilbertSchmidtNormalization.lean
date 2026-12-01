import Parcet.Analysis.MatrixHilbertSchmidtPairing

/-! # Exact normalization of rectangular Hilbert--Schmidt tests -/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

theorem matrixHilbertSchmidt_smul (c : ℂ) (A : Matrix ι κ ℂ) :
    Real.sqrt (frobeniusSq (c • A)) = ‖c‖ * Real.sqrt (frobeniusSq A) := by
  rw [frobeniusSq_smul, ← Complex.sq_norm, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem matrixHilbertSchmidt_eq_zero_iff (A : Matrix ι κ ℂ) :
    Real.sqrt (frobeniusSq A) = 0 ↔ A = 0 := by
  rw [Real.sqrt_eq_zero (frobeniusSq_nonneg A), frobeniusSq_eq_zero_iff]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Homogeneous rectangular tests have the exact unit-ball normalization,
including zero-dimensional levels and zero weights. -/
theorem matrixHilbertSchmidt_tests_iff_normalized
    (F : Matrix κ ι ℂ → Matrix ι κ ℂ → E)
    (hA : ∀ (c : ℂ) A B, F (c • A) B = c • F A B)
    (hB : ∀ (c : ℂ) A B, F A (c • B) = c • F A B)
    (K : ℝ) (hK : 0 ≤ K) :
    (∀ A B, ‖F A B‖ ≤ K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) ↔
    (∀ A B, Real.sqrt (frobeniusSq A) ≤ 1 → Real.sqrt (frobeniusSq B) ≤ 1 →
      ‖F A B‖ ≤ K) := by
  constructor
  · intro h A B ha hb
    apply (h A B).trans
    calc
      _ ≤ (K * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ha hK) hb
        (Real.sqrt_nonneg _) (by simpa using hK)
      _ = K := by ring
  · intro h A B
    by_cases ha0 : Real.sqrt (frobeniusSq A) = 0
    · have hAz : A = 0 := (matrixHilbertSchmidt_eq_zero_iff A).mp ha0
      have hz : F (0 : Matrix κ ι ℂ) B = 0 := by
        simpa only [zero_smul] using hA 0 A B
      have hn : ‖F A B‖ = 0 := by rw [hAz, hz, norm_zero]
      simp only [hn, ha0, mul_zero, zero_mul, le_refl]
    by_cases hb0 : Real.sqrt (frobeniusSq B) = 0
    · have hBz : B = 0 := (matrixHilbertSchmidt_eq_zero_iff B).mp hb0
      have hz : F A (0 : Matrix ι κ ℂ) = 0 := by
        simpa only [zero_smul] using hB 0 A B
      have hn : ‖F A B‖ = 0 := by rw [hBz, hz, norm_zero]
      simp only [hn, hb0, mul_zero, le_refl]
    let a := Real.sqrt (frobeniusSq A)
    let b := Real.sqrt (frobeniusSq B)
    have ha : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
    have hb : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
    have hca : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hcb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    let A' : Matrix κ ι ℂ := (a : ℂ)⁻¹ • A
    let B' : Matrix ι κ ℂ := (b : ℂ)⁻¹ • B
    have hnA : Real.sqrt (frobeniusSq A') = 1 := by
      dsimp only [A']
      rw [matrixHilbertSchmidt_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha]
      exact inv_mul_cancel₀ ha.ne'
    have hnB : Real.sqrt (frobeniusSq B') = 1 := by
      dsimp only [B']
      rw [matrixHilbertSchmidt_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hb]
      exact inv_mul_cancel₀ hb.ne'
    have heq : (a : ℂ) • ((b : ℂ) • F A' B') = F A B := by
      rw [← hB, ← hA]
      simp only [A', B', smul_smul, mul_inv_cancel₀ hca, mul_inv_cancel₀ hcb, one_smul]
    have hn := h A' B' hnA.le hnB.le
    rw [← heq, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
    calc
      a * (b * ‖F A' B'‖) ≤ a * (b * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hb.le) ha.le
      _ = K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by ring

end Parcet.Analysis
