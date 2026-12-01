import Parcet.Analysis.MatrixPairingTranspose

/-!
# A literal supremum over homogeneous scalar weights

Only homogeneity and definiteness of the scalar weights are needed for
normalization of bilinear tests. The norm being tested lives in the
output space. The construction does not assume a triangle inequality
for the weight functions or identify any operator-space structure.
-/

noncomputable section
namespace Parcet.Analysis

variable {E F H : Type*} [AddCommMonoid E] [Module ℂ E]
variable [AddCommMonoid F] [Module ℂ F] [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- The actual set of bilinear output norms with both scalar weights at most one. -/
def weightedBilinearTestValues (v : E → ℝ) (w : F → ℝ) (B : E → F → H) : Set ℝ :=
  {t | ∃ a b, v a ≤ 1 ∧ w b ≤ 1 ∧ t = ‖B a b‖}

/-- The literal supremum of those tests. Boundedness is proved separately. -/
def weightedBilinearTestNorm (v : E → ℝ) (w : F → ℝ) (B : E → F → H) : ℝ :=
  sSup (weightedBilinearTestValues v w B)

omit [Module ℂ E] [Module ℂ F] [NormedSpace ℂ H] in
theorem weightedBilinearTestValues_zero
    (v : E → ℝ) (w : F → ℝ) (B : E → F → H)
    (hv : v 0 = 0) (hw : w 0 = 0) (hB : B 0 0 = 0) : 0 ∈ weightedBilinearTestValues v w B := by
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · rw [hv]; exact zero_le_one
  · rw [hw]; exact zero_le_one
  · simp only [hB, norm_zero]

/-- Homogeneous normalization converts unit tests into a bound for arbitrary weights. -/
theorem weightedBilinear_bound_of_unit_tests
    (v : E → ℝ) (w : F → ℝ) (B : E → F → H)
    (hv0 : ∀ a, 0 ≤ v a) (hw0 : ∀ b, 0 ≤ w b)
    (hvz : ∀ a, v a = 0 ↔ a = 0) (hwz : ∀ b, w b = 0 ↔ b = 0)
    (hvs : ∀ (c : ℂ) (a : E), v (c • a) = ‖c‖ * v a)
    (hws : ∀ (c : ℂ) (b : F), w (c • b) = ‖c‖ * w b)
    (hBz₁ : ∀ b, B 0 b = 0) (hBz₂ : ∀ a, B a 0 = 0)
    (hBs₁ : ∀ (c : ℂ) a b, B (c • a) b = c • B a b)
    (hBs₂ : ∀ (c : ℂ) a b, B a (c • b) = c • B a b)
    (K : ℝ) (hunit : ∀ a b, v a ≤ 1 → w b ≤ 1 → ‖B a b‖ ≤ K)
    (a : E) (b : F) : ‖B a b‖ ≤ K * v a * w b := by
  by_cases hva : v a = 0
  · have ha := (hvz a).mp hva
    rw [ha, (hvz 0).mpr rfl, hBz₁, norm_zero, mul_zero, zero_mul]
  by_cases hwb : w b = 0
  · have hb := (hwz b).mp hwb
    rw [hb, (hwz 0).mpr rfl, hBz₂, norm_zero, mul_zero]
  let a' := ((v a : ℂ)⁻¹) • a
  let b' := ((w b : ℂ)⁻¹) • b
  have hwa : v a' = 1 := by
    rw [hvs, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv0 a),
      inv_mul_cancel₀ hva]
  have hwb' : w b' = 1 := by
    rw [hws, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 b),
      inv_mul_cancel₀ hwb]
  have ha : (v a : ℂ) • a' = a := by
    dsimp only [a']
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hva), one_smul]
  have hb : (w b : ℂ) • b' = b := by
    dsimp only [b']
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hwb), one_smul]
  have he : B a b = ((v a : ℂ) * (w b : ℂ)) • B a' b' := by
    calc
      _ = B ((v a : ℂ) • a') ((w b : ℂ) • b') := by rw [ha, hb]
      _ = _ := by rw [hBs₁, hBs₂, smul_smul]
  rw [he, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hv0 a), abs_of_nonneg (hw0 b)]
  calc
    (v a * w b) * ‖B a' b'‖ ≤ (v a * w b) * K :=
      mul_le_mul_of_nonneg_left (hunit a' b' hwa.le hwb'.le) (mul_nonneg (hv0 a) (hw0 b))
    _ = _ := by ring

omit [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F] [NormedSpace ℂ H] in
theorem weightedBilinearTestValues_bddAbove
    (v : E → ℝ) (w : F → ℝ) (B : E → F → H)
    (hw0 : ∀ b, 0 ≤ w b) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ a b, ‖B a b‖ ≤ C * v a * w b) :
    BddAbove (weightedBilinearTestValues v w B) := by
  refine ⟨C, ?_⟩
  rintro t ⟨a, b, ha, hb, rfl⟩
  calc
    ‖B a b‖ ≤ C * v a * w b := hbound a b
    _ ≤ C * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hb
      (hw0 b) (by simpa only [mul_one] using hC)
    _ = C := by ring

omit [Module ℂ E] [Module ℂ F] [NormedSpace ℂ H] in
theorem weightedBilinearTestNorm_nonneg
    (v : E → ℝ) (w : F → ℝ) (B : E → F → H)
    (hv : v 0 = 0) (hw : w 0 = 0) (hB : B 0 0 = 0)
    (hbd : BddAbove (weightedBilinearTestValues v w B)) :
    0 ≤ weightedBilinearTestNorm v w B :=
  le_csSup hbd (weightedBilinearTestValues_zero v w B hv hw hB)

omit [Module ℂ E] [Module ℂ F] [NormedSpace ℂ H] in
theorem weightedBilinearTestNorm_le
    (v : E → ℝ) (w : F → ℝ) (B : E → F → H)
    (hv : v 0 = 0) (hw : w 0 = 0) (hB : B 0 0 = 0) (K : ℝ)
    (hunit : ∀ a b, v a ≤ 1 → w b ≤ 1 → ‖B a b‖ ≤ K) :
    weightedBilinearTestNorm v w B ≤ K := by
  apply csSup_le ⟨0, weightedBilinearTestValues_zero v w B hv hw hB⟩
  rintro t ⟨a, b, ha, hb, rfl⟩
  exact hunit a b ha hb

/-- The supremum controls all actual bilinear tests with their exact homogeneous cost. -/
theorem weightedBilinearTestNorm_bound
    (v : E → ℝ) (w : F → ℝ) (B : E → F → H)
    (hv0 : ∀ a, 0 ≤ v a) (hw0 : ∀ b, 0 ≤ w b)
    (hvz : ∀ a, v a = 0 ↔ a = 0) (hwz : ∀ b, w b = 0 ↔ b = 0)
    (hvs : ∀ (c : ℂ) (a : E), v (c • a) = ‖c‖ * v a)
    (hws : ∀ (c : ℂ) (b : F), w (c • b) = ‖c‖ * w b)
    (hBz₁ : ∀ b, B 0 b = 0) (hBz₂ : ∀ a, B a 0 = 0)
    (hBs₁ : ∀ (c : ℂ) a b, B (c • a) b = c • B a b)
    (hBs₂ : ∀ (c : ℂ) a b, B a (c • b) = c • B a b)
    (hbd : BddAbove (weightedBilinearTestValues v w B)) (a : E) (b : F) :
    ‖B a b‖ ≤ weightedBilinearTestNorm v w B * v a * w b := by
  apply weightedBilinear_bound_of_unit_tests v w B hv0 hw0 hvz hwz hvs hws hBz₁ hBz₂ hBs₁ hBs₂
  intro a b ha hb
  exact le_csSup hbd ⟨a, b, ha, hb, rfl⟩

end Parcet.Analysis
