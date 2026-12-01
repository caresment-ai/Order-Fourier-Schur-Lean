import Parcet.Analysis.SourceUnitary
import Parcet.Analysis.HolomorphicPairing
import Parcet.Analysis.HadamardQuarter

/-!
# The actual holomorphic family of relative scalar weights

Four exponentials act around an algebra-valued input. They are entire,
bounded on the closed vertical strip for self-adjoint logarithms, and
unitary on the left boundary. No commutation between distinct weights
is required. The right trace boundary remains a separate concrete task.
-/

noncomputable section
namespace Parcet.Analysis

open Set

variable {A : Type*} [CStarAlgebra A]

def scaledExpFamily (L : A) (c : ℝ) (z : ℂ) : A :=
  NormedSpace.exp ℂ (((c : ℂ) * z) • L)

theorem scaledExpFamily_differentiable (L : A) (c : ℝ) :
    Differentiable ℂ (scaledExpFamily L c) := by
  have he : Differentiable ℂ (NormedSpace.exp ℂ : A → A) :=
    fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  exact he.comp (((differentiable_const (c : ℂ)).mul differentiable_id).smul_const L)

theorem scaledExpFamily_norm_real (L : A) (hL : IsSelfAdjoint L)
    (c : ℝ) (z : ℂ) :
    ‖scaledExpFamily L c z‖ = ‖scaledExpFamily L c (z.re : ℂ)‖ := by
  have h := sourceFamily_norm_real (1 : A) L hL ((c : ℂ) * z + (1 / 2 : ℂ))
  simpa [sourceFamily, scaledExpFamily, Complex.ofReal_add, Complex.ofReal_mul] using h

theorem scaledExpFamily_uniform_bound (L : A) (hL : IsSelfAdjoint L) (c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖scaledExpFamily L c z‖ ≤ M := by
  have hc : Continuous (fun x : ℝ => ‖scaledExpFamily L c (x : ℂ)‖) :=
    ((scaledExpFamily_differentiable L c).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hc).bddAbove
  have hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖scaledExpFamily L c z‖ ≤ M := by
    intro z hz0 hz1
    rw [scaledExpFamily_norm_real L hL]
    exact hM ⟨z.re, ⟨hz0, hz1⟩, rfl⟩
  exact ⟨M, (norm_nonneg _).trans (hb 0 (by simp) (by simp)), hb⟩

theorem scaledExpFamily_left_unitary (L : A) (hL : IsSelfAdjoint L)
    (c : ℝ) (z : ℂ) (hz : z.re = 0) :
    scaledExpFamily L c z ∈ unitary A := by
  have he : (c : ℂ) * z = ((c * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  rw [scaledExpFamily, he]
  exact imaginary_exp_mem_unitary L hL (c * z.im)

theorem scaledExpFamily_add (L : A) (c : ℝ) (z w : ℂ) :
    scaledExpFamily L c (z + w) = scaledExpFamily L c z * scaledExpFamily L c w := by
  unfold scaledExpFamily
  rw [mul_add, add_smul, NormedSpace.exp_add_of_commute (source_smul_commute L _ _)]

def relativeWeightFamily (La LA LB Lb : A) (z : ℂ) (X : A) : A :=
  scaledExpFamily La 4 z * scaledExpFamily LA (-4) z * X *
    scaledExpFamily LB (-4) z * scaledExpFamily Lb 4 z

theorem relativeWeightFamily_differentiable
    (La LA LB Lb : A) (f : ℂ → A) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => relativeWeightFamily La LA LB Lb z (f z)) := by
  exact ((((scaledExpFamily_differentiable La 4).mul
    (scaledExpFamily_differentiable LA (-4))).mul hf).mul
      (scaledExpFamily_differentiable LB (-4))).mul
        (scaledExpFamily_differentiable Lb 4)

theorem relativeWeightFamily_uniform_bound
    (La LA LB Lb : A) (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ X : A,
      ‖relativeWeightFamily La LA LB Lb z X‖ ≤ M * ‖X‖ := by
  obtain ⟨a, ha0, ha'⟩ := scaledExpFamily_uniform_bound La ha 4
  obtain ⟨b, hb0, hb'⟩ := scaledExpFamily_uniform_bound LA hA (-4)
  obtain ⟨c, hc0, hc'⟩ := scaledExpFamily_uniform_bound LB hB (-4)
  obtain ⟨d, hd0, hd'⟩ := scaledExpFamily_uniform_bound Lb hb 4
  refine ⟨a * b * c * d, mul_nonneg (mul_nonneg (mul_nonneg ha0 hb0) hc0) hd0, ?_⟩
  intro z hz0 hz1 X
  have h := norm_mul_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le
      (norm_mul_le_of_le (ha' z hz0 hz1) (hb' z hz0 hz1)) (le_refl ‖X‖))
        (hc' z hz0 hz1)) (hd' z hz0 hz1)
  calc
    ‖relativeWeightFamily La LA LB Lb z X‖ ≤ a * b * ‖X‖ * c * d := h
    _ = (a * b * c * d) * ‖X‖ := by ring

theorem relativeWeightFamily_quarter (La LA LB Lb X : A) :
    relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) X =
      NormedSpace.exp ℂ La * NormedSpace.exp ℂ (-LA) * X *
        NormedSpace.exp ℂ (-LB) * NormedSpace.exp ℂ Lb := by
  norm_num [relativeWeightFamily, scaledExpFamily]

theorem relativeWeightFamily_left_norm
    (La LA LB Lb : A) (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (z : ℂ) (hz : z.re = 0) (X : A) :
    ‖relativeWeightFamily La LA LB Lb z X‖ = ‖X‖ := by
  unfold relativeWeightFamily
  rw [CStarRing.norm_mul_mem_unitary _ (scaledExpFamily_left_unitary Lb hb 4 z hz),
    CStarRing.norm_mul_mem_unitary _ (scaledExpFamily_left_unitary LB hB (-4) z hz),
    mul_assoc,
    CStarRing.norm_mem_unitary_mul _ (scaledExpFamily_left_unitary La ha 4 z hz),
    CStarRing.norm_mem_unitary_mul _ (scaledExpFamily_left_unitary LA hA (-4) z hz)]

/-- The imaginary weight factors move to the outside and the block input.
Only associativity and commutation of powers of the same logarithm are used. -/
theorem relativeWeightFamily_real_imag (La LA LB Lb : A) (z : ℂ) (X : A) :
    relativeWeightFamily La LA LB Lb z X =
      scaledExpFamily La 4 ((z.im : ℂ) * Complex.I) *
        relativeWeightFamily La LA LB Lb (z.re : ℂ)
          (scaledExpFamily LA (-4) ((z.im : ℂ) * Complex.I) * X *
            scaledExpFamily LB (-4) ((z.im : ℂ) * Complex.I)) *
        scaledExpFamily Lb 4 ((z.im : ℂ) * Complex.I) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hz' : z = (z.im : ℂ) * Complex.I + (z.re : ℂ) := by
    rw [add_comm]
    exact hz
  have ha := scaledExpFamily_add La 4 ((z.im : ℂ) * Complex.I) (z.re : ℂ)
  have hA := scaledExpFamily_add LA (-4) (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  have hB := scaledExpFamily_add LB (-4) ((z.im : ℂ) * Complex.I) (z.re : ℂ)
  have hb := scaledExpFamily_add Lb 4 (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  rw [← hz'] at ha hB
  rw [← hz] at hA hb
  unfold relativeWeightFamily
  rw [ha, hA, hB, hb]
  simp only [mul_assoc]

end Parcet.Analysis
