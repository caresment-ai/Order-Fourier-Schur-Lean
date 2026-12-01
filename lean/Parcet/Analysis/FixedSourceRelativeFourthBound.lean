import Parcet.Analysis.RelativeQuarterPairing
import Parcet.Analysis.QuarterMomentClosure

/-!
# Relative interpolation with an independently regularized source

A single positive source regularization is kept fixed. The dual
regularization tends to zero independently. A constant absolute-trace
endpoint then gives its exact fourth-root bound at the interpolation
point. This permits regularized scalar marginal weights without ever
taking the inverse of a singular limiting marginal.
-/

noncomputable section

namespace Parcet.Analysis

open Filter Set
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]

/-- The two actual source and dual regularizations may be chosen independently. -/
theorem relativeQuarterPairing_left_bound_independent (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (La LA LB Lb F G : A)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (z : ℂ) (hz : z.re = 0) :
    ‖relativeQuarterPairing τ La LA LB Lb
      F (CFC.log (regularizedGram F δ)) G (CFC.log (regularizedGram G ε)) z‖ ≤
      dualTraceMoment τ.toLinearMap G ε := by
  let X := relativeWeightFamily La LA LB Lb z
    (quarterSourceFamily F (CFC.log (regularizedGram F δ)) z)
  let Y := quarterDualFamily G (CFC.log (regularizedGram G ε)) z
  have hX : ‖X‖ ≤ 1 := by
    dsimp only [X]
    rw [relativeWeightFamily_left_norm La LA LB Lb ha hA hB hb z hz]
    exact quarterSourceFamily_left_norm F hδ z hz
  calc
    ‖relativeQuarterPairing τ La LA LB Lb
        F (CFC.log (regularizedGram F δ)) G (CFC.log (regularizedGram G ε)) z‖ =
        ‖τ (X * Y)‖ := rfl
    _ ≤ ‖X‖ * (τ (CFC.sqrt (star Y * Y))).re :=
      absolute_trace_pairing τ.toLinearMap hpos hcs X Y
    _ ≤ 1 * (τ (CFC.sqrt (star Y * Y))).re :=
      mul_le_mul_of_nonneg_right hX (absolute_trace_nonneg τ.toLinearMap hpos Y)
    _ ≤ dualTraceMoment τ.toLinearMap G ε := by
      rw [one_mul]
      exact quarterDualFamily_left_absolute_trace_bound τ.toLinearMap hpos G hε z hz

/-- A constant right trace endpoint controls the actual output fourth norm.
Only the dual regularization is removed; the source regularization is fixed. -/
theorem fixedSourceRelativeFourthBound (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (La LA LB Lb F : A)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ z : ℂ, z.re = 1 → ∀ Y : A,
      ‖τ (relativeWeightFamily La LA LB Lb z
          (quarterSourceFamily F (CFC.log (regularizedGram F δ)) z) * Y)‖ ≤
        ‖Y‖ * C) :
    Real.sqrt (Real.sqrt (τ
      ((relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F *
        star (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F)) ^ 2)).re) ≤
      C ^ (1 / 4 : ℝ) := by
  have hpair (G : A) (ε : ℝ) (hε : 0 < ε) :
      ‖τ (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F * G)‖ ≤
        (dualTraceMoment τ.toLinearMap G ε) ^ (3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) := by
    apply relativeWeight_pairing_quarter_bound τ La LA LB Lb
      F (CFC.log (regularizedGram F δ)) G (CFC.log (regularizedGram G ε))
      ha hA hB hb (regularizedGram_log_selfAdjoint F δ)
      (regularizedGram_log_selfAdjoint G ε)
    · intro z hz
      exact relativeQuarterPairing_left_bound_independent τ hpos hcs
        La LA LB Lb F G ha hA hB hb hδ hε z hz
    · intro z hz
      exact (htrace z hz _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (quarterDualFamily_right_norm G hε z hz) hC)
  have hbound :
      Real.sqrt (Real.sqrt (τ
        ((relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F *
          star (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F)) *
         (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F *
          star (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F)))).re) ≤
        C ^ (1 / 4 : ℝ) := by
    apply fourth_root_bound_of_dual_pairing τ.toLinearMap hpos _ _ (Real.rpow_nonneg hC _)
    intro G
    have hd : Continuous (fun x : ℝ => x ^ (3 / 4 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have ht := (hd.continuousAt.tendsto.comp
      (dual_trace_moment_tendsto τ.toLinearMap hpos G)).mul_const (C ^ (1 / 4 : ℝ))
    have hlim : ‖τ (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F * G)‖ ≤
        (dualTraceMoment τ.toLinearMap G 0) ^ (3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) := by
      apply ge_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hpair G ε hε
    rw [three_quarter_rpow_eq_dual_root _ (dualTraceMoment_nonneg τ.toLinearMap hpos G)] at hlim
    exact hlim.trans_eq (by ring)
  simpa only [pow_two] using hbound

end Parcet.Analysis
