import Parcet.Analysis.CalderonFourthTraceBound

/-!
# Dual trace tests for arbitrary Calderón values

Every admissible family, without a core-valued assumption at the interior
point, pairs continuously with the actual four-thirds trace norm. The
finite constant here is the operator norm of the endpoint evaluation.
The exact matrix norm will come from the independent core isometry.
-/

noncomputable section
namespace Parcet.Analysis

open Filter Set Complex.HadamardThreeLines
open scoped Topology

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {A E₁ : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- A regularized analytic dual test controls any actual interior value. -/
theorem calderonFamily_dualTraceMoment_regularized_bound
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (j : A →L[ℂ] E₁) (B : E₁ →L[ℂ] A →L[ℂ] ℂ)
    (hcore : ∀ X Y : A, B (j X) Y = τ (X * Y))
    (f : CalderonFamily j) (Z : A) (ε : ℝ) (hε : 0 < ε) :
    ‖B (calderonEvaluation j (1 / 4 : ℂ) f) Z‖ ≤
      (dualTraceMoment τ Z ε) ^ (3 / 4 : ℝ) * ‖B‖ ^ (1 / 4 : ℝ) * ‖f‖ := by
  let K := CFC.log (regularizedGram Z ε)
  obtain ⟨M, hM⟩ := quarterDualFamily_uniform_bound Z K
    (regularizedGram_log_selfAdjoint Z ε)
  have hL : 0 ≤ dualTraceMoment τ Z ε :=
    (dualTraceMoment_nonneg τ hpos Z).trans
      (sub_nonneg.mp (dual_trace_moment_error τ hpos Z ε hε.le).1)
  have hleft : ∀ (t : ℝ) (x : A),
      ‖B (j x) (quarterDualFamily Z K (stripLeftBoundary t))‖ ≤
        dualTraceMoment τ Z ε * ‖x‖ := by
    intro t x
    rw [hcore]
    calc
      _ ≤ ‖x‖ * (τ (CFC.sqrt
          (star (quarterDualFamily Z K (stripLeftBoundary t)) *
            quarterDualFamily Z K (stripLeftBoundary t)))).re :=
        absolute_trace_pairing τ hpos hcs x _
      _ ≤ ‖x‖ * dualTraceMoment τ Z ε :=
        mul_le_mul_of_nonneg_left
          (quarterDualFamily_left_absolute_trace_bound τ hpos Z hε
            (stripLeftBoundary t) (by simp [stripLeftBoundary])) (norm_nonneg x)
      _ = _ := mul_comm _ _
  have hright : ∀ (t : ℝ) (y : E₁),
      ‖B y (quarterDualFamily Z K (stripRightBoundary t))‖ ≤ ‖B‖ * ‖y‖ := by
    intro t y
    calc
      _ ≤ ‖B y‖ * ‖quarterDualFamily Z K (stripRightBoundary t)‖ :=
        (B y).le_opNorm _
      _ ≤ (‖B‖ * ‖y‖) * 1 :=
        mul_le_mul (B.le_opNorm y)
          (quarterDualFamily_right_norm Z hε (stripRightBoundary t)
            (by simp [stripRightBoundary]))
          (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg y))
      _ = _ := mul_one _
  have h := calderonFamily_pairing_threeLines j B f
    (quarterDualFamily Z K) (quarterDualFamily_differentiable Z K) M
    (fun z hz => hM z hz.1 hz.2) hL (norm_nonneg B) hleft hright
    (z := (1 / 4 : ℂ)) (by constructor <;> norm_num)
  simpa only [quarterDualFamily_quarter,
    show (1 / 4 : ℂ).re = (1 / 4 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h

/-- Removing the regularization gives a genuine four-thirds moment bound. -/
theorem calderonFamily_dualTraceMoment_bound
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (j : A →L[ℂ] E₁) (B : E₁ →L[ℂ] A →L[ℂ] ℂ)
    (hcore : ∀ X Y : A, B (j X) Y = τ (X * Y))
    (f : CalderonFamily j) (Z : A) :
    ‖B (calderonEvaluation j (1 / 4 : ℂ) f) Z‖ ≤
      (dualTraceMoment τ Z 0) ^ (3 / 4 : ℝ) * ‖B‖ ^ (1 / 4 : ℝ) * ‖f‖ := by
  have hp : Continuous (fun r : ℝ => r ^ (3 / 4 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have ht := ((hp.continuousAt.tendsto.comp (dual_trace_moment_tendsto τ hpos Z)).mul_const
    (‖B‖ ^ (1 / 4 : ℝ))).mul_const ‖f‖
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact calderonFamily_dualTraceMoment_regularized_bound τ hpos hcs j B hcore f Z ε hε

end Parcet.Analysis
