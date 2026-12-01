import Parcet.Analysis.CalderonPairing
import Parcet.Analysis.CalderonQuarterDualTest
import Parcet.Analysis.QuarterMomentClosure

/-!
# Fourth-moment bounds for every admissible endpoint-valued family

An actual continuous bilinear pairing and its right endpoint estimate
control every representative of the independent Calderón quotient.
The source family is arbitrary in the endpoint space. The analytic
dual tests are constructed here, and their regularization is removed
using the concrete cubic fourth-moment norming witness.
-/

noncomputable section
namespace Parcet.Analysis

open Filter Set Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {A E₁ : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

/-- Three lines paired with the actual weighted q-family, for an arbitrary ambient family. -/
theorem calderonFamily_weighted_trace_pairing_bound
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (j : A →L[ℂ] E₁) (B : E₁ →L[ℂ] A →L[ℂ] ℂ)
    (hcore : ∀ X Y : A, B (j X) Y = τ (X * Y))
    (La Lb : A) (ha : IsSelfAdjoint La) (hb : IsSelfAdjoint Lb)
    (C : ℝ) (hC : 0 ≤ C)
    (hright : ∀ z : ℂ, z.re = 1 → ∀ (y : E₁) (Q : A),
      ‖B y (scaledExpFamily Lb 4 z * Q * scaledExpFamily La 4 z)‖ ≤ C * ‖y‖ * ‖Q‖)
    (f : CalderonFamily j) (X : A)
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X)
    (Z : A) (ε : ℝ) (hε : 0 < ε) :
    ‖τ ((NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb) * Z)‖ ≤
      (dualTraceMoment τ Z ε) ^ (3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) * ‖f‖ := by
  let K := CFC.log (regularizedGram Z ε)
  obtain ⟨M, _, hM⟩ := calderonQuarterDualTest_uniform_bound La Lb Z K ha hb
    (regularizedGram_log_selfAdjoint Z ε)
  have hL : 0 ≤ dualTraceMoment τ Z ε :=
    (dualTraceMoment_nonneg τ hpos Z).trans
      (sub_nonneg.mp (dual_trace_moment_error τ hpos Z ε hε.le).1)
  have hleft : ∀ (t : ℝ) (x : A),
      ‖B (j x) (calderonQuarterDualTest La Lb Z K (stripLeftBoundary t))‖ ≤
        dualTraceMoment τ Z ε * ‖x‖ := by
    intro t x
    rw [hcore]
    exact calderonQuarterDualTest_left_pairing_bound τ hpos hcs htr La Lb Z ha hb hε
      (stripLeftBoundary t) (by simp [stripLeftBoundary]) x
  have hright' : ∀ (t : ℝ) (y : E₁),
      ‖B y (calderonQuarterDualTest La Lb Z K (stripRightBoundary t))‖ ≤ C * ‖y‖ := by
    intro t y
    have hz : (stripRightBoundary t).re = 1 := by simp [stripRightBoundary]
    calc
      _ ≤ C * ‖y‖ * ‖quarterDualFamily Z K (stripRightBoundary t)‖ :=
        hright _ hz y _
      _ ≤ C * ‖y‖ * 1 :=
        mul_le_mul_of_nonneg_left (quarterDualFamily_right_norm Z hε _ hz)
          (mul_nonneg hC (norm_nonneg y))
      _ = _ := mul_one _
  have ht := calderonFamily_pairing_threeLines j B f
    (calderonQuarterDualTest La Lb Z K) (calderonQuarterDualTest_differentiable La Lb Z K) M
    (fun z hz => hM z hz.1 hz.2) hL hC hleft hright'
    (z := (1 / 4 : ℂ)) (by constructor <;> norm_num)
  rw [hf, hcore, calderonQuarterDualTest_quarter] at ht
  have hrot : τ (X * (NormedSpace.exp ℂ Lb * Z * NormedSpace.exp ℂ La)) =
      τ ((NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb) * Z) := by
    simpa only [mul_assoc] using htr (X * NormedSpace.exp ℂ Lb * Z) (NormedSpace.exp ℂ La)
  rw [hrot, show (1 / 4 : ℂ).re = (1 / 4 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at ht
  exact ht

/-- Removing only the test regularization yields the actual fourth norm of the weighted value. -/
theorem calderonFamily_weighted_fourth_root_bound
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (j : A →L[ℂ] E₁) (B : E₁ →L[ℂ] A →L[ℂ] ℂ)
    (hcore : ∀ X Y : A, B (j X) Y = τ (X * Y))
    (La Lb : A) (ha : IsSelfAdjoint La) (hb : IsSelfAdjoint Lb)
    (C : ℝ) (hC : 0 ≤ C)
    (hright : ∀ z : ℂ, z.re = 1 → ∀ (y : E₁) (Q : A),
      ‖B y (scaledExpFamily Lb 4 z * Q * scaledExpFamily La 4 z)‖ ≤ C * ‖y‖ * ‖Q‖)
    (f : CalderonFamily j) (X : A)
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X) :
    Real.sqrt (Real.sqrt (τ
      (((NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb) *
        star (NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb)) ^ 2)).re) ≤
      C ^ (1 / 4 : ℝ) * ‖f‖ := by
  let W := NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb
  have hw : Real.sqrt (Real.sqrt (τ ((W * star W) * (W * star W))).re) ≤
      C ^ (1 / 4 : ℝ) * ‖f‖ := by
    apply fourth_root_bound_of_dual_pairing τ hpos W _
      (mul_nonneg (Real.rpow_nonneg hC _) (norm_nonneg f))
    intro Z
    have hd : Continuous (fun x : ℝ => x ^ (3 / 4 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have ht := ((hd.continuousAt.tendsto.comp (dual_trace_moment_tendsto τ hpos Z)).mul_const
      (C ^ (1 / 4 : ℝ))).mul_const ‖f‖
    have hlim : ‖τ (W * Z)‖ ≤
        (dualTraceMoment τ Z 0) ^ (3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) * ‖f‖ := by
      apply ge_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact calderonFamily_weighted_trace_pairing_bound τ hpos hcs htr j B hcore
        La Lb ha hb C hC hright f X hf Z ε hε
    rw [three_quarter_rpow_eq_dual_root _ (dualTraceMoment_nonneg τ hpos Z)] at hlim
    exact hlim.trans_eq (by ring)
  simpa only [pow_two] using hw

end Parcet.Analysis
