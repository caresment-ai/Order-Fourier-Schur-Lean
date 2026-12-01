import Parcet.Analysis.AbsolutePairingClosure
import Parcet.Analysis.ActualPairingInterpolation

/-!
# Interpolation of an actual operator between two C* algebras

The source and target algebras and traces are independent. The only operator
estimates assumed are its operator-norm and quadratic-trace endpoints.
The scalar holomorphic pairing, its strip bound, both boundary estimates,
and the removal of regularization are proved for the actual families.
-/

noncomputable section
namespace Parcet.Analysis

open Filter Set
open scoped Topology

section Strip

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- A continuous linear operator preserves the uniform bound needed on the strip. -/
theorem operator_pairing_uniform_bound (T : A →L[ℂ] B) (τ : B →L[ℂ] ℂ)
    (F L : A) (G K : B) (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖τ (T (sourceFamily F L z) * dualTestFamily G K z)‖ ≤ M := by
  obtain ⟨a, ha⟩ := sourceFamily_uniform_bound F L hL
  obtain ⟨b, hb⟩ := dualTestFamily_uniform_bound G K hK
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by simp) (by simp))
  have hT : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖T (sourceFamily F L z)‖ ≤ ‖T‖ * a := by
    intro z hz0 hz1
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (ha z hz0 hz1) (norm_nonneg T))
  exact ⟨‖τ‖ * ((‖T‖ * a) * b),
    product_pairing_strip_bound τ _ _ (‖T‖ * a) b
      (mul_nonneg (norm_nonneg T) ha0) hT hb⟩

/-- Hadamard's theorem for the actual operator pairing between two algebras. -/
theorem operator_pairing_midpoint_bound (T : A →L[ℂ] B) (τ : B →L[ℂ] ℂ)
    (F L : A) (G K : B) (hL : IsSelfAdjoint L) (hK : IsSelfAdjoint K)
    (a b : ℝ)
    (ha : ∀ z : ℂ, z.re = 0 →
      ‖τ (T (sourceFamily F L z) * dualTestFamily G K z)‖ ≤ a)
    (hb : ∀ z : ℂ, z.re = 1 →
      ‖τ (T (sourceFamily F L z) * dualTestFamily G K z)‖ ≤ b) :
    ‖τ (T F * G)‖ ≤ Real.sqrt a * Real.sqrt b := by
  obtain ⟨M, hM⟩ := operator_pairing_uniform_bound T τ F L G K hL hK
  have hd := holomorphic_product_pairing τ _ _
    (sourceFamily_map_differentiable T F L) (dualTestFamily_differentiable G K)
  have h := hadamard_midpoint_sqrt
    (fun z => τ (T (sourceFamily F L z) * dualTestFamily G K z))
    a b M hd.diffContOnCl hM ha hb
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sourceFamily_midpoint, dualTestFamily_midpoint] using h

end Strip

section MomentLimit

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The simultaneous source and dual moment limit admits a fixed coefficient,
including zero. No division by an endpoint constant is used. -/
theorem scaled_source_dual_moment_remove_regularization (τ : B →ₗ[ℂ] ℂ)
    (hpos : ∀ X : B, 0 ≤ (τ (star X * X)).re)
    (G : B) (k m n c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      c ≤ k * Real.sqrt (dualTraceMoment τ G ε) *
        Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) *
        Real.sqrt (Real.sqrt (m + ε * n))) :
    c ≤ k * Real.sqrt (dualTraceMoment τ G 0) *
        Real.sqrt (Real.sqrt (dualTraceMoment τ G 0)) *
        Real.sqrt (Real.sqrt m) := by
  have hm := dual_trace_moment_tendsto τ hpos G
  have hs : Continuous (fun ε : ℝ => Real.sqrt (Real.sqrt (m + ε * n))) := by
    fun_prop
  have ht : Tendsto (fun ε : ℝ => Real.sqrt (Real.sqrt (m + ε * n)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (Real.sqrt (Real.sqrt m))) := by
    simpa only [ContinuousWithinAt, zero_mul, add_zero] using
      (hs.continuousAt.continuousWithinAt :
        ContinuousWithinAt (fun ε : ℝ => Real.sqrt (Real.sqrt (m + ε * n)))
          (Set.Ioi (0 : ℝ)) 0)
  have hroot : Tendsto (fun ε : ℝ => Real.sqrt (dualTraceMoment τ G ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (Real.sqrt (dualTraceMoment τ G 0))) :=
    (Real.continuous_sqrt.continuousAt :
      ContinuousAt Real.sqrt (dualTraceMoment τ G 0)).tendsto.comp hm
  have htotal := (((tendsto_const_nhds (x := k)).mul hroot).mul
      (tendsto_const_nhds (x := Real.sqrt (Real.sqrt (dualTraceMoment τ G 0))))).mul ht
  apply ge_of_tendsto htotal
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

end MomentLimit

section Interpolation

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]
variable [PartialOrder A] [StarOrderedRing A] [IsOrderedAddMonoid A]
variable [PartialOrder B] [StarOrderedRing B]

/-- Operator interpolation against the actual dual test. Both endpoint
constants are allowed to vanish; the two algebras need not coincide. -/
theorem operator_pairing_unregularized
    (T : A →L[ℂ] B) (τA : A →ₗ[ℂ] ℂ) (τB : B →L[ℂ] ℂ)
    (hpos : ∀ X : B, 0 ≤ (τB (star X * X)).re)
    (hcs : ∀ X Y : B, ‖τB (X * Y)‖ ≤
      Real.sqrt (τB (star X * X)).re * Real.sqrt (τB (star Y * Y)).re)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h_op : ∀ X : A, ‖T X‖ ≤ a * ‖X‖)
    (h₂ : ∀ X : A, Real.sqrt (τB (star (T X) * T X)).re ≤
      b * Real.sqrt (τA (star X * X)).re)
    (F : A) (G : B) :
    ‖τB (T F * G)‖ ≤
      Real.sqrt (a * b) * Real.sqrt (dualTraceMoment τB.toLinearMap G 0) *
        Real.sqrt (Real.sqrt (dualTraceMoment τB.toLinearMap G 0)) *
        Real.sqrt (Real.sqrt (τA ((star F * F) * (star F * F))).re) := by
  apply scaled_source_dual_moment_remove_regularization τB.toLinearMap hpos G
    (Real.sqrt (a * b))
    (τA ((star F * F) * (star F * F))).re (τA (star F * F)).re
  intro ε hε
  let L := CFC.log (regularizedGram F ε)
  let K := CFC.log (regularizedGram G ε)
  have hl : ∀ z : ℂ, z.re = 0 →
      ‖τB (T (sourceFamily F L z) * dualTestFamily G K z)‖ ≤
        a * dualTraceMoment τB.toLinearMap G ε := by
    intro z hz
    let X := sourceFamily F L z
    let Y := dualTestFamily G K z
    have hx : ‖T X‖ ≤ a := by
      have hx1 : ‖X‖ ≤ 1 := sourceFamily_left_norm F hε z hz
      exact (h_op X).trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx1 ha)
    have hy : (τB (CFC.sqrt (star Y * Y))).re ≤
        dualTraceMoment τB.toLinearMap G ε :=
      dual_actual_left_absolute_trace_bound τB.toLinearMap hpos G ε hε z hz
    change ‖τB (T X * Y)‖ ≤ _
    calc
      _ ≤ ‖T X‖ * (τB (CFC.sqrt (star Y * Y))).re :=
        absolute_trace_pairing τB.toLinearMap hpos hcs (T X) Y
      _ ≤ a * (τB (CFC.sqrt (star Y * Y))).re :=
        mul_le_mul_of_nonneg_right hx (absolute_trace_nonneg τB.toLinearMap hpos Y)
      _ ≤ _ := mul_le_mul_of_nonneg_left hy ha
  have hr : ∀ z : ℂ, z.re = 1 →
      ‖τB (T (sourceFamily F L z) * dualTestFamily G K z)‖ ≤
        b * Real.sqrt ((τA ((star F * F) * (star F * F))).re +
          ε * (τA (star F * F)).re) *
          Real.sqrt (dualTraceMoment τB.toLinearMap G 0) := by
    intro z hz
    let X := sourceFamily F L z
    let Y := dualTestFamily G K z
    have hx : (τA (star X * X)).re =
        (τA ((star F * F) * (star F * F))).re + ε * (τA (star F * F)).re :=
      sourceFamily_right_trace_moment τA F hε z hz
    have hy : (τB (star Y * Y)).re ≤ dualTraceMoment τB.toLinearMap G 0 := by
      simpa only [Y, K, dualTraceMoment, add_zero] using
        dual_actual_right_trace_bound τB.toLinearMap hpos G ε hε z hz
    change ‖τB (T X * Y)‖ ≤ _
    calc
      _ ≤ Real.sqrt (τB (star (T X) * T X)).re *
          Real.sqrt (τB (star Y * Y)).re := hcs (T X) Y
      _ ≤ (b * Real.sqrt (τA (star X * X)).re) *
          Real.sqrt (dualTraceMoment τB.toLinearMap G 0) :=
        mul_le_mul (h₂ X) (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _)
          (mul_nonneg hb (Real.sqrt_nonneg _))
      _ = _ := by rw [hx]
  have hi := operator_pairing_midpoint_bound T τB F L G K
    (regularizedGram_log_selfAdjoint F ε) (regularizedGram_log_selfAdjoint G ε)
    (a * dualTraceMoment τB.toLinearMap G ε)
    (b * Real.sqrt ((τA ((star F * F) * (star F * F))).re +
      ε * (τA (star F * F)).re) * Real.sqrt (dualTraceMoment τB.toLinearMap G 0))
    hl hr
  calc
    _ ≤ _ := hi
    _ = _ := by
      rw [Real.sqrt_mul ha,
        Real.sqrt_mul (mul_nonneg hb (Real.sqrt_nonneg _)),
        Real.sqrt_mul hb, Real.sqrt_mul ha]
      ring

end Interpolation
end Parcet.Analysis
