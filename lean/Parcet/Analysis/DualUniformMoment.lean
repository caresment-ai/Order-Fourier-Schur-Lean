import Parcet.Analysis.DualCanonicalAbsolute

noncomputable section
namespace Parcet.Analysis

/-- A uniform error estimate, independent of the spectral coordinate.
The proof uses cube identities rather than differentiability at zero. -/
theorem dual_moment_uniform_error (x ε : ℝ) (hx : 0 ≤ x) (he : 0 ≤ ε) :
    0 ≤ ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) -
      (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) ∧
    ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) -
      (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) ≤
      (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
  let a := x ^ (1 / 3 : ℝ)
  let b := (x + ε) ^ (1 / 3 : ℝ)
  let d := ε ^ (1 / 3 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 ≤ b := Real.rpow_nonneg (add_nonneg hx he) _
  have hd : 0 ≤ d := Real.rpow_nonneg he _
  have hab : a ≤ b := Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have hc : b ^ 3 = a ^ 3 + d ^ 3 := by
    dsimp [a, b, d]
    rw [dual_real_cube_root_cube _ (add_nonneg hx he),
      dual_real_cube_root_cube _ hx, dual_real_cube_root_cube _ he]
  change 0 ≤ b ^ 2 - a ^ 2 ∧ b ^ 2 - a ^ 2 ≤ d ^ 2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha)]
  · by_contra hn
    have hlt : d ^ 2 < b ^ 2 - a ^ 2 := lt_of_not_ge hn
    have hsq : a ^ 2 + d ^ 2 < b ^ 2 := by linarith
    have hmul : (a ^ 2 + d ^ 2) * (a ^ 2 + d ^ 2) * (a ^ 2 + d ^ 2) <
        b ^ 2 * b ^ 2 * b ^ 2 := by
      have h0 : 0 ≤ a ^ 2 + d ^ 2 := by positivity
      have h1 : 0 < b ^ 2 := lt_of_le_of_lt h0 hsq
      have hs2 : (a ^ 2 + d ^ 2) * (a ^ 2 + d ^ 2) < b ^ 2 * b ^ 2 := by
        calc
          _ ≤ b ^ 2 * (a ^ 2 + d ^ 2) := mul_le_mul_of_nonneg_right hsq.le h0
          _ < _ := mul_lt_mul_of_pos_left hsq h1
      calc
        _ ≤ (b ^ 2 * b ^ 2) * (a ^ 2 + d ^ 2) := mul_le_mul_of_nonneg_right hs2.le h0
        _ < _ := mul_lt_mul_of_pos_left hsq (mul_pos h1 h1)
    have hcross : 0 ≤ a ^ 2 * d ^ 2 * (a - d) ^ 2 := by positivity
    have hsquare : b ^ 6 = (a ^ 3 + d ^ 3) ^ 2 := by
      calc
        b ^ 6 = (b ^ 3) ^ 2 := by ring
        _ = _ := by rw [hc]
    nlinarith [hcross, hsquare, show 0 ≤ a ^ 2 * d ^ 2 * (a ^ 2 + d ^ 2) by positivity]

section Operator
variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The regularized moment is squeezed between the original moment and
its translate by a scalar multiple of the identity. -/
theorem dual_moment_operator_squeeze (G : A) (ε : ℝ) (he : 0 ≤ ε) :
    cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) ≤
      cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) ∧
    cfc (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) ≤
      algebraMap ℝ A ((ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) +
        cfc (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) := by
  have hG : 0 ≤ star G * G := star_mul_self_nonneg G
  have hsa : IsSelfAdjoint (star G * G) := IsSelfAdjoint.of_nonneg hG
  have hr : Continuous (fun x : ℝ => x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hf : Continuous (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) := hr.pow 2
  have hg : Continuous (fun x : ℝ => ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) :=
    (hr.comp (continuous_id.add continuous_const)).pow 2
  constructor
  · rw [cfc_le_iff (ha := hsa) (hf := hf.continuousOn) (hg := hg.continuousOn)]
    intro x hx
    exact sub_nonneg.mp (dual_moment_uniform_error x ε
      (spectrum_nonneg_of_nonneg hG hx) he).1
  · rw [← cfc_const_add ((ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ))
      (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)) (star G * G) hf.continuousOn hsa]
    rw [cfc_le_iff (ha := hsa) (hf := hg.continuousOn)
      (hg := (continuous_const.add hf).continuousOn)]
    intro x hx
    have h := (dual_moment_uniform_error x ε (spectrum_nonneg_of_nonneg hG hx) he).2
    change ((x + ε) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) ≤
      (ε ^ (1 / 3 : ℝ)) ^ (2 : ℕ) + (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
    linarith

end Operator

end Parcet.Analysis
