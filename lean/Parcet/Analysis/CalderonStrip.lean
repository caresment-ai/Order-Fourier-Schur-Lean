import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Sequences

/-!
# Bounded holomorphic functions on the closed interpolation strip

Functions on the closed strip are represented by bounded continuous
functions on the plane that are constant under the real-coordinate
projection onto the strip. This is just a concrete encoding of the closed
strip, and imposes no constraint on values within it. Holomorphy is required
only on its interior. The resulting space is a closed Banach subspace.
-/

noncomputable section

namespace Parcet.Analysis

open Complex Set Filter
open Complex.HadamardThreeLines
open scoped Topology BoundedContinuousFunction

/-- Retraction of the plane onto the closed unit strip. -/
def closedStripProjection (z : ℂ) : ℂ := ⟨max 0 (min 1 z.re), z.im⟩

theorem closedStripProjection_continuous : Continuous closedStripProjection := by
  unfold closedStripProjection
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem closedStripProjection_mem (z : ℂ) :
    closedStripProjection z ∈ verticalClosedStrip 0 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem closedStripProjection_eq {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    closedStripProjection z = z := by
  apply Complex.ext
  · change max 0 (min 1 z.re) = z.re
    rw [min_eq_right hz.2, max_eq_right hz.1]
  · rfl

def stripLeftBoundary : C(ℝ, ℂ) := ⟨fun t => (t : ℂ) * I, by fun_prop⟩
def stripRightBoundary : C(ℝ, ℂ) := ⟨fun t => 1 + (t : ℂ) * I, by fun_prop⟩

@[simp] theorem stripLeftBoundary_re (t : ℝ) : (stripLeftBoundary t).re = 0 := by
  simp [stripLeftBoundary]

@[simp] theorem stripRightBoundary_re (t : ℝ) : (stripRightBoundary t).re = 1 := by
  simp [stripRightBoundary]

theorem stripLeftBoundary_eq {z : ℂ} (hz : z.re = 0) : stripLeftBoundary z.im = z := by
  apply Complex.ext <;> simp [stripLeftBoundary, hz]

theorem stripRightBoundary_eq {z : ℂ} (hz : z.re = 1) : stripRightBoundary z.im = z := by
  apply Complex.ext <;> simp [stripRightBoundary, hz]

theorem interpolationStrip_isOpen : IsOpen (verticalStrip 0 1) :=
  isOpen_Ioo.preimage Complex.continuous_re

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The genuine bounded holomorphic strip functions, in an ambient space
whose topology is uniform convergence on the closed strip. -/
def boundedHolomorphicStripSubmodule : Submodule ℂ (ℂ →ᵇ E) where
  carrier := {f | DifferentiableOn ℂ f (verticalStrip 0 1) ∧
    ∀ z, f (closedStripProjection z) = f z}
  zero_mem' := ⟨differentiableOn_const _, fun _ => rfl⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun z => by
    change f (closedStripProjection z) + g (closedStripProjection z) = f z + g z
    rw [hf.2 z, hg.2 z]⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun z => by
    rw [BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply, hf.2 z]⟩

abbrev BoundedHolomorphicStrip := boundedHolomorphicStripSubmodule E

theorem boundedHolomorphicStrip_closed [CompleteSpace E] :
    IsClosed (boundedHolomorphicStripSubmodule E : Set (ℂ →ᵇ E)) := by
  have hh : IsClosed {f : ℂ →ᵇ E | DifferentiableOn ℂ f (verticalStrip 0 1)} := by
    apply isSeqClosed_iff_isClosed.mp
    intro f F hF hf
    have hu := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf)
    exact hu.tendstoUniformlyOn.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hF) interpolationStrip_isOpen
  have hc : IsClosed {f : ℂ →ᵇ E | ∀ z, f (closedStripProjection z) = f z} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq
      BoundedContinuousFunction.continuous_eval_const
      BoundedContinuousFunction.continuous_eval_const
  exact hh.inter hc

instance boundedHolomorphicStripComplete [CompleteSpace E] :
    CompleteSpace (BoundedHolomorphicStrip E) :=
  (boundedHolomorphicStrip_closed E).completeSpace_coe

variable {E}

/-- The standard three-lines estimate applied to the genuine bounded strip
functions; both endpoint norms may be different. -/
theorem boundedHolomorphicStrip_threeLines (f : BoundedHolomorphicStrip E)
    {a b : ℝ} (ha : ∀ t : ℝ, ‖(f : ℂ →ᵇ E) (stripLeftBoundary t)‖ ≤ a)
    (hb : ∀ t : ℝ, ‖(f : ℂ →ᵇ E) (stripRightBoundary t)‖ ≤ b)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖(f : ℂ →ᵇ E) z‖ ≤ a ^ (1 - z.re) * b ^ z.re := by
  apply norm_le_interp_of_mem_verticalClosedStrip₀₁' (f : ℂ →ᵇ E) hz
    ⟨f.property.1, (f : ℂ →ᵇ E).continuous.continuousOn⟩
  · exact ⟨‖(f : ℂ →ᵇ E)‖, by
      rintro _ ⟨w, _, rfl⟩
      exact (f : ℂ →ᵇ E).norm_coe_le_norm w⟩
  · intro w hw
    simpa only [stripLeftBoundary_eq hw] using ha w.im
  · intro w hw
    simpa only [stripRightBoundary_eq hw] using hb w.im

/-- The sup norm on the whole closed strip is controlled by the maximum
of its two boundary sup norms. -/
theorem boundedHolomorphicStrip_norm_le (f : BoundedHolomorphicStrip E)
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ t : ℝ, ‖(f : ℂ →ᵇ E) (stripLeftBoundary t)‖ ≤ C)
    (hb : ∀ t : ℝ, ‖(f : ℂ →ᵇ E) (stripRightBoundary t)‖ ≤ C) :
    ‖f‖ ≤ C := by
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro z
  change ‖(f : ℂ →ᵇ E) z‖ ≤ C
  rw [← f.property.2 z]
  have h := boundedHolomorphicStrip_threeLines f ha hb (closedStripProjection_mem z)
  rw [← Real.rpow_add' hC (by ring_nf; norm_num :
    1 - (closedStripProjection z).re + (closedStripProjection z).re ≠ 0),
    sub_add_cancel, Real.rpow_one] at h
  exact h

end Parcet.Analysis
