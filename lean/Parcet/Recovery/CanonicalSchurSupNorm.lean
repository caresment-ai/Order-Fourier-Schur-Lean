import Parcet.Analysis.EquivalentFunctionNorm
import Mathlib.Data.Real.Pointwise

/-! # Norm laws for a bounded family of actual linear corners -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis

variable {E J : Type*} {F : J → Type*} [Nonempty J]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℂ (F j)]

def linearCornerSupNorm (p : ∀ j, E →ₗ[ℂ] F j) (x : E) : ℝ :=
  sSup (Set.range (fun j => ‖p j x‖))

omit [Nonempty J] in
theorem linearCornerSupNorm_bddAbove (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖) (x : E) :
    BddAbove (Set.range (fun j => ‖p j x‖)) := by
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hp j x

omit [Nonempty J] in
theorem norm_corner_le_linearCornerSupNorm (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖) (j : J) (x : E) :
    ‖p j x‖ ≤ linearCornerSupNorm p x :=
  le_csSup (linearCornerSupNorm_bddAbove p hp x) (Set.mem_range_self j)

theorem linearCornerSupNorm_nonneg (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖) (x : E) :
    0 ≤ linearCornerSupNorm p x := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (norm_nonneg (p j x)).trans (norm_corner_le_linearCornerSupNorm p hp j x)

theorem linearCornerSupNorm_le (p : ∀ j, E →ₗ[ℂ] F j) (x : E) (C : ℝ)
    (hC : ∀ j, ‖p j x‖ ≤ C) : linearCornerSupNorm p x ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j, rfl⟩
  exact hC j

theorem linearCornerSupNorm_le_norm (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖) (x : E) : linearCornerSupNorm p x ≤ ‖x‖ :=
  linearCornerSupNorm_le p x ‖x‖ (fun j => hp j x)

theorem linearCornerSupNorm_add_le (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖) (x y : E) :
    linearCornerSupNorm p (x + y) ≤ linearCornerSupNorm p x + linearCornerSupNorm p y := by
  apply linearCornerSupNorm_le
  intro j
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_corner_le_linearCornerSupNorm p hp j x)
    (norm_corner_le_linearCornerSupNorm p hp j y))

omit [Nonempty J] in
theorem linearCornerSupNorm_smul (p : ∀ j, E →ₗ[ℂ] F j) (c : ℂ) (x : E) :
    linearCornerSupNorm p (c • x) = ‖c‖ * linearCornerSupNorm p x := by
  simp only [linearCornerSupNorm, map_smul, norm_smul]
  exact (Real.smul_iSup_of_nonneg (norm_nonneg c) (fun j => ‖p j x‖)).symm

theorem linearCornerSupNorm_eq_zero_iff (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖)
    (K : ℝ) (hK : ∀ x, ‖x‖ ≤ K * linearCornerSupNorm p x) (x : E) :
    linearCornerSupNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hx := hK x
    rw [h, mul_zero] at hx
    exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg x))
  · rintro rfl
    exact le_antisymm (by simpa only [norm_zero] using linearCornerSupNorm_le_norm p hp 0)
      (linearCornerSupNorm_nonneg p hp 0)

/-- The data use an independently specified family and proved lower comparison. -/
def linearCornerEquivalentNorm (p : ∀ j, E →ₗ[ℂ] F j)
    (hp : ∀ j x, ‖p j x‖ ≤ ‖x‖)
    (K : ℝ) (hK : ∀ x, ‖x‖ ≤ K * linearCornerSupNorm p x) : EquivalentFunctionNorm E where
  value := linearCornerSupNorm p
  nonneg := linearCornerSupNorm_nonneg p hp
  add_le := linearCornerSupNorm_add_le p hp
  smul_eq := linearCornerSupNorm_smul p
  eq_zero_iff := linearCornerSupNorm_eq_zero_iff p hp K hK
  bound_to := K
  bound_from := 1
  norm_le := hK
  le_norm x := by simpa only [one_mul] using linearCornerSupNorm_le_norm p hp x

end Parcet.Recovery
