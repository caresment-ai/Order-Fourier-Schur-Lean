import Parcet.Analysis.CalderonStrip
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# A genuine Calderón family space for an embedded Banach couple

For a continuous linear inclusion `j : E₀ →L[ℂ] E₁`, an admissible family
has an `E₁`-valued bounded holomorphic strip function together with a
bounded continuous `E₀`-valued left boundary. Compatibility is literal
equality after applying `j`. Its norm is the maximum of the two boundary
sup norms. We realize that norm in the product of the boundary spaces,
prove that the image is closed, and recover the entire strip family
continuously. No proposed interpolation norm is used in the construction.
-/

noncomputable section

namespace Parcet.Analysis

open Set
open scoped Topology BoundedContinuousFunction NNReal

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

theorem closed_range_of_linear_lower_bound [CompleteSpace E₀]
    (f : E₀ →L[ℂ] E₁) (K : ℝ≥0) (h : ∀ x, ‖x‖ ≤ K * ‖f x‖) :
    IsClosed (Set.range f) := by
  have ha : AntilipschitzWith K f := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h (x - y)
  exact ha.isClosed_range f.uniformContinuous

def linearEquivInverseOfBound (e : E₀ ≃ₗ[ℂ] E₁) (C : ℝ)
    (h : ∀ y, ‖e.symm y‖ ≤ C * ‖y‖) : E₁ →L[ℂ] E₀ :=
  (show E₁ →ₗ[ℂ] E₀ from e.symm.toLinearMap).mkContinuous C h

/-- Compatible left boundaries and genuine holomorphic strip functions. -/
def calderonRawSubmodule (j : E₀ →L[ℂ] E₁) :
    Submodule ℂ ((ℝ →ᵇ E₀) × BoundedHolomorphicStrip E₁) where
  carrier := {p | ∀ t : ℝ, j (p.1 t) = (p.2 : ℂ →ᵇ E₁) (stripLeftBoundary t)}
  zero_mem' := fun _ => map_zero j
  add_mem' {p q} hp hq := fun t => by
    change j (p.1 t + q.1 t) =
      (p.2 : ℂ →ᵇ E₁) (stripLeftBoundary t) + (q.2 : ℂ →ᵇ E₁) (stripLeftBoundary t)
    rw [map_add, hp t, hq t]
  smul_mem' c p hp := fun t => by
    change j (c • p.1 t) = c • (p.2 : ℂ →ᵇ E₁) (stripLeftBoundary t)
    rw [map_smul, hp t]

abbrev CalderonRawFamily (j : E₀ →L[ℂ] E₁) := calderonRawSubmodule j

local instance calderonRawFamilyGroup (j : E₀ →L[ℂ] E₁) :
    NormedAddCommGroup (CalderonRawFamily j) := Submodule.normedAddCommGroup _
local instance calderonRawFamilySeminormedGroup (j : E₀ →L[ℂ] E₁) :
    SeminormedAddCommGroup (CalderonRawFamily j) :=
  (calderonRawFamilyGroup j).toSeminormedAddCommGroup
local instance calderonRawFamilySpace (j : E₀ →L[ℂ] E₁) :
    NormedSpace ℂ (CalderonRawFamily j) := Submodule.normedSpace _

theorem calderonRawSubmodule_closed (j : E₀ →L[ℂ] E₁) :
    IsClosed (calderonRawSubmodule j : Set ((ℝ →ᵇ E₀) × BoundedHolomorphicStrip E₁)) := by
  change IsClosed {p : (ℝ →ᵇ E₀) × BoundedHolomorphicStrip E₁ |
    ∀ t : ℝ, j (p.1 t) = (p.2 : ℂ →ᵇ E₁) (stripLeftBoundary t)}
  simp only [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_eq
    (j.continuous.comp (BoundedContinuousFunction.continuous_eval_const.comp continuous_fst))
    (BoundedContinuousFunction.continuous_eval_const.comp
      (continuous_subtype_val.comp continuous_snd))

instance calderonRawFamilyComplete (j : E₀ →L[ℂ] E₁)
    [CompleteSpace E₀] [CompleteSpace E₁] : CompleteSpace (CalderonRawFamily j) :=
  (calderonRawSubmodule_closed j).completeSpace_coe

def calderonBoundaryLinear (j : E₀ →L[ℂ] E₁) :
    CalderonRawFamily j →ₗ[ℂ] ((ℝ →ᵇ E₀) × (ℝ →ᵇ E₁)) where
  toFun p := (p.val.1, (p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem calderonBoundaryLinear_norm_le (j : E₀ →L[ℂ] E₁) (p : CalderonRawFamily j) :
    ‖calderonBoundaryLinear j p‖ ≤ ‖p‖ := by
  change max ‖p.val.1‖ ‖(p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary‖ ≤
    max ‖p.val.1‖ ‖(p.val.2 : ℂ →ᵇ E₁)‖
  exact max_le_max le_rfl (BoundedContinuousFunction.norm_compContinuous_le _ _)

def calderonBoundary (j : E₀ →L[ℂ] E₁) :
    CalderonRawFamily j →L[ℂ] ((ℝ →ᵇ E₀) × (ℝ →ᵇ E₁)) :=
  (calderonBoundaryLinear j).mkContinuous 1 (fun p : CalderonRawFamily j => by
    change ‖calderonBoundaryLinear j p‖ ≤ 1 * ‖p‖
    rw [one_mul]
    exact calderonBoundaryLinear_norm_le j p)

@[simp] theorem calderonBoundary_apply (j : E₀ →L[ℂ] E₁) (p : CalderonRawFamily j) :
    calderonBoundary j p =
      (p.val.1, (p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary) := rfl

/-- Three lines controls the ambient strip sup norm by the actual boundary
norm, so no extra interior term enters the eventual Calderón norm. -/
theorem calderonRawFamily_norm_le_boundary (j : E₀ →L[ℂ] E₁)
    (p : CalderonRawFamily j) :
    ‖p‖ ≤ max ‖j‖ 1 * ‖calderonBoundary j p‖ := by
  let C := ‖calderonBoundary j p‖
  have hC : 0 ≤ C := norm_nonneg _
  have hk : 1 ≤ max ‖j‖ 1 := le_max_right _ _
  have hkc : C ≤ max ‖j‖ 1 * C := by nlinarith
  have hg : ‖p.val.1‖ ≤ C := le_max_left _ _
  have hright : ‖(p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary‖ ≤ C :=
    le_max_right _ _
  have hf : ‖p.val.2‖ ≤ max ‖j‖ 1 * C := by
    apply boundedHolomorphicStrip_norm_le p.val.2 (mul_nonneg (by positivity) hC)
    · intro t
      rw [← p.property t]
      exact (j.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left ((p.val.1.norm_coe_le_norm t).trans hg)
          (norm_nonneg j)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC))
    · intro t
      exact (((p.val.2 : ℂ →ᵇ E₁).compContinuous stripRightBoundary).norm_coe_le_norm t).trans
        (hright.trans hkc)
  exact max_le (hg.trans hkc) hf

theorem calderonBoundary_antilipschitz (j : E₀ →L[ℂ] E₁) :
    AntilipschitzWith ⟨max ‖j‖ 1, by positivity⟩ (calderonBoundary j) := by
  apply antilipschitzWith_iff_le_mul_dist.mpr
  intro p q
  rw [dist_eq_norm p q, dist_eq_norm (calderonBoundary j p) (calderonBoundary j q)]
  rw [← map_sub]
  exact calderonRawFamily_norm_le_boundary j (p - q)

theorem calderonBoundary_injective (j : E₀ →L[ℂ] E₁) :
    Function.Injective (calderonBoundary j) := (calderonBoundary_antilipschitz j).injective

/-- This range carries exactly the maximum of the two endpoint sup norms. -/
abbrev CalderonFamily (j : E₀ →L[ℂ] E₁) := LinearMap.range (calderonBoundary j).toLinearMap

local instance calderonFamilyGroup (j : E₀ →L[ℂ] E₁) :
    NormedAddCommGroup (CalderonFamily j) := Submodule.normedAddCommGroup _
local instance calderonFamilySeminormedGroup (j : E₀ →L[ℂ] E₁) :
    SeminormedAddCommGroup (CalderonFamily j) :=
  (calderonFamilyGroup j).toSeminormedAddCommGroup
local instance calderonFamilySpace (j : E₀ →L[ℂ] E₁) :
    NormedSpace ℂ (CalderonFamily j) := Submodule.normedSpace _

theorem calderonFamily_closed (j : E₀ →L[ℂ] E₁) [CompleteSpace E₀] [CompleteSpace E₁] :
    IsClosed (Set.range (fun p : CalderonRawFamily j => calderonBoundary j p)) :=
  closed_range_of_linear_lower_bound (calderonBoundary j) ⟨max ‖j‖ 1, by positivity⟩
    (calderonRawFamily_norm_le_boundary j)

instance calderonFamilyComplete (j : E₀ →L[ℂ] E₁)
    [CompleteSpace E₀] [CompleteSpace E₁] : CompleteSpace (CalderonFamily j) :=
  (calderonFamily_closed j).completeSpace_coe

def calderonBoundaryEquiv (j : E₀ →L[ℂ] E₁) :
    CalderonRawFamily j ≃ₗ[ℂ] CalderonFamily j :=
  LinearEquiv.ofInjective (calderonBoundary j).toLinearMap (calderonBoundary_injective j)

theorem calderonBoundaryEquiv_symm_bound (j : E₀ →L[ℂ] E₁) (f : CalderonFamily j) :
    ‖(calderonBoundaryEquiv j).symm f‖ ≤ max ‖j‖ 1 * ‖f‖ := by
  have h := calderonRawFamily_norm_le_boundary j ((calderonBoundaryEquiv j).symm f)
  have he : calderonBoundary j ((calderonBoundaryEquiv j).symm f) = f.val :=
    LinearEquiv.ofInjective_symm_apply (calderonBoundary j).toLinearMap f
  simpa only [he] using h

/-- Continuous recovery of the full holomorphic family from its boundary
data. Injectivity follows from three lines, not from an assumed norm. -/
def calderonRecover (j : E₀ →L[ℂ] E₁) : CalderonFamily j →L[ℂ] CalderonRawFamily j :=
  linearEquivInverseOfBound (E₀ := CalderonRawFamily j) (E₁ := CalderonFamily j)
    (calderonBoundaryEquiv j) (max ‖j‖ 1)
    (calderonBoundaryEquiv_symm_bound j)

@[simp] theorem calderonRecover_boundary (j : E₀ →L[ℂ] E₁) (f : CalderonFamily j) :
    calderonBoundary j (calderonRecover j f) = f.val :=
  LinearEquiv.ofInjective_symm_apply (calderonBoundary j).toLinearMap f

theorem calderonFamily_norm (j : E₀ →L[ℂ] E₁) (f : CalderonFamily j) :
    ‖f‖ = max ‖f.val.1‖ ‖f.val.2‖ := rfl

end Parcet.Analysis
