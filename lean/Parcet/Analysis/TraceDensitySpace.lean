import Parcet.Analysis.AbsoluteTraceNorming

/-!
# A complete trace-density subspace of the operator dual

This space is constructed as a closed subspace of the existing continuous
dual of a C*-algebra. Its norm and completeness come from that ambient
dual, independently of any trace-norm formula. The preceding norming
theorem identifies the norm of each bounded trace density.

For a general represented algebra this file does not identify the closed
subspace with a von Neumann algebra predual, and does not assign matrix
norms to it.
-/

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- The linear density map into the ordinary operator-norm dual. -/
def traceDensityLinearMap (τ : A →L[ℂ] ℂ) : A →ₗ[ℂ] (A →L[ℂ] ℂ) where
  toFun := traceDensityFunctional τ
  map_add' Y Z := by
    ext X
    simp only [traceDensityFunctional_apply, add_mul, map_add,
      ContinuousLinearMap.add_apply]
  map_smul' c Y := by
    ext X
    simp only [traceDensityFunctional_apply, smul_mul_assoc, map_smul,
      ContinuousLinearMap.smul_apply, RingHom.id_apply]

@[simp] theorem traceDensityLinearMap_apply (τ : A →L[ℂ] ℂ) (Y : A) :
    traceDensityLinearMap τ Y = traceDensityFunctional τ Y := rfl

theorem traceDensityFunctional_norm_le (τ : A →L[ℂ] ℂ) (Y : A) :
    ‖traceDensityFunctional τ Y‖ ≤ ‖τ‖ * ‖Y‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_mul_apply_le ℂ A Y)
      (norm_nonneg τ))

/-- The inclusion from the bounded algebra is continuous in its operator norm. -/
def traceDensityMap (τ : A →L[ℂ] ℂ) : A →L[ℂ] (A →L[ℂ] ℂ) :=
  (traceDensityLinearMap τ).mkContinuous ‖τ‖ (traceDensityFunctional_norm_le τ)

@[simp] theorem traceDensityMap_apply (τ : A →L[ℂ] ℂ) (Y : A) :
    traceDensityMap τ Y = traceDensityFunctional τ Y := rfl

/-- The closure is taken in the actual operator-dual norm. -/
def traceDensityClosedSubmodule (τ : A →L[ℂ] ℂ) : Submodule ℂ (A →L[ℂ] ℂ) :=
  (traceDensityLinearMap τ).range.topologicalClosure

/-- A complete space of trace densities, realized inside the operator dual. -/
abbrev TraceDensitySpace (τ : A →L[ℂ] ℂ) := traceDensityClosedSubmodule τ

instance traceDensitySpaceComplete (τ : A →L[ℂ] ℂ) :
    CompleteSpace (TraceDensitySpace τ) := by
  unfold TraceDensitySpace traceDensityClosedSubmodule
  infer_instance

/-- Bounded densities as actual elements of the closed dual subspace. -/
def traceDensityToSpace (τ : A →L[ℂ] ℂ) : A →L[ℂ] TraceDensitySpace τ :=
  (traceDensityMap τ).codRestrict (traceDensityClosedSubmodule τ)
    (fun Y => Submodule.le_topologicalClosure _ ⟨Y, rfl⟩)

@[simp] theorem traceDensityToSpace_coe (τ : A →L[ℂ] ℂ) (Y : A) :
    (traceDensityToSpace τ Y : A →L[ℂ] ℂ) = traceDensityFunctional τ Y := rfl

theorem traceDensityToSpace_apply (τ : A →L[ℂ] ℂ) (Y X : A) :
    (traceDensityToSpace τ Y : A →L[ℂ] ℂ) X = τ (Y * X) := rfl

theorem traceDensityToSpace_dense (τ : A →L[ℂ] ℂ) :
    DenseRange (traceDensityToSpace τ) := by
  intro φ
  rw [closure_subtype]
  have himage : Subtype.val '' Set.range (traceDensityToSpace τ) =
      Set.range (traceDensityLinearMap τ) := by
    ext f
    constructor
    · rintro ⟨g, ⟨Y, rfl⟩, rfl⟩
      exact ⟨Y, rfl⟩
    · rintro ⟨Y, rfl⟩
      exact ⟨traceDensityToSpace τ Y, ⟨Y, rfl⟩, rfl⟩
  rw [himage]
  exact φ.property

theorem traceDensitySpace_eval_bound (τ : A →L[ℂ] ℂ)
    (φ : TraceDensitySpace τ) (X : A) :
    ‖(φ : A →L[ℂ] ℂ) X‖ ≤ ‖φ‖ * ‖X‖ :=
  (φ : A →L[ℂ] ℂ).le_opNorm X

/-- A faithful trace makes the bounded-density inclusion injective. -/
theorem traceDensityLinearMap_injective (τ : A →L[ℂ] ℂ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hfaithful : ∀ Y : A, τ (star Y * Y) = 0 → Y = 0) :
    Function.Injective (traceDensityLinearMap τ) := by
  intro Y Z h
  have hz : traceDensityLinearMap τ (Y - Z) = 0 := by
    rw [map_sub, h, sub_self]
  have hp := congrArg (fun f : A →L[ℂ] ℂ => f (star (Y - Z))) hz
  change τ ((Y - Z) * star (Y - Z)) = 0 at hp
  rw [htr] at hp
  exact sub_eq_zero.mp (hfaithful (Y - Z) hp)

theorem traceDensityToSpace_injective (τ : A →L[ℂ] ℂ)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hfaithful : ∀ Y : A, τ (star Y * Y) = 0 → Y = 0) :
    Function.Injective (traceDensityToSpace τ) := by
  intro Y Z h
  apply traceDensityLinearMap_injective τ htr hfaithful
  exact congrArg Subtype.val h

section NormIdentification

variable [PartialOrder A] [StarOrderedRing A]

/-- The norm in the independently constructed complete dual subspace has
the exact absolute-trace formula on bounded densities. -/
theorem traceDensityToSpace_norm (τ : A →L[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (htr : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hcs : ∀ X Y : A, ‖τ (X * Y)‖ ≤
      Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re)
    (Y : A) :
    ‖traceDensityToSpace τ Y‖ = (τ (CFC.sqrt (star Y * Y))).re :=
  norm_traceDensityFunctional τ hpos htr hcs Y

end NormIdentification

end Parcet.Analysis
