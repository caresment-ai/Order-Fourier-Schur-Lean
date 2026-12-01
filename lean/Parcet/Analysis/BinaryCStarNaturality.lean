import Parcet.Analysis.QuarterInterpolationFamilies
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi

/-!
# Functional calculus through a genuine binary C-star homomorphism

These identities concern an actual unital star algebra map from a product.
They are used for the literal represented block diagonal, whose map and
continuity are independently constructed. No norm identity is assumed.
-/

noncomputable section

namespace Parcet.Analysis

variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

theorem binaryCStarMap_cfc (φ : A × B →⋆ₐ[ℂ] C) (hφ : Continuous φ)
    (f : ℝ → ℝ) (X : A) (Y : B) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hf : ContinuousOn f (spectrum ℝ X ∪ spectrum ℝ Y)) :
    cfc f (φ (X, Y)) = φ (cfc f X, cfc f Y) := by
  have hXY : IsSelfAdjoint (X, Y) := by
    change (star X, star Y) = (X, Y)
    rw [hX.star_eq, hY.star_eq]
  have hmap := φ.map_cfc f (X, Y) (by simpa only [Prod.spectrum_eq] using hf)
    hφ hXY (hXY.map φ)
  rw [cfc_map_prod (S := ℂ) f X Y hf hXY hX hY] at hmap
  exact hmap.symm

theorem binaryCStarMap_cfcLog (φ : A × B →⋆ₐ[ℂ] C) (hφ : Continuous φ)
    (X : A) (Y : B) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXs : ∀ x ∈ spectrum ℝ X, 0 < x) (hYs : ∀ y ∈ spectrum ℝ Y, 0 < y) :
    CFC.log (φ (X, Y)) = φ (CFC.log X, CFC.log Y) := by
  apply binaryCStarMap_cfc φ hφ Real.log X Y hX hY
  intro x hx
  apply (Real.continuousAt_log ?_).continuousWithinAt
  rcases hx with hx | hx
  · exact ne_of_gt (hXs x hx)
  · exact ne_of_gt (hYs x hx)

theorem binaryCStarMap_exp (φ : A × B →⋆ₐ[ℂ] C) (hφ : Continuous φ) (X : A) (Y : B) :
    NormedSpace.exp ℂ (φ (X, Y)) = φ (NormedSpace.exp ℂ X, NormedSpace.exp ℂ Y) := by
  have h := (NormedSpace.map_exp ℂ φ hφ (X, Y)).symm
  have hp : NormedSpace.exp ℂ (X, Y) = (NormedSpace.exp ℂ X, NormedSpace.exp ℂ Y) :=
    Prod.ext (by simp only [Prod.fst_exp]) (by simp only [Prod.snd_exp])
  rw [hp] at h
  exact h

theorem binaryCStarMap_sourceFamily (φ : A × B →⋆ₐ[ℂ] C) (hφ : Continuous φ)
    (F₁ L₁ : A) (F₂ L₂ : B) (z : ℂ) :
    sourceFamily (φ (F₁, F₂)) (φ (L₁, L₂)) z =
      φ (sourceFamily F₁ L₁ z, sourceFamily F₂ L₂ z) := by
  unfold sourceFamily
  rw [← map_smul, ← NormedSpace.map_exp ℂ φ hφ, ← map_mul]
  congr 1
  apply Prod.ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_exp, Prod.snd_exp]

theorem binaryCStarMap_real_algebraMap (φ : A × B →⋆ₐ[ℂ] C) (r : ℝ) :
    φ (algebraMap ℝ A r, algebraMap ℝ B r) = algebraMap ℝ C r :=
  (φ.restrictScalars ℝ).commutes r

theorem binaryCStarMap_regularizedGram (φ : A × B →⋆ₐ[ℂ] C)
    (F₁ : A) (F₂ : B) (ε : ℝ) :
    regularizedGram (φ (F₁, F₂)) ε = φ (regularizedGram F₁ ε, regularizedGram F₂ ε) := by
  unfold regularizedGram
  rw [← binaryCStarMap_real_algebraMap φ ε, ← map_star, ← map_mul, ← map_add]
  rfl

end Parcet.Analysis
