import Parcet.Analysis.TraceDensitySpace
import Parcet.Analysis.BanachTranspose

/-! # Continuous pullback on closed trace-density subspaces -/

noncomputable section
namespace Parcet.Analysis

variable {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]

/-- Restrict actual Banach-dual pullback to a closed trace-density subspace. -/
def traceDensityPullback (τ : E →L[ℂ] ℂ) (T : F →L[ℂ] E) :
    TraceDensitySpace τ →L[ℂ] (F →L[ℂ] ℂ) :=
  (banachTranspose T).comp (traceDensityClosedSubmodule τ).subtypeL

theorem traceDensityPullback_apply (τ : E →L[ℂ] ℂ) (T : F →L[ℂ] E)
    (f : TraceDensitySpace τ) (X : F) :
    traceDensityPullback τ T f X = (f : E →L[ℂ] ℂ) (T X) := rfl

theorem traceDensityClosedSubmodule_isClosed (τ : E →L[ℂ] ℂ) :
    IsClosed (traceDensityClosedSubmodule τ : Set (E →L[ℂ] ℂ)) :=
  Submodule.isClosed_topologicalClosure _

theorem traceDensityPullback_mem (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ) (T : F →L[ℂ] E)
    (h : ∀ Y : E, traceDensityPullback τ T (traceDensityToSpace τ Y) ∈
      traceDensityClosedSubmodule σ) (f : TraceDensitySpace τ) :
    traceDensityPullback τ T f ∈ traceDensityClosedSubmodule σ := by
  exact isClosed_property (traceDensityToSpace_dense τ)
    ((traceDensityClosedSubmodule_isClosed σ).preimage (traceDensityPullback τ T).continuous)
    h f

/-- Closure preservation follows from preservation of the dense bounded densities. -/
def traceDensityPullbackToSpace (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ) (T : F →L[ℂ] E)
    (h : ∀ Y : E, traceDensityPullback τ T (traceDensityToSpace τ Y) ∈
      traceDensityClosedSubmodule σ) :
    TraceDensitySpace τ →L[ℂ] TraceDensitySpace σ :=
  (traceDensityPullback τ T).codRestrict (traceDensityClosedSubmodule σ)
    (traceDensityPullback_mem τ σ T h)

theorem traceDensityPullbackToSpace_apply
    (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ) (T : F →L[ℂ] E)
    (h : ∀ Y : E, traceDensityPullback τ T (traceDensityToSpace τ Y) ∈
      traceDensityClosedSubmodule σ) (f : TraceDensitySpace τ) (X : F) :
    (traceDensityPullbackToSpace τ σ T h f : F →L[ℂ] ℂ) X =
      (f : E →L[ℂ] ℂ) (T X) := rfl

theorem traceDensityPullbackToSpace_norm_le
    (τ : E →L[ℂ] ℂ) (σ : F →L[ℂ] ℂ) (T : F →L[ℂ] E)
    (h : ∀ Y : E, traceDensityPullback τ T (traceDensityToSpace τ Y) ∈
      traceDensityClosedSubmodule σ) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ X : F, ‖T X‖ ≤ K * ‖X‖) (f : TraceDensitySpace τ) :
    ‖traceDensityPullbackToSpace τ σ T h f‖ ≤ ‖f‖ * K := by
  change ‖traceDensityPullback τ T f‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) hK)
  intro X
  calc
    ‖traceDensityPullback τ T f X‖ ≤ ‖f‖ * ‖T X‖ := (f : E →L[ℂ] ℂ).le_opNorm _
    _ ≤ ‖f‖ * (K * ‖X‖) := mul_le_mul_of_nonneg_left (hT X) (norm_nonneg f)
    _ = _ := by ring

end Parcet.Analysis
