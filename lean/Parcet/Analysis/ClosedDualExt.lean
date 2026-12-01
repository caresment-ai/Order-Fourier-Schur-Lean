import Parcet.Analysis.TraceDensityPullback

/-! # Pointwise extensionality inside an actual dual submodule -/

namespace Parcet.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem closedDual_ext (D : Submodule ℂ (E →L[ℂ] ℂ)) (f g : D)
    (h : ∀ X : E, (f : E →L[ℂ] ℂ) X = (g : E →L[ℂ] ℂ) X) : f = g := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext h

end Parcet.Analysis
