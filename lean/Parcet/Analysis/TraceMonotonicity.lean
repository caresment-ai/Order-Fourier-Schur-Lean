import Parcet.Analysis.DualScalarBounds
import Parcet.GroupTrace.TracialL2Core

noncomputable section

namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- Positivity on squares transfers a positive Gram difference to a trace bound. -/
theorem trace_re_le_of_square_difference (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (U V W : A) (h : V = U + star W * W) :
    (τ U).re ≤ (τ V).re := by
  rw [h, map_add, Complex.add_re]
  exact le_add_of_nonneg_right (hpos W)

/-- The Hilbert norm bound follows from the comparison of squared norms. -/
theorem dual_l2_bound_of_trace_comparison (u v : ℝ)
    (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hn
  have hlt : v < u := lt_of_not_ge hn
  have hp : 0 < u - v := sub_pos.mpr hlt
  have hs : 0 < u + v := by linarith
  have hm := mul_pos hp hs
  nlinarith

end Parcet.Analysis

namespace Parcet.GroupTrace

universe uG uι
variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance d025TraceMonotonicityPartialOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance d025TraceMonotonicityStarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

/-- Positivity of the actual represented trace on squares. -/
theorem representedTrace_square_re_nonneg [DecidableEq G]
    (X : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ (representedTrace (star X * X)).re := by
  rw [← representedCoefficientHilbert_norm_sq]
  exact sq_nonneg _

/-- Trace comparison for an explicit square difference in the represented algebra. -/
theorem representedTrace_re_le_of_square_difference [DecidableEq G]
    (U V W : matrixActionRange (G := G) (ι := ι))
    (h : V = U + star W * W) :
    (representedTrace U).re ≤ (representedTrace V).re := by
  rw [h, representedTrace_add, Complex.add_re]
  exact le_add_of_nonneg_right (representedTrace_square_re_nonneg W)

/-- Concrete L2 comparison; the square-difference witness is explicit. -/
theorem representedL2_le_of_gram_square_difference [DecidableEq G]
    (X Y W : matrixActionRange (G := G) (ι := ι))
    (h : star Y * Y = star X * X + star W * W) :
    ‖representedCoefficientHilbert X‖ ≤ ‖representedCoefficientHilbert Y‖ := by
  apply Parcet.Analysis.dual_l2_bound_of_trace_comparison _ _ (norm_nonneg _)
  rw [representedCoefficientHilbert_norm_sq, representedCoefficientHilbert_norm_sq]
  exact representedTrace_re_le_of_square_difference _ _ W h

end Parcet.GroupTrace
