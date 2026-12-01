import Parcet.Analysis.TraceMonotonicity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Star order supplies the square witness for a positive difference.
The trace needs positivity on squares only. -/
theorem trace_re_monotone_of_starOrder (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ X : A, 0 ≤ (τ (star X * X)).re) :
    Monotone (fun X : A => (τ X).re) := by
  intro U V hUV
  obtain ⟨W, hmem, heq⟩ := (StarOrderedRing.le_iff U V).mp hUV
  let P : AddSubmonoid A :=
    { carrier := {X | 0 ≤ (τ X).re}
      zero_mem' := by simp
      add_mem' := by
        intro X Y hX hY
        change 0 ≤ (τ X).re at hX
        change 0 ≤ (τ Y).re at hY
        change 0 ≤ (τ (X + Y)).re
        rw [map_add, Complex.add_re]
        exact add_nonneg hX hY }
  have hclosure : AddSubmonoid.closure (Set.range fun s : A => star s * s) ≤ P := by
    apply AddSubmonoid.closure_le.mpr
    rintro X ⟨Y, rfl⟩
    exact hpos Y
  have hnonneg : 0 ≤ (τ W).re := hclosure hmem
  change (τ U).re ≤ (τ V).re
  rw [heq, map_add, Complex.add_re]
  exact le_add_of_nonneg_right hnonneg

end Parcet.Analysis
