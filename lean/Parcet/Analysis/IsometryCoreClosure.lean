import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-! # A precise isometric equivalence onto the closure of a specified core -/

noncomputable section
namespace Parcet.Analysis

variable {A X E : Type*} [AddCommGroup A] [Module ℂ A]
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (L : A →ₗ[ℂ] E) (e : X →ₗᵢ[ℂ] E)
variable (he : Set.range e = closure (Set.range L))

/-- Restriction of an isometry whose image is the closure of the designated core. -/
def isometryToCoreClosure : X →ₗᵢ[ℂ] L.range.topologicalClosure where
  toLinearMap := e.toLinearMap.codRestrict L.range.topologicalClosure (fun x => by
    change e x ∈ closure (Set.range L)
    rw [← he]
    exact ⟨x, rfl⟩)
  norm_map' x := e.norm_map x

@[simp] theorem isometryToCoreClosure_apply (x : X) :
    (isometryToCoreClosure L e he x : E) = e x := rfl

theorem isometryToCoreClosure_surjective :
    Function.Surjective (isometryToCoreClosure L e he) := by
  intro y
  have hy : (y : E) ∈ Set.range e := by
    rw [he]
    exact y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- The resulting equivalence is onto the independently defined core closure. -/
def isometryEquivCoreClosure : X ≃ₗᵢ[ℂ] L.range.topologicalClosure :=
  LinearIsometryEquiv.ofSurjective (isometryToCoreClosure L e he)
    (isometryToCoreClosure_surjective L e he)

@[simp] theorem isometryEquivCoreClosure_apply (x : X) :
    (isometryEquivCoreClosure L e he x : E) = e x := rfl

end Parcet.Analysis
