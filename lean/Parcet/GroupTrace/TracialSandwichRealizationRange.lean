import Parcet.GroupTrace.TracialSandwichCompletionRealization
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # The isometric realization is precisely the closure of its bounded core -/

noncomputable section
namespace Parcet.GroupTrace

variable {G ι E : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local instance sandwichRangeModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance sandwichRangeCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule

variable (L : matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] E)
variable (hL : ∀ T : matrixActionRange (G := G) (ι := ι),
  ‖L T‖ = representedTracialL4SandwichNorm (G := G) (ι := ι)
    (representedTracialL4Inclusion (G := G) (ι := ι) T))

/-- Every completed image is a limit of actual bounded core images. -/
theorem representedSandwichRealization_mem_closure
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedSandwichRealization L hL x ∈ closure (Set.range L) := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_closure.preimage (representedSandwichRealization L hL).continuous) _ x
  intro X
  rw [representedSandwichRealization_core]
  exact subset_closure ⟨(WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X, rfl⟩

/-- Completeness and exact norm equality identify the image with the core closure. -/
theorem representedSandwichRealizationIsometry_range :
    Set.range (representedSandwichRealizationIsometry L hL) = closure (Set.range L) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact representedSandwichRealization_mem_closure L hL
      (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι) x)
  · apply closure_minimal
    · rintro _ ⟨T, rfl⟩
      exact ⟨(representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).symm
          (representedTracialL4Inclusion (G := G) (ι := ι) T),
        representedSandwichRealizationIsometry_inclusion L hL T⟩
    · exact (representedSandwichRealizationIsometry L hL).isometry.antilipschitz.isClosed_range
        (representedSandwichRealizationIsometry L hL).isometry.uniformContinuous

end Parcet.GroupTrace
