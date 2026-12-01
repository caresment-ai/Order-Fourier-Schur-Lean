import Parcet.GroupTrace.TracialSandwichRealizationRange
import Parcet.Analysis.IsometryCoreClosure

/-! # Exact equivalence with the independently normed core closure -/

noncomputable section
namespace Parcet.GroupTrace

variable {G ι E : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local instance sandwichEquivRangeModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance sandwichEquivCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule

variable (L : matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] E)
variable (hL : ∀ T : matrixActionRange (G := G) (ι := ι),
  ‖L T‖ = representedTracialL4SandwichNorm (G := G) (ι := ι)
    (representedTracialL4Inclusion (G := G) (ι := ι) T))

/-- The completed sandwich carrier is onto the closure specified by the independent core map. -/
def representedSandwichRealizationEquiv :
    representedTracialL4SandwichSpace G ι ≃ₗᵢ[ℂ] L.range.topologicalClosure :=
  Parcet.Analysis.isometryEquivCoreClosure L (representedSandwichRealizationIsometry L hL)
    (representedSandwichRealizationIsometry_range L hL)

@[simp] theorem representedSandwichRealizationEquiv_coe
    (x : representedTracialL4SandwichSpace G ι) :
    (representedSandwichRealizationEquiv L hL x : E) =
      representedSandwichRealization L hL
        (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι) x) := rfl

/-- The onto equivalence keeps the original bounded operator unchanged in the ambient target. -/
theorem representedSandwichRealizationEquiv_inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    (representedSandwichRealizationEquiv L hL
      ((representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).symm
        (representedTracialL4Inclusion (G := G) (ι := ι) T)) : E) = L T :=
  representedSandwichRealization_inclusion L hL T

end Parcet.GroupTrace
