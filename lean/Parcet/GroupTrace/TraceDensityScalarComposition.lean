import Parcet.GroupTrace.TraceDensityScalarHomogeneity
import Parcet.GroupTrace.TracialSandwichMatrixAction
import Parcet.Analysis.ClosedDualExt

/-! # Exact composition and inverse weights on the closed density spaces -/

noncomputable section
namespace Parcet.GroupTrace

variable {G i j k : Type*} [Group G]
variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]

local instance densityCompositionGroupDecidable : DecidableEq G := Classical.decEq G

local instance densityCompositionRangeCStar {idx : Type*} [Fintype idx] [DecidableEq idx] :
    CStarAlgebra (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityCompositionRangeNormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityCompositionRangeSeminormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityCompositionRangeModule {idx : Type*} [Fintype idx] [DecidableEq idx] :
    Module ℂ (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityCompositionRangeNormedSpace {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := idx)) := inferInstance

local instance densityCompositionClosedNormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

local instance densityCompositionClosedSeminormed {idx : Type*} [Fintype idx] [DecidableEq idx] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

local instance densityCompositionClosedModule {idx : Type*} [Fintype idx] [DecidableEq idx] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

local instance densityCompositionClosedNormedSpace {idx : Type*} [Fintype idx] [DecidableEq idx] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := idx)) := inferInstance

theorem representedTraceDensityScalarSandwich_comp
    (P : Matrix k j ℂ) (Q : Matrix j k ℂ)
    (L : Matrix j i ℂ) (R : Matrix i j ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := i)) :
    representedTraceDensityScalarSandwich (G := G) P Q
        (representedTraceDensityScalarSandwich (G := G) L R f) =
      representedTraceDensityScalarSandwich (G := G) (P * L) (R * Q) f := by
  apply Parcet.Analysis.closedDual_ext (E := matrixActionRange (G := G) (ι := k))
    (Parcet.Analysis.traceDensityClosedSubmodule (representedTraceCLM (G := G) (ι := k)))
  intro X
  have h₁ := representedTraceDensityScalarSandwich_apply (G := G) P Q
    (representedTraceDensityScalarSandwich (G := G) L R f) X
  have h₂ := representedTraceDensityScalarSandwich_apply (G := G) L R f
    (representedScalarSandwich (G := G) Q P X)
  have h₃ := congrArg (fun T => (f : matrixActionRange (G := G) (ι := i) →L[ℂ] ℂ) T)
    (representedScalarSandwich_comp (G := G) R L Q P X)
  have h₄ := representedTraceDensityScalarSandwich_apply (G := G) (P * L) (R * Q) f X
  exact ((h₁.trans h₂).trans h₃).trans h₄.symm

omit [Fintype j] [DecidableEq j] [Fintype k] [DecidableEq k] in
theorem representedTraceDensityScalarSandwich_one
    (f : representedTraceDensitySpace (G := G) (ι := i)) :
    representedTraceDensityScalarSandwich (G := G) (1 : Matrix i i ℂ) 1 f = f := by
  apply Parcet.Analysis.closedDual_ext (E := matrixActionRange (G := G) (ι := i))
    (Parcet.Analysis.traceDensityClosedSubmodule (representedTraceCLM (G := G) (ι := i)))
  intro X
  exact (representedTraceDensityScalarSandwich_apply (G := G) (1 : Matrix i i ℂ) 1 f X).trans
    (congrArg (fun T => (f : matrixActionRange (G := G) (ι := i) →L[ℂ] ℂ) T)
      (representedScalarSandwich_one (G := G) (ι := i) X))

omit [Fintype k] [DecidableEq k] in
theorem representedTraceDensityScalarSandwich_left_inverse
    (A : Matrix j i ℂ) (B : Matrix i j ℂ) (hBA : B * A = 1)
    (f : representedTraceDensitySpace (G := G) (ι := i)) :
    representedTraceDensityScalarSandwich (G := G) B A
      (representedTraceDensityScalarSandwich (G := G) A B f) = f := by
  have h := representedTraceDensityScalarSandwich_comp (G := G) B A A B f
  have hM := congrArg (fun M : Matrix i i ℂ =>
    representedTraceDensityScalarSandwich (G := G) (ι := i) (κ := i) M M f) hBA
  exact h.trans (hM.trans (representedTraceDensityScalarSandwich_one (G := G) (i := i) f))

end Parcet.GroupTrace
