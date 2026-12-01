import Parcet.GroupTrace.TracialCalderonFourier
import Parcet.GroupTrace.TracialL4MatrixCoordinates
import Parcet.Analysis.MatrixCoordinateEquiv

/-!
# The whole Calderón matrix spaces over their own scalar level

The topology of the product matrix carrier supplies continuous coordinates,
while the source keeps its independent Calderón norm. Every amplified
Fourier action is literally the entrywise action of the first level.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonDirectRangeCStarAlgebra calderonDirectRangeNormedRing
  calderonDirectRangeNormedGroup calderonDirectRangeSeminormedGroup calderonDirectRangeNorm
  calderonDirectRangeComplexNormedAlgebra calderonDirectRangeComplexModule
  calderonDirectRangeComplexNormedSpace calderonDirectDualNormedGroup
  calderonDirectDualSeminormedGroup calderonDirectDualComplexNormedSpace
  calderonDirectFamilyNormedGroup calderonDirectFamilySeminormedGroup calderonDirectFamilyNorm

attribute [local instance] representedTracialCalderonNormedGroup
  representedTracialCalderonSeminormedGroup representedTracialCalderonAddCommGroup
  representedTracialCalderonAddCommMonoid representedTracialCalderonNorm
  representedTracialCalderonNormedSpace representedTracialCalderonModule
  representedTracialCalderonComplete

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}

/-- Continuous coordinates in the original complete trace space. -/
noncomputable def representedTracialCalderonCompletionEquiv (n : ℕ) :
    representedTracialCalderonSpace G (Fin n) ≃L[ℂ]
      representedTracialL4Completion (G := G) (ι := Fin n) :=
  (representedTracialCalderonEquiv (G := G) (ι := Fin n)).symm.toContinuousLinearEquiv.trans
    (representedTracialL4SandwichSpaceEquiv (G := G) (ι := Fin n))

theorem representedTracialCalderonCompletionEquiv_apply
    (x : representedTracialCalderonSpace G (Fin n)) :
    representedTracialCalderonCompletionEquiv (G := G) n x =
      representedTracialL4SandwichSpaceEquiv (G := G) (ι := Fin n)
        ((representedTracialCalderonEquiv (G := G) (ι := Fin n)).symm x) := rfl

/-- The complete matrix level is all matrices over the same first Calderón level. -/
noncomputable def representedTracialCalderonMatrixCoordinatesEquiv (n : ℕ) :
    representedTracialCalderonSpace G (Fin n) ≃L[ℂ]
      Matrix (Fin n) (Fin n) (representedTracialCalderonSpace G (Fin 1)) :=
  ((representedTracialCalderonCompletionEquiv (G := G) n).trans
    (representedTracialL4MatrixCoordinatesEquiv (G := G) (ι := Fin n))).trans
      (matrixMapContinuousLinearEquiv (ι := Fin n)
        (E := representedTracialL4Completion (G := G) (ι := Fin 1))
        (F := representedTracialCalderonSpace G (Fin 1))
        (representedTracialCalderonCompletionEquiv (G := G) 1).symm)

theorem representedTracialCalderonMatrixCoordinatesEquiv_apply
    (x : representedTracialCalderonSpace G (Fin n)) (i j : Fin n) :
    representedTracialCalderonMatrixCoordinatesEquiv (G := G) n x i j =
      (representedTracialCalderonCompletionEquiv (G := G) 1).symm
        (representedTracialL4MatrixCoordinatesEquiv (G := G) (ι := Fin n)
          (representedTracialCalderonCompletionEquiv (G := G) n x) i j) := rfl

theorem representedTracialCalderonMatrixCoordinatesEquiv_completion
    (x : representedTracialCalderonSpace G (Fin n)) (i j : Fin n) :
    representedTracialCalderonCompletionEquiv (G := G) 1
        (representedTracialCalderonMatrixCoordinatesEquiv (G := G) n x i j) =
      representedTracialL4MatrixCoordinatesEquiv (G := G) (ι := Fin n)
        (representedTracialCalderonCompletionEquiv (G := G) n x) i j :=
  (congrArg (representedTracialCalderonCompletionEquiv (G := G) 1)
    (representedTracialCalderonMatrixCoordinatesEquiv_apply (G := G) (n := n) x i j)).trans
      ((representedTracialCalderonCompletionEquiv (G := G) 1).apply_symm_apply _)

section Fourier
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem representedTracialL4SandwichSpaceEquiv_symbol
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialL4SandwichSpace (FreeGroup α) (Fin n)) :
    representedTracialL4SandwichSpaceEquiv (G := FreeGroup α) (ι := Fin n)
        (representedTracialL4SandwichSymbol N a ha x) =
      representedTracialL4SymbolLocal N a ha
        (representedTracialL4SandwichSpaceEquiv (G := FreeGroup α) (ι := Fin n) x) :=
  (representedTracialL4SandwichSpaceLinearEquiv (G := FreeGroup α) (ι := Fin n)).apply_symm_apply _

theorem representedTracialCalderonCompletionEquiv_fourier
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialCalderonSpace (FreeGroup α) (Fin n)) :
    representedTracialCalderonCompletionEquiv (G := FreeGroup α) n
        (canonicalFourierAmplification N a ha n x) =
      representedTracialL4SymbolLocal N a ha
        (representedTracialCalderonCompletionEquiv (G := FreeGroup α) n x) := by
  let e := representedTracialCalderonEquiv (G := FreeGroup α) (ι := Fin n)
  let L := representedTracialL4SandwichSpaceEquiv (G := FreeGroup α) (ι := Fin n)
  have h := congrArg
    (fun y : representedTracialCalderonSpace (FreeGroup α) (Fin n) => L (e.symm y))
    (canonicalFourierAmplification_apply N a ha n x)
  have hc := congrArg L (e.symm_apply_apply
    (representedTracialL4SandwichSymbol (ι := Fin n) N a ha (e.symm x)))
  exact (representedTracialCalderonCompletionEquiv_apply
    (G := FreeGroup α) (n := n) (canonicalFourierAmplification N a ha n x)).trans
      (h.trans (hc.trans
        (representedTracialL4SandwichSpaceEquiv_symbol (n := n) N a ha (e.symm x))))

/-- Literal entrywise amplification on every element of the entire quotient. -/
theorem representedTracialCalderonMatrixCoordinatesEquiv_fourier_entry
    (N : ℕ) (a : FreeGroup α → ℂ) (ha : ∀ g, N < g.toWord.length → a g = 0)
    (x : representedTracialCalderonSpace (FreeGroup α) (Fin n)) (i j : Fin n) :
    representedTracialCalderonMatrixCoordinatesEquiv (G := FreeGroup α) n
        (canonicalFourierAmplification N a ha n x) i j =
      canonicalFourierAmplification N a ha 1
        (representedTracialCalderonMatrixCoordinatesEquiv (G := FreeGroup α) n x i j) := by
  apply (representedTracialCalderonCompletionEquiv (G := FreeGroup α) 1).injective
  exact (representedTracialCalderonMatrixCoordinatesEquiv_completion
    (G := FreeGroup α) (n := n) (canonicalFourierAmplification N a ha n x) i j).trans
      ((congrArg (fun y : representedTracialL4Completion (G := FreeGroup α) (ι := Fin n) =>
        representedTracialL4MatrixCoordinatesEquiv (G := FreeGroup α) (ι := Fin n) y i j)
          (representedTracialCalderonCompletionEquiv_fourier (n := n) N a ha x)).trans
        ((representedTracialL4MatrixCoordinatesEquiv_symbol_entry N a ha
          (representedTracialCalderonCompletionEquiv (G := FreeGroup α) n x) i j).trans
            ((congrArg (representedTracialL4SymbolLocal (ι := Fin 1) N a ha)
              (representedTracialCalderonMatrixCoordinatesEquiv_completion
                (G := FreeGroup α) (n := n) x i j).symm).trans
                  (representedTracialCalderonCompletionEquiv_fourier (n := 1) N a ha
                    (representedTracialCalderonMatrixCoordinatesEquiv
                      (G := FreeGroup α) n x i j)).symm)))

end Fourier
end Parcet.GroupTrace
