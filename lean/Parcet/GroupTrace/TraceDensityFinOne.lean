import Parcet.Analysis.TraceDensityIsometry
import Parcet.GroupTrace.RepresentedTraceDensity

/-!
# The represented one-by-one density space is the scalar trace-density space

The equivalence comes from the literal star-algebra equivalence between
one-by-one represented operators and the group von Neumann algebra.
Its pullback acts isometrically on the actual ordinary duals and their
closed trace-density subspaces.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

variable {G : Type*} [Group G]

local instance densityFinOneGroupDecidable : DecidableEq G := Classical.decEq G
local instance densityFinOneCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance densityFinOneCoefficientStarOrder : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

local instance densityFinOneRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityFinOneRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityFinOneRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityFinOneRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityFinOneRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityFinOneClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityFinOneClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityFinOneClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityFinOneClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

private def densityFinOneMatrixStarAlgEquiv :
    Matrix (Fin 1) (Fin 1) (groupVonNeumann G) ≃⋆ₐ[ℂ] groupVonNeumann G where
  toFun X := X 0 0
  invFun X := fun _ _ => X
  left_inv X := by
    apply Matrix.ext
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' X Y := by simp only [Matrix.mul_apply, Fin.sum_univ_one]
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- Literal evaluation at the sole represented matrix entry. -/
def representedFinOneStarAlgEquiv :
    matrixActionRange (G := G) (ι := Fin 1) ≃⋆ₐ[ℂ] groupVonNeumann G :=
  (matrixActionCStarEquiv (G := G) (ι := Fin 1)).symm.trans
    ((CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 1) (A := groupVonNeumann G)).symm.trans
      (densityFinOneMatrixStarAlgEquiv (G := G)))

theorem representedFinOneStarAlgEquiv_apply
    (X : matrixActionRange (G := G) (ι := Fin 1)) :
    representedFinOneStarAlgEquiv (G := G) X = representedMatrix X 0 0 := rfl

theorem representedFinOneStarAlgEquiv_trace
    (X : matrixActionRange (G := G) (ι := Fin 1)) :
    canonicalTraceCLM (G := G) (representedFinOneStarAlgEquiv (G := G) X) =
      representedTraceCLM (G := G) (ι := Fin 1) X := by
  change canonicalTrace (representedMatrix X 0 0) = matrixTrace (representedMatrix X)
  rw [matrixTrace_eq_sum, Fin.sum_univ_one]

/-- Isometric identification of the two independently defined closed dual subspaces. -/
def representedTraceDensityFinOneEquiv :
    representedTraceDensitySpace (G := G) (ι := Fin 1) ≃ₗᵢ[ℂ]
      TraceDensitySpace (canonicalTraceCLM (G := G)) :=
  traceDensityStarEquiv (representedTraceCLM (G := G) (ι := Fin 1))
    (canonicalTraceCLM (G := G)) (representedFinOneStarAlgEquiv (G := G))
    (representedFinOneStarAlgEquiv_trace (G := G))

theorem representedTraceDensityFinOneEquiv_apply
    (f : representedTraceDensitySpace (G := G) (ι := Fin 1)) (X : groupVonNeumann G) :
    (representedTraceDensityFinOneEquiv (G := G) f : groupVonNeumann G →L[ℂ] ℂ) X =
      (f : matrixActionRange (G := G) (ι := Fin 1) →L[ℂ] ℂ)
        ((representedFinOneStarAlgEquiv (G := G)).symm X) :=
  traceDensityStarEquiv_apply _ _ _ _ f X

theorem representedTraceDensityFinOneEquiv_inclusion
    (Y : matrixActionRange (G := G) (ι := Fin 1)) :
    representedTraceDensityFinOneEquiv (G := G)
        (representedTraceDensityInclusion (G := G) (ι := Fin 1) Y) =
      traceDensityToSpace (canonicalTraceCLM (G := G)) (representedMatrix Y 0 0) :=
  traceDensityStarEquiv_inclusion _ _ _ _ Y

end Parcet.GroupTrace
