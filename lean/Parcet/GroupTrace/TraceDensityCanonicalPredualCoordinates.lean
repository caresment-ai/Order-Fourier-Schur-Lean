import Parcet.GroupTrace.TraceDensityMatrixCoordinates
import Parcet.GroupTrace.CanonicalTracePredual

/-!
# Matrix density coordinates in the independently constructed canonical predual

The matrix coordinate equivalence reaches every matrix over the scalar
trace-density space. The proved scalar identification with the complete
vector-functional predual then gives the entire canonical predual matrix
carrier. Neither equivalence uses the cb norm as a definition of its image.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] densityCoordinatesGroupDecidable
attribute [local instance] canonicalTracePredualDensityGroup
  canonicalTracePredualDensitySeminormedGroup canonicalTracePredualDensitySpace

attribute [local instance] vectorFunctionalAlgebraGroup vectorFunctionalAlgebraSpace
  vectorFunctionalDualGroup vectorFunctionalDualSpace vectorFunctionalClosedGroup
  vectorFunctionalClosedSeminormedGroup vectorFunctionalClosedSpace
attribute [local instance] representedL1CbDensityNormedGroup representedL1CbDensitySeminormedGroup
  representedL1CbDensityAddCommGroup representedL1CbDensityAddCommMonoid
  representedL1CbDensityNormedSpace representedL1CbDensityModule
attribute [local instance] densityCoordinatesRangeCStar densityCoordinatesRangeNormed
  densityCoordinatesRangeSeminormed densityCoordinatesRangeAddGroup densityCoordinatesRangeAddMonoid
  densityCoordinatesRangeNormedSpace densityCoordinatesRangeModule

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Every closed matrix density is exactly a matrix of scalar trace densities. -/
noncomputable def representedTraceDensityScalarCoordinatesEquiv :
    representedTraceDensitySpace (G := G) (ι := ι) ≃L[ℂ]
      Matrix ι ι (TraceDensitySpace (canonicalTraceCLM (G := G))) :=
  (representedTraceDensityMatrixCoordinatesEquiv (G := G) (ι := ι)).trans
    (matrixMapContinuousLinearEquiv (ι := ι)
      (representedTraceDensityFinOneEquiv (G := G)).toContinuousLinearEquiv)

@[simp] theorem representedTraceDensityScalarCoordinatesEquiv_entry
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (i j : ι) :
    representedTraceDensityScalarCoordinatesEquiv (G := G) (ι := ι) f i j =
      representedTraceDensityFinOneEquiv (G := G)
        (representedTraceDensityEntry (G := G) i j f) := rfl

/-- No bounded-density or finite-dimensional restriction remains in the target. -/
theorem representedTraceDensityScalarCoordinates_surjective :
    Function.Surjective (representedTraceDensityScalarCoordinatesEquiv (G := G) (ι := ι)) :=
  (representedTraceDensityScalarCoordinatesEquiv (G := G) (ι := ι)).surjective

/-- The full scalar canonical predual in literal matrix coordinates. -/
noncomputable def representedTraceDensityCanonicalPredualCoordinatesEquiv :
    representedTraceDensitySpace (G := G) (ι := ι) ≃L[ℂ]
      Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G)) := by
  let e : TraceDensitySpace (canonicalTraceCLM (G := G)) ≃L[ℂ]
      VectorFunctionalSpace (groupVonNeumann G) :=
    (canonicalTraceDensityVectorEquiv (G := G)).toContinuousLinearEquiv
  exact (representedTraceDensityScalarCoordinatesEquiv (G := G) (ι := ι)).trans
    (matrixMapContinuousLinearEquiv (ι := ι) e)

@[simp] theorem representedTraceDensityCanonicalPredualCoordinatesEquiv_entry
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (i j : ι) :
    representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f i j =
      canonicalTraceDensityVectorEquiv (G := G)
        (representedTraceDensityScalarCoordinatesEquiv (G := G) (ι := ι) f i j) := rfl

theorem representedTraceDensityCanonicalPredualCoordinates_surjective :
    Function.Surjective
      (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι)) :=
  (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι)).surjective

/-- The underlying scalar functional is unchanged by the canonical predual identification. -/
theorem representedTraceDensityCanonicalPredualCoordinates_coe
    (f : representedTraceDensitySpace (G := G) (ι := ι)) (i j : ι) :
    (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f i j :
      groupVonNeumann G →L[ℂ] ℂ) =
    (representedTraceDensityScalarCoordinatesEquiv (G := G) (ι := ι) f i j :
      groupVonNeumann G →L[ℂ] ℂ) := rfl

end Parcet.GroupTrace
