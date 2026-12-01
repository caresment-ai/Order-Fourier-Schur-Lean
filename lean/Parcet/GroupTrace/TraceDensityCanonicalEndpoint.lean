import Parcet.GroupTrace.TraceDensityCanonicalMatrixNorm
import Parcet.GroupTrace.TraceDensityCbSpace

/-!
# The entire canonical opposite-predual endpoint in trace coordinates

The independently cb-normed endpoint has every matrix over the complete
canonical scalar predual as its carrier. Its norm is the literal opposite
predual cb norm, not a norm transported from the interpolation space.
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

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Onto the whole canonical predual matrix carrier, with its ordinary product topology. -/
noncomputable def representedL1CbCanonicalPredualCoordinatesEquiv :
    representedL1CbSpace G ι ≃L[ℂ] Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G)) :=
  (representedL1CbSpaceEquiv (G := G) (ι := ι)).trans
    (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι))

theorem representedL1CbCanonicalPredualCoordinates_surjective :
    Function.Surjective
      (representedL1CbCanonicalPredualCoordinatesEquiv (G := G) (ι := ι)) :=
  (representedL1CbCanonicalPredualCoordinatesEquiv (G := G) (ι := ι)).surjective

/-- The actual endpoint norm is exactly the independently specified canonical opposite norm. -/
theorem representedL1CbSpace_norm_eq_canonicalPredualOpposite (x : representedL1CbSpace G ι) :
    ‖x‖ = canonicalPredualOppositeMatrixNorm (G := G)
      (representedL1CbCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) x) :=
  (representedL1CbSpace_norm (G := G) (ι := ι) x).trans
    (representedL1DensityCbNorm_eq_canonicalPredualOpposite (G := G) (ι := ι)
      (representedL1CbSpaceEquiv (G := G) (ι := ι) x))

/-- The bounded-algebra inclusion becomes the usual scalar trace density in every entry. -/
theorem representedL1CbCanonicalPredualCoordinatesEquiv_inclusion
    (X : matrixActionRange (G := G) (ι := ι)) (i j : ι) :
    representedL1CbCanonicalPredualCoordinatesEquiv (G := G) (ι := ι)
        (representedL1CbInclusion (G := G) (ι := ι) X) i j =
      canonicalTraceDensityVectorEquiv (G := G)
        (traceDensityToSpace (canonicalTraceCLM (G := G)) (representedMatrix X i j)) := by
  have h₀ := congrArg
    (fun f : representedTraceDensitySpace (G := G) (ι := ι) =>
      representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f i j)
    (representedL1CbSpaceEquiv_inclusion (G := G) (ι := ι) X)
  have h₁ := congrArg
    (fun d : representedTraceDensitySpace (G := G) (ι := Fin 1) =>
      canonicalTraceDensityVectorEquiv (G := G) (representedTraceDensityFinOneEquiv (G := G) d))
    (representedTraceDensityScalarSandwich_inclusion (G := G)
      (scalarCoordinateRow i) (scalarCoordinateColumn j) X)
  have h₂ := congrArg (canonicalTraceDensityVectorEquiv (G := G))
    (representedTraceDensityFinOneEquiv_inclusion (G := G)
      (representedScalarEntry (G := G) (ι := ι) i j X))
  have h₃ := congrArg
    (fun Y : groupVonNeumann G => canonicalTraceDensityVectorEquiv (G := G)
      (traceDensityToSpace (canonicalTraceCLM (G := G)) Y))
    (representedScalarEntry_matrix (G := G) (ι := ι) i j X 0 0)
  exact ((h₀.trans h₁).trans h₂).trans h₃

end Parcet.GroupTrace
