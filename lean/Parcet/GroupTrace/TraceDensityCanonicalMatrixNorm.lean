import Parcet.GroupTrace.TraceDensityCanonicalPredualCoordinates
import Parcet.GroupTrace.TraceDensityCbNormBasic

/-!
# The independent canonical predual matrix norm, with its opposite convention

The maps below evaluate arbitrary vector-predual functionals entry by
entry on the actual represented matrix algebra. Their cb supremum is
defined before comparison with the density endpoint. The onto coordinate
equivalence proves that the endpoint is the entire opposite predual matrix
space. The transpose is visible and is not asserted to be an isometry.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

attribute [local instance] densityCoordinatesGroupDecidable
attribute [local instance] canonicalTracePredualDensityGroup
  canonicalTracePredualDensitySeminormedGroup canonicalTracePredualDensitySpace
open scoped Matrix.L2OpNorm

attribute [local instance] vectorFunctionalAlgebraGroup vectorFunctionalAlgebraSpace
  vectorFunctionalDualGroup vectorFunctionalDualSpace vectorFunctionalClosedGroup
  vectorFunctionalClosedSeminormedGroup vectorFunctionalClosedSpace
attribute [local instance] representedL1CbDensityNormedGroup representedL1CbDensitySeminormedGroup
  representedL1CbDensityAddCommGroup representedL1CbDensityAddCommMonoid
  representedL1CbDensityNormedSpace representedL1CbDensityModule
attribute [local instance] densityCoordinatesRangeCStar densityCoordinatesRangeNormed
  densityCoordinatesRangeSeminormed densityCoordinatesRangeAddGroup densityCoordinatesRangeAddMonoid
  densityCoordinatesRangeNormedSpace densityCoordinatesRangeModule

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- A scalar entry of the actual represented matrix algebra. -/
noncomputable def canonicalPredualEntryOperator (i j : κ) :
    matrixActionRange (G := G) (ι := κ) →L[ℂ] groupVonNeumann G :=
  ((cstarEquivLinearIsometryEquiv
    (representedFinOneStarAlgEquiv (G := G))).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (representedScalarSandwichOperator (G := G) (scalarCoordinateRow i) (scalarCoordinateColumn j))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem canonicalPredualEntryOperator_apply (i j : κ)
    (X : matrixActionRange (G := G) (ι := κ)) :
    canonicalPredualEntryOperator (G := G) i j X =
      representedFinOneStarAlgEquiv (G := G) (representedScalarEntry (G := G) (ι := κ) i j X) := rfl

/-- The ordinary amplification is literal evaluation at the same two functional indices. -/
noncomputable def canonicalPredualAmplification
    (Y : Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G))) :
    matrixActionRange (G := G) (ι := κ) →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X u v := (Y u.1 v.1 : groupVonNeumann G →L[ℂ] ℂ)
    (canonicalPredualEntryOperator (G := G) u.2 v.2 X)
  map_add' X Z := by
    ext u v
    simp only [map_add, Matrix.add_apply]
  map_smul' c X := by
    ext u v
    simp only [map_smul, Matrix.smul_apply, RingHom.id_apply]
  cont := continuous_matrix (fun u v =>
    (Y u.1 v.1 : groupVonNeumann G →L[ℂ] ℂ).continuous.comp
      (canonicalPredualEntryOperator (G := G) u.2 v.2).continuous)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem canonicalPredualAmplification_entry
    (Y : Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G)))
    (X : matrixActionRange (G := G) (ι := κ)) (u v : ι × κ) :
    canonicalPredualAmplification (G := G) (κ := κ) Y X u v =
      (Y u.1 v.1 : groupVonNeumann G →L[ℂ] ℂ)
        (representedFinOneStarAlgEquiv (G := G) (representedScalarEntry (G := G) (ι := κ) u.2 v.2 X)) := rfl

/-- The density amplification uses the opposite predual coordinates exactly. -/
theorem canonicalPredualAmplification_transposed_coordinates
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    canonicalPredualAmplification (G := G) (κ := κ)
        (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f).transpose =
      representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f := by
  apply ContinuousLinearMap.ext
  intro X
  apply Matrix.ext
  intro u v
  let Z : matrixActionRange (G := G) (ι := Fin 1) :=
    representedScalarEntry (G := G) (ι := κ) u.2 v.2 X
  let d : representedTraceDensitySpace (G := G) (ι := Fin 1) :=
    representedTraceDensityEntry (G := G) (ι := ι) v.1 u.1 f
  have h₀ := canonicalPredualAmplification_entry (G := G) (ι := ι) (κ := κ)
    (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f).transpose X u v
  have hc := congrArg
    (fun L : groupVonNeumann G →L[ℂ] ℂ => L (representedFinOneStarAlgEquiv (G := G) Z))
    (representedTraceDensityCanonicalPredualCoordinates_coe (G := G) (ι := ι) f v.1 u.1)
  have hs := congrArg
    (fun d₀ : TraceDensitySpace (canonicalTraceCLM (G := G)) =>
      (d₀ : groupVonNeumann G →L[ℂ] ℂ) (representedFinOneStarAlgEquiv (G := G) Z))
    (representedTraceDensityScalarCoordinatesEquiv_entry (G := G) (ι := ι) f v.1 u.1)
  have h₁ := representedTraceDensityFinOneEquiv_apply (G := G) d
    (representedFinOneStarAlgEquiv (G := G) Z)
  have h₂ := congrArg
    (fun W => (d : matrixActionRange (G := G) (ι := Fin 1) →L[ℂ] ℂ) W)
    ((representedFinOneStarAlgEquiv (G := G)).symm_apply_apply Z)
  have h₃ := representedTraceDensityEntry_apply (G := G) (ι := ι) v.1 u.1 f Z
  have ht := representedL1DensityAmplification_apply (G := G) (ι := ι) (κ := κ) f X u v
  exact ((((((h₀.trans hc).trans hs).trans h₁).trans h₂).trans h₃).trans ht.symm)

omit [Fintype κ] [DecidableEq κ] in
/-- The usual canonical matrix norm of arbitrary normal scalar functionals. -/
noncomputable def canonicalPredualMatrixNorm
    (Y : Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G))) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖canonicalPredualAmplification (G := G) (κ := Fin k) Y‖))

omit [Fintype κ] [DecidableEq κ] in
/-- The opposite predual convention used by trace-coordinate Lp interpolation. -/
noncomputable def canonicalPredualOppositeMatrixNorm
    (Y : Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G))) : ℝ :=
  canonicalPredualMatrixNorm (G := G) Y.transpose

omit [Fintype κ] [DecidableEq κ] in
/-- Equality with an independently specified cb norm on the entire canonical predual carrier. -/
theorem representedL1DensityCbNorm_eq_canonicalPredualOpposite
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedL1DensityCbNorm (G := G) (ι := ι) f =
      canonicalPredualOppositeMatrixNorm (G := G)
        (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f) := by
  exact congrArg (fun t : ℕ → ℝ => sSup (Set.range t)) (funext (fun k =>
    congrArg norm (canonicalPredualAmplification_transposed_coordinates
      (G := G) (ι := ι) (κ := Fin k) f).symm))

omit [Fintype κ] [DecidableEq κ] in
/-- All matrices of canonical predual functionals have a finite cb supremum. -/
theorem canonicalPredualAmplifications_bddAbove
    (Y : Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G))) :
    BddAbove (Set.range (fun k : ℕ => ‖canonicalPredualAmplification (G := G) (κ := Fin k) Y‖)) := by
  obtain ⟨f, hf⟩ := representedTraceDensityCanonicalPredualCoordinates_surjective (G := G) (ι := ι) Y.transpose
  have hy :
      (representedTraceDensityCanonicalPredualCoordinatesEquiv (G := G) (ι := ι) f).transpose = Y :=
    (congrArg Matrix.transpose hf).trans (Matrix.transpose_transpose Y)
  have hfamily : (fun k : ℕ => ‖canonicalPredualAmplification (G := G) (ι := ι) (κ := Fin k) Y‖) =
      (fun k : ℕ => representedL1DensityLevelNorm (G := G) (ι := ι) (κ := Fin k) f) := by
    funext k
    have harg := congrArg
      (fun W : Matrix ι ι (VectorFunctionalSpace (groupVonNeumann G)) =>
        canonicalPredualAmplification (G := G) (ι := ι) (κ := Fin k) W) hy
    have hm := harg.symm.trans
      (canonicalPredualAmplification_transposed_coordinates (G := G) (ι := ι) (κ := Fin k) f)
    exact congrArg norm hm
  exact Eq.mpr (congrArg (fun t : ℕ → ℝ => BddAbove (Set.range t)) hfamily)
    (representedL1DensityAmplifications_bddAbove (G := G) (ι := ι) f)

end Parcet.GroupTrace
