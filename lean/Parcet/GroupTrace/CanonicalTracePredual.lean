import Parcet.Analysis.VectorTraceDensity
import Parcet.Analysis.DualIsometryEquiv
import Parcet.GroupTrace.TracePlancherel

/-!
# The actual canonical trace-density predual of the group algebra

The regular vector is cyclic because each finitely supported coefficient
vector is the image of a finite combination of group unitaries. The trace
density closure consequently equals the independently constructed vector
functional predual. Evaluation gives a surjective linear isometry from
the concrete group algebra to the full dual of this complete trace-density
space. No normal-predual identification or operator-space norm is assumed.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis
open scoped BigOperators ENNReal

attribute [local instance] vectorFunctionalAlgebraGroup vectorFunctionalAlgebraSpace
  vectorFunctionalDualGroup vectorFunctionalDualSpace vectorFunctionalClosedGroup
  vectorFunctionalClosedSeminormedGroup vectorFunctionalClosedSpace

universe uG
variable {G : Type uG} [Group G]

local instance canonicalTracePredualGroupDecidable : DecidableEq G := Classical.decEq G
local instance canonicalTracePredualSpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder _
local instance canonicalTracePredualStarOrder : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing _
local instance canonicalTracePredualAlgebraGroup : NormedAddCommGroup (groupVonNeumann G) :=
  inferInstance
local instance canonicalTracePredualAlgebraSeminormedGroup :
    SeminormedAddCommGroup (groupVonNeumann G) :=
  canonicalTracePredualAlgebraGroup.toSeminormedAddCommGroup
local instance canonicalTracePredualDensityGroup :
    NormedAddCommGroup (TraceDensitySpace ((canonicalTraceCLM (G := G)))) :=
  Submodule.normedAddCommGroup (traceDensityClosedSubmodule ((canonicalTraceCLM (G := G))))
local instance canonicalTracePredualDensitySeminormedGroup :
    SeminormedAddCommGroup (TraceDensitySpace ((canonicalTraceCLM (G := G)))) :=
  canonicalTracePredualDensityGroup.toSeminormedAddCommGroup
local instance canonicalTracePredualDensitySpace :
    NormedSpace ℂ (TraceDensitySpace ((canonicalTraceCLM (G := G)))) :=
  Submodule.normedSpace (traceDensityClosedSubmodule ((canonicalTraceCLM (G := G))))
local instance canonicalTracePredualDensityDualGroup :
    NormedAddCommGroup (TraceDensitySpace ((canonicalTraceCLM (G := G))) →L[ℂ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalTracePredualDensityDualSpace :
    NormedSpace ℂ (TraceDensitySpace ((canonicalTraceCLM (G := G))) →L[ℂ] ℂ) :=
  ContinuousLinearMap.toNormedSpace

local instance canonicalTracePredualDensityDualSeminormedGroup :
    SeminormedAddCommGroup (TraceDensitySpace ((canonicalTraceCLM (G := G))) →L[ℂ] ℂ) :=
  canonicalTracePredualDensityDualGroup.toSeminormedAddCommGroup
local instance canonicalTracePredualDensityDualModule :
    Module ℂ (TraceDensitySpace ((canonicalTraceCLM (G := G))) →L[ℂ] ℂ) :=
  ContinuousLinearMap.module

theorem coefficientVector_groupUnitary_smul (g : G) (c : ℂ) :
    (coefficientVector (G := G)) (c • groupUnitary g) = lp.single 2 g c := by
  ext h
  change fourierCoefficient (c • groupUnitary g) h =
    (lp.single (E := fun _ : G => ℂ) 2 g c) h
  rw [fourierCoefficient_smul, fourierCoefficient_groupUnitary]
  by_cases he : g = h
  · subst h
    simp
  · simp [lp.single_apply, Pi.single_apply, he, Ne.symm he]

/-- The regular trace vector is genuinely cyclic in the whole Hilbert space. -/
theorem coefficientVectorCLM_dense : DenseRange (coefficientVectorCLM (G := G)) := by
  intro ξ
  let Q : Submodule ℂ (GroupHilbert G) :=
    ((coefficientVector (G := G))).range.topologicalClosure
  change ξ ∈ Q
  have hsingle (g : G) (c : ℂ) : lp.single 2 g c ∈ Q :=
    Submodule.le_topologicalClosure _ ⟨c • groupUnitary g, coefficientVector_groupUnitary_smul g c⟩
  have hclosed : IsClosed (Q : Set (GroupHilbert G)) :=
    Submodule.isClosed_topologicalClosure _
  exact hclosed.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ)
    (Filter.Eventually.of_forall (fun s => Q.sum_mem (fun g _ => hsingle g (ξ g))))

theorem canonicalTraceCLM_eq_inner_deltaOne (Y : groupVonNeumann G) :
    (canonicalTraceCLM (G := G)) Y = @inner ℂ (GroupHilbert G) _ (deltaOne (G := G))
      ((Y : GroupOperator G) (deltaOne (G := G))) := by
  rw [canonicalTraceCLM_apply, canonicalTrace_eq_inner, ← deltaOne_eq]

/-- The two independently defined closed dual subspaces coincide. -/
theorem canonicalTraceDensityClosedSubmodule_eq_vector :
    traceDensityClosedSubmodule ((canonicalTraceCLM (G := G))) =
      vectorFunctionalClosedSubmodule (groupVonNeumann G) :=
  traceDensityClosedSubmodule_eq_vector_of_cyclic (groupVonNeumann G)
    ((canonicalTraceCLM (G := G))) (deltaOne (G := G)) canonicalTraceCLM_eq_inner_deltaOne
    (canonicalTrace_mul (G := G)) coefficientVectorCLM_dense

def canonicalTraceDensityVectorEquiv :
    TraceDensitySpace ((canonicalTraceCLM (G := G))) ≃ₗᵢ[ℂ]
      VectorFunctionalSpace (groupVonNeumann G) :=
  cyclicTraceDensityVectorEquiv (groupVonNeumann G) ((canonicalTraceCLM (G := G)))
    (deltaOne (G := G)) canonicalTraceCLM_eq_inner_deltaOne (canonicalTrace_mul (G := G)) coefficientVectorCLM_dense

@[simp] theorem canonicalTraceDensityVectorEquiv_coe
    (φ : TraceDensitySpace ((canonicalTraceCLM (G := G)))) :
    (canonicalTraceDensityVectorEquiv (G := G) φ : groupVonNeumann G →L[ℂ] ℂ) =
      (φ : groupVonNeumann G →L[ℂ] ℂ) := rfl

/-- A surjective isometric dual realization of the actual group algebra,
using the independently constructed complete trace-density space. -/
def canonicalTracePredualEquiv :=
  vectorFunctionalPredualOfSubmodule (H := GroupHilbert G) (groupVonNeumannBundled G)
    (traceDensityClosedSubmodule ((canonicalTraceCLM (G := G))))
    (canonicalTraceDensityClosedSubmodule_eq_vector (G := G))

@[simp] theorem canonicalTracePredualEquiv_apply
    (A : groupVonNeumann G) (φ : TraceDensitySpace ((canonicalTraceCLM (G := G)))) :
    canonicalTracePredualEquiv (G := G) A φ = (φ : groupVonNeumann G →L[ℂ] ℂ) A := rfl

theorem canonicalTracePredualEquiv_density
    (A Y : groupVonNeumann G) :
    canonicalTracePredualEquiv (G := G) A (traceDensityToSpace (canonicalTraceCLM (G := G)) Y) =
      (canonicalTrace (G := G)) (Y * A) := rfl

theorem canonicalTracePredualEvaluation_surjective :
    Function.Surjective (canonicalTracePredualEquiv (G := G)) :=
  (canonicalTracePredualEquiv (G := G)).surjective

theorem canonicalTraceCLM_positive (Y : groupVonNeumann G) :
    0 ≤ ((canonicalTraceCLM (G := G)) (star Y * Y)).re :=
  vectorTrace_positive (groupVonNeumann G) (canonicalTraceCLM (G := G)) (deltaOne (G := G))
    canonicalTraceCLM_eq_inner_deltaOne Y

theorem canonicalTraceCLM_secondRoot (Y : groupVonNeumann G) :
    Real.sqrt ((canonicalTraceCLM (G := G)) (star Y * Y)).re = ‖(coefficientVector (G := G)) Y‖ :=
  vectorTrace_secondRoot (groupVonNeumann G) (canonicalTraceCLM (G := G)) (deltaOne (G := G))
    canonicalTraceCLM_eq_inner_deltaOne Y

theorem canonicalTraceCLM_cauchy_schwarz (X Y : groupVonNeumann G) :
    ‖(canonicalTraceCLM (G := G)) (X * Y)‖ ≤
      Real.sqrt ((canonicalTraceCLM (G := G)) (star X * X)).re *
        Real.sqrt ((canonicalTraceCLM (G := G)) (star Y * Y)).re :=
  vectorTrace_cauchy_schwarz (groupVonNeumann G) (canonicalTraceCLM (G := G)) (deltaOne (G := G))
    canonicalTraceCLM_eq_inner_deltaOne (canonicalTrace_mul (G := G)) X Y

/-- The trace norm on bounded elements is identified with an actual
complete predual norm, rather than assigned as its definition. -/
theorem canonicalTraceDensityInclusion_norm (Y : groupVonNeumann G) :
    ‖traceDensityToSpace ((canonicalTraceCLM (G := G))) Y‖ =
      ((canonicalTrace (G := G)) (CFC.sqrt (star Y * Y))).re :=
  traceDensityToSpace_norm ((canonicalTraceCLM (G := G))) canonicalTraceCLM_positive
    (canonicalTrace_mul (G := G)) canonicalTraceCLM_cauchy_schwarz Y

end Parcet.GroupTrace
