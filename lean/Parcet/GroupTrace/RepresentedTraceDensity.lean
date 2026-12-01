import Parcet.Analysis.TraceDensitySpace
import Parcet.GroupTrace.RepresentedTraceContinuity

/-!
# Actual trace densities in the represented operator dual

The bounded represented group algebra maps injectively into its ordinary
operator-norm dual by `Y ↦ (X ↦ τ(YX))`. Its norm is exactly the trace of
the CFC absolute value. Taking the norm closure gives a complete space
with dense bounded trace densities.

This is an independent dual-subspace realization. This file does not
assert equality with a separately defined normal predual, nor a matrix
norm identification for the canonical interpolation structure.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

universe uG uι
variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance representedTraceDensityGroupDecidable : DecidableEq G := Classical.decEq G
local instance representedTraceDensityCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance representedTraceDensityCoefficientStarOrder : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)
local instance representedTraceDensityRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrder (matrixActionRange (G := G) (ι := ι))
local instance representedTraceDensityRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing (matrixActionRange (G := G) (ι := ι))

/-- The actual bilinear trace-density functional on the bounded operator algebra. -/
def representedTraceDensityFunctional (Y : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ :=
  traceDensityFunctional (representedTraceCLM (G := G) (ι := ι)) Y

@[simp] theorem representedTraceDensityFunctional_apply
    (Y X : matrixActionRange (G := G) (ι := ι)) :
    representedTraceDensityFunctional (G := G) (ι := ι) Y X =
      representedTrace (Y * X) := rfl

/-- No absolute-trace formula is built into this operator-dual norm. -/
theorem representedTraceDensityFunctional_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceDensityFunctional (G := G) (ι := ι) Y‖ =
      (representedTrace (CFC.sqrt (star Y * Y))).re :=
  norm_traceDensityFunctional (representedTraceCLM (G := G) (ι := ι))
    (representedTraceCLM_positive (G := G) (ι := ι))
    (representedTrace_mul (G := G) (ι := ι))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι)) Y

theorem representedTraceDensityFunctional_injective :
    Function.Injective (representedTraceDensityFunctional (G := G) (ι := ι)) :=
  traceDensityLinearMap_injective (representedTraceCLM (G := G) (ι := ι))
    (representedTrace_mul (G := G) (ι := ι))
    (representedTrace_faithful (G := G) (ι := ι))

/-- The complete closed space of trace densities in the actual operator dual. -/
abbrev representedTraceDensitySpace :=
  TraceDensitySpace (representedTraceCLM (G := G) (ι := ι))

/-- Continuous inclusion of bounded densities into their dual-norm closure. -/
def representedTraceDensityInclusion :
    matrixActionRange (G := G) (ι := ι) →L[ℂ]
      representedTraceDensitySpace (G := G) (ι := ι) :=
  traceDensityToSpace (representedTraceCLM (G := G) (ι := ι))

@[simp] theorem representedTraceDensityInclusion_coe
    (Y : matrixActionRange (G := G) (ι := ι)) :
    (representedTraceDensityInclusion (G := G) (ι := ι) Y :
        matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) =
      representedTraceDensityFunctional (G := G) (ι := ι) Y := rfl

theorem representedTraceDensityInclusion_apply
    (Y X : matrixActionRange (G := G) (ι := ι)) :
    (representedTraceDensityInclusion (G := G) (ι := ι) Y :
        matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) X =
      representedTrace (Y * X) := rfl

theorem representedTraceDensityInclusion_norm
    (Y : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceDensityInclusion (G := G) (ι := ι) Y‖ =
      (representedTrace (CFC.sqrt (star Y * Y))).re :=
  representedTraceDensityFunctional_norm (G := G) (ι := ι) Y

theorem representedTraceDensityInclusion_injective :
    Function.Injective (representedTraceDensityInclusion (G := G) (ι := ι)) :=
  traceDensityToSpace_injective (representedTraceCLM (G := G) (ι := ι))
    (representedTrace_mul (G := G) (ι := ι))
    (representedTrace_faithful (G := G) (ι := ι))

theorem representedTraceDensityInclusion_dense :
    DenseRange (representedTraceDensityInclusion (G := G) (ι := ι)) :=
  traceDensityToSpace_dense (representedTraceCLM (G := G) (ι := ι))

theorem representedTraceDensitySpace_eval_bound
    (φ : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := ι)) :
    ‖(φ : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) X‖ ≤ ‖φ‖ * ‖X‖ :=
  traceDensitySpace_eval_bound (representedTraceCLM (G := G) (ι := ι)) φ X

end Parcet.GroupTrace
