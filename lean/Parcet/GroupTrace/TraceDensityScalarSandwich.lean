import Parcet.GroupTrace.RepresentedScalarHilbertSchmidt
import Parcet.GroupTrace.RepresentedTraceDensity
import Parcet.Analysis.TraceDensityPullback

/-!
# Rectangular scalar sandwiches on the actual closed trace-density spaces

The map is the literal pullback of an existing operator-dual functional.
Cyclicity identifies it on bounded densities, and density proves that the
closed trace-density subspaces are preserved.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance traceDensitySandwichGroupDecidable : DecidableEq G := Classical.decEq G

def representedTraceDensityPullback (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTraceDensitySpace (G := G) (ι := ι) →L[ℂ]
      (matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) :=
  traceDensityPullback (representedTraceCLM (G := G) (ι := ι))
    (representedScalarSandwichOperator (G := G) B A)

theorem representedTraceDensityPullback_apply
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    representedTraceDensityPullback (G := G) A B f X =
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
        (representedScalarSandwich (G := G) B A X) := rfl

theorem representedTraceDensityPullback_inclusion
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTraceDensityPullback (G := G) A B
        (representedTraceDensityInclusion (G := G) (ι := ι) Y) =
      representedTraceDensityFunctional (G := G) (ι := κ)
        (representedScalarSandwich (G := G) A B Y) := by
  ext X
  change representedTrace (G := G) (ι := ι)
      (Y * representedScalarSandwich (G := G) B A X) =
    representedTrace (G := G) (ι := κ) (representedScalarSandwich (G := G) A B Y * X)
  exact representedScalarSandwich_trace_transpose (G := G) B A Y X

theorem representedTraceDensityPullback_mem
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedTraceDensityPullback (G := G) A B f ∈
      traceDensityClosedSubmodule (representedTraceCLM (G := G) (ι := κ)) := by
  apply traceDensityPullback_mem (representedTraceCLM (G := G) (ι := ι))
    (representedTraceCLM (G := G) (ι := κ))
    (representedScalarSandwichOperator (G := G) B A) _ f
  intro Y
  change representedTraceDensityPullback (G := G) A B
    (representedTraceDensityInclusion (G := G) (ι := ι) Y) ∈ _
  rw [representedTraceDensityPullback_inclusion]
  exact (representedTraceDensityInclusion (G := G) (ι := κ)
    (representedScalarSandwich (G := G) A B Y)).property

/-- The completed rectangular density, defined inside the ordinary operator dual. -/
def representedTraceDensityScalarSandwich (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTraceDensitySpace (G := G) (ι := ι) →L[ℂ]
      representedTraceDensitySpace (G := G) (ι := κ) :=
  traceDensityPullbackToSpace (representedTraceCLM (G := G) (ι := ι))
    (representedTraceCLM (G := G) (ι := κ))
    (representedScalarSandwichOperator (G := G) B A)
    (fun Y => representedTraceDensityPullback_mem (G := G) A B
      (representedTraceDensityInclusion (G := G) (ι := ι) Y))

theorem representedTraceDensityScalarSandwich_apply
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    (representedTraceDensityScalarSandwich (G := G) A B f :
        matrixActionRange (G := G) (ι := κ) →L[ℂ] ℂ) X =
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
        (representedScalarSandwich (G := G) B A X) := rfl

theorem representedTraceDensityScalarSandwich_inclusion
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTraceDensityScalarSandwich (G := G) A B
        (representedTraceDensityInclusion (G := G) (ι := ι) Y) =
      representedTraceDensityInclusion (G := G) (ι := κ)
        (representedScalarSandwich (G := G) A B Y) := by
  apply Subtype.ext
  exact representedTraceDensityPullback_inclusion (G := G) A B Y

theorem representedTraceDensityScalarSandwich_norm_le
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    ‖representedTraceDensityScalarSandwich (G := G) A B f‖ ≤
      ‖f‖ * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  have h := traceDensityPullbackToSpace_norm_le
    (representedTraceCLM (G := G) (ι := ι)) (representedTraceCLM (G := G) (ι := κ))
    (representedScalarSandwichOperator (G := G) B A)
    (fun Y => representedTraceDensityPullback_mem (G := G) A B
      (representedTraceDensityInclusion (G := G) (ι := ι) Y))
    (Real.sqrt (frobeniusSq B) * Real.sqrt (frobeniusSq A))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (representedScalarSandwich_hilbertSchmidt_bound (G := G) B A) f
  exact h.trans_eq (by ring)

end Parcet.GroupTrace
