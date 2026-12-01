import Parcet.GroupTrace.TraceDensityScalarSandwich
import Parcet.GroupTrace.TracialL4SandwichNorm

/-! # Literal scalar homogeneity of completed density sandwiches -/

noncomputable section
namespace Parcet.GroupTrace

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem representedTraceDensityScalarSandwich_smul_left
    (c : ℂ) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedTraceDensityScalarSandwich (G := G) (c • A) B f =
      c • representedTraceDensityScalarSandwich (G := G) A B f := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro X
  change (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
      (representedScalarSandwich (G := G) B (c • A) X) =
    c • (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
      (representedScalarSandwich (G := G) B A X)
  exact (congrArg (fun T => (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) T)
    (representedScalarSandwich_smul_right (G := G) c B A X)).trans
      ((f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ).map_smul c _)

theorem representedTraceDensityScalarSandwich_smul_right
    (c : ℂ) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    representedTraceDensityScalarSandwich (G := G) A (c • B) f =
      c • representedTraceDensityScalarSandwich (G := G) A B f := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro X
  change (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
      (representedScalarSandwich (G := G) (c • B) A X) =
    c • (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
      (representedScalarSandwich (G := G) B A X)
  exact (congrArg (fun T => (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) T)
    (representedScalarSandwich_smul_left (G := G) c B A X)).trans
      ((f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ).map_smul c _)

end Parcet.GroupTrace
