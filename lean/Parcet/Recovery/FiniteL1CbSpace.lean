import Parcet.Recovery.FiniteL1CbNormData

/-! # The concrete complete matrix predual endpoint in finite dimension -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra

variable (A ι : Type*) [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

abbrev finiteL1CbSpace := FunctionNormSpace (finiteL1CbNormData (A := A) (ι := ι))

def finiteL1CbSpaceEquiv : finiteL1CbSpace A ι ≃L[ℂ] Matrix (A × ι) (A × ι) ℂ :=
  functionNormSpaceEquiv (finiteL1CbNormData (A := A) (ι := ι))

def finiteL1CbInclusion : Matrix (A × ι) (A × ι) ℂ →L[ℂ] finiteL1CbSpace A ι :=
  (finiteL1CbSpaceEquiv A ι).symm.toContinuousLinearMap

def finiteL1CbToDual : finiteL1CbSpace A ι →L[ℂ]
    (Matrix (A × ι) (A × ι) ℂ →L[ℂ] ℂ) :=
  (traceDensityMap (finiteMatrixTraceCLM (σ := A × ι))).comp
    (finiteL1CbSpaceEquiv A ι).toContinuousLinearMap

variable {A ι}

theorem finiteL1CbSpace_norm (y : finiteL1CbSpace A ι) :
    ‖y‖ = finiteL1CbNorm (finiteL1CbSpaceEquiv A ι y) := rfl

theorem finiteL1CbInclusion_norm (Y : Matrix (A × ι) (A × ι) ℂ) :
    ‖finiteL1CbInclusion A ι Y‖ = finiteL1CbNorm Y := by
  rw [finiteL1CbSpace_norm]
  exact congrArg finiteL1CbNorm ((finiteL1CbSpaceEquiv A ι).apply_symm_apply Y)

theorem finiteL1CbToDual_apply (y : finiteL1CbSpace A ι)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbToDual A ι y X = Matrix.trace (finiteL1CbSpaceEquiv A ι y * X) := rfl

theorem finiteL1CbToDual_inclusion (Y X : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbToDual A ι (finiteL1CbInclusion A ι Y) X = Matrix.trace (Y * X) := by
  rw [finiteL1CbToDual_apply]
  exact congrArg (fun Z => Matrix.trace (Z * X)) ((finiteL1CbSpaceEquiv A ι).apply_symm_apply Y)

theorem finiteL1CbInclusion_norm_le_of_amplification_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ)
    (h : ∀ k : ℕ, ‖finiteL1Amplification (κ := Fin k) Y‖ ≤ K) :
    ‖finiteL1CbInclusion A ι Y‖ ≤ K := by
  rw [finiteL1CbInclusion_norm]
  exact (finiteL1CbNorm_le_iff Y K).mpr h

end Parcet.Recovery
