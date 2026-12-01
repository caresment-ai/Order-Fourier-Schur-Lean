import Parcet.Analysis.RelativeFourthInterpolation
import Parcet.Recovery.BlockAbsoluteTrace
import Parcet.GroupTrace.ConcreteCutInterpolation

/-!
# Finite S4 form of relative-weight interpolation

This translates the proved fourth-root interpolation theorem to the
literal finite matrix trace and the existing Schatten-four norm. Its
explicit right endpoint will be supplied by the block-isometry model.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm

attribute [local instance] finiteMatrixCStarAlgebra

local instance matrixRelativeSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _

local instance matrixRelativeStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The right absolute-trace endpoint implies a genuine finite S4 contraction. -/
theorem matrix_relativeWeight_schattenFour_le
    (La LA LB Lb F : Matrix n n ℂ)
    (ha : IsSelfAdjoint La) (hA : IsSelfAdjoint LA)
    (hB : IsSelfAdjoint LB) (hb : IsSelfAdjoint Lb)
    (htrace : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, z.re = 1 → ∀ Y : Matrix n n ℂ,
      ‖Matrix.trace (relativeWeightFamily La LA LB Lb z
          (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z) * Y)‖ ≤
        ‖Y‖ * finiteMatrixAbsoluteTrace
          (quarterSourceFamily F (CFC.log (regularizedGram F ε)) z)) :
    schattenFour (relativeWeightFamily La LA LB Lb (1 / 4 : ℂ) F) ≤ schattenFour F := by
  have h := relativeWeight_fourth_root_bound (finiteMatrixTraceCLM (σ := n))
    finiteMatrixTraceCLM_positive finiteMatrixTraceCLM_cauchy_schwarz
    La LA LB Lb F ha hA hB hb htrace
  have hcol : Real.sqrt (Real.sqrt
      (finiteMatrixTraceCLM ((star F * F) ^ 2)).re) = schattenFour F := by
    simpa only [pow_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, schattenFour_conjTranspose] using
      finiteMatrixTraceCLM_fourth_root F.conjTranspose
  rw [hcol] at h
  simpa only [pow_two, finiteMatrixTraceCLM_fourth_root] using h

end Parcet.Recovery
