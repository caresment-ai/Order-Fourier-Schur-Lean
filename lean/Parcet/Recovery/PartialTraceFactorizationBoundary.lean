import Parcet.Recovery.PartialTraceBoundaryMoments
import Parcet.Analysis.QuarterSourceFactorization

/-!
# The actual trace endpoint for marginal factorization

The source regularization is fixed. Its left half has a row marginal
bounded by the chosen left eighth power, and its right half has the
right eighth-power marginal exactly. Relative exponential weights then
give the required constant trace bound on the entire right boundary.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

local instance partialTraceFactorizationBoundarySpectralOrder
    {n : Type*} [Fintype n] [DecidableEq n] : PartialOrder (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrder _

local instance partialTraceFactorizationBoundaryStarOrderedRing
    {n : Type*} [Fintype n] [DecidableEq n] : StarOrderedRing (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrderedRing _

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι]

theorem quarterSourceRightHalf_partialTrace_le
    (X : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ)
    {M : Matrix ι ι ℂ}
    (hM : M ^ 8 = scalarPartialTrace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2))
    (z : ℂ) (hz : z.re = 1) :
    scalarPartialTrace
      (quarterSourceRightHalf X (CFC.log (regularizedGram X δ)) z *
        star (quarterSourceRightHalf X (CFC.log (regularizedGram X δ)) z)) ≤ M ^ 8 := by
  have h := scalarPartialTrace_monotone (quarterSourceRightHalf_rowGram_le X hδ z hz)
  simpa only [matrix_regularizedGram_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← hM] using h

theorem regularizedGram_partialTrace_colGram
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) {M : Matrix ι ι ℂ}
    (hM : M ^ 8 = scalarPartialTrace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2)) :
    scalarPartialTrace (star (regularizedGram X δ) * regularizedGram X δ) = M ^ 8 := by
  rw [(regularizedGram_selfAdjoint X δ).star_eq, ← pow_two, matrix_regularizedGram_eq, ← hM]

theorem matrix_relativeWeight_partialTrace_endpoint
    (X : Matrix (A × ι) (A × ι) ℂ) {δ : ℝ} (hδ : 0 < δ)
    {a M N b : Matrix ι ι ℂ}
    (ha : a.PosDef) (hM : M.PosDef) (hN : N.PosDef) (hb : b.PosDef)
    (hMl : M ^ 8 = scalarPartialTrace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2))
    (hNr : N ^ 8 = scalarPartialTrace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2))
    (z : ℂ) (hz : z.re = 1) (Y : Matrix (A × ι) (A × ι) ℂ) :
    ‖Matrix.trace
      (relativeWeightFamily (scalarBlockLift (CFC.log a)) (scalarBlockLift (CFC.log M))
        (scalarBlockLift (CFC.log N)) (scalarBlockLift (CFC.log b)) z
        (quarterSourceFamily X (CFC.log (regularizedGram X δ)) z) * Y)‖ ≤
      ‖Y‖ * (schattenEight a ^ 4 * schattenEight b ^ 4) := by
  let P₀ := quarterSourceRightHalf X (CFC.log (regularizedGram X δ)) z
  let Q₀ := regularizedGram X δ
  let P := scalarBlockLift (scaledExpFamily (CFC.log a) 4 z *
    scaledExpFamily (CFC.log M) (-4) z) * P₀
  let Q := Q₀ * scalarBlockLift (scaledExpFamily (CFC.log N) (-4) z *
    scaledExpFamily (CFC.log b) 4 z)
  have hP : scalarPartialTrace (P * star P) ≤ a ^ 8 :=
    partialTrace_relative_left_rowGram_le ha hM P₀
      (quarterSourceRightHalf_partialTrace_le X hδ hMl z hz) z hz
  have hQ : scalarPartialTrace (star Q * Q) ≤ b ^ 8 :=
    (partialTrace_relative_right_colGram_eq hN hb Q₀
      (regularizedGram_partialTrace_colGram X δ hNr) z hz).le
  have heq : relativeWeightFamily
      (scalarBlockLift (CFC.log a)) (scalarBlockLift (CFC.log M))
      (scalarBlockLift (CFC.log N)) (scalarBlockLift (CFC.log b)) z
      (quarterSourceFamily X (CFC.log (regularizedGram X δ)) z) = P * Q := by
    simp only [P, Q, P₀, Q₀, relativeWeightFamily, scaledExpFamily_scalarBlockLift,
      quarterSourceFamily_regularized_factor X hδ z, scalarBlockLift_mul, Matrix.mul_assoc]
  rw [heq]
  simpa only [mul_assoc] using
    matrix_trace_two_factor_bound_of_partial_moments P Q Y ha.isHermitian hb.isHermitian hP hQ

end Parcet.Recovery
