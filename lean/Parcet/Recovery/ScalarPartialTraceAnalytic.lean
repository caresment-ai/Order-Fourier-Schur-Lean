import Parcet.Recovery.ScalarPartialTraceWeights
import Parcet.Analysis.PositiveMatrixLogPowers
import Parcet.Analysis.ScaledExpGram

/-!
# Spectral order and exponentials for scalar partial traces

This file connects the algebraic positive finite partial trace with the
spectral C-star order used by interpolation. Scalar amplification also
preserves the actual exponential; logarithms can therefore be taken on
the smaller scalar matrix algebra.
-/

noncomputable section

namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra

local instance scalarPartialTraceAnalyticSpectralOrder
    {n : Type*} [Fintype n] [DecidableEq n] : PartialOrder (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrder _

local instance scalarPartialTraceAnalyticStarOrderedRing
    {n : Type*} [Fintype n] [DecidableEq n] : StarOrderedRing (Matrix n n ℂ) :=
  CStarAlgebra.spectralOrderedRing _

theorem matrix_posSemidef_of_spectral_nonneg
    {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : 0 ≤ X) :
    X.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt X)
  have hs : (CFC.sqrt X).conjTranspose = CFC.sqrt X :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := X))).star_eq
  simpa only [hs, CFC.sqrt_mul_sqrt_self X hX] using h

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι]

theorem scalarPartialTrace_spectral_nonneg
    {X : Matrix (A × ι) (A × ι) ℂ} (hX : 0 ≤ X) : 0 ≤ scalarPartialTrace X :=
  positiveMatrix_nonneg (scalarPartialTrace_posSemidef (matrix_posSemidef_of_spectral_nonneg hX))

theorem scalarPartialTrace_monotone :
    Monotone (scalarPartialTrace (A := A) (ι := ι) (κ := ι)) := by
  intro X Y hXY
  rw [← sub_nonneg, ← scalarPartialTrace_sub]
  exact scalarPartialTrace_spectral_nonneg (sub_nonneg.mpr hXY)

omit [Fintype A] [Fintype ι] [DecidableEq ι] in
theorem scalarBlockLift_isSelfAdjoint {L : Matrix ι ι ℂ} (hL : IsSelfAdjoint L) :
    IsSelfAdjoint (scalarBlockLift (A := A) L) := by
  change (scalarBlockLift L).conjTranspose = scalarBlockLift L
  rw [scalarBlockLift_conjTranspose]
  exact congrArg (scalarBlockLift (A := A)) hL.star_eq

theorem scalarBlockLiftStarAlgHom_continuous :
    Continuous (scalarBlockLiftStarAlgHom (A := A) (ι := ι)) :=
  (LinearMap.toContinuousLinearMap scalarBlockLiftStarAlgHom.toAlgHom.toLinearMap).continuous

theorem scalarBlockLift_exp (L : Matrix ι ι ℂ) :
    NormedSpace.exp ℂ (scalarBlockLift (A := A) L) =
      scalarBlockLift (NormedSpace.exp ℂ L) :=
  (NormedSpace.map_exp ℂ (scalarBlockLiftStarAlgHom (A := A) (ι := ι))
    (scalarBlockLiftStarAlgHom_continuous (A := A) (ι := ι)) L).symm

theorem scaledExpFamily_scalarBlockLift (L : Matrix ι ι ℂ) (c : ℝ) (z : ℂ) :
    scaledExpFamily (scalarBlockLift (A := A) L) c z =
      scalarBlockLift (scaledExpFamily L c z) := by
  unfold scaledExpFamily
  rw [← scalarBlockLift_smul, scalarBlockLift_exp]

omit [Fintype A] [DecidableEq A] in
theorem matrix_regularizedGram_eq (X : Matrix ι ι ℂ) (δ : ℝ) :
    regularizedGram X δ = X.conjTranspose * X + (δ : ℂ) • 1 := by
  rw [regularizedGram, Algebra.algebraMap_eq_smul_one,
    ← IsScalarTower.algebraMap_smul ℂ δ (1 : Matrix ι ι ℂ)]
  exact add_comm _ _

end Parcet.Recovery
