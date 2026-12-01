import Parcet.Recovery.FiniteRuanWeights
import Parcet.Recovery.FiniteFullDualMatrixPairing
import Parcet.Recovery.FiniteFullDualMatrixSandwich

/-!
# Normalizing a dominated matrix functional into an actual full-dual matrix

The inverse roots normalize the literal trace density. The coefficient
criterion proves complete contractivity from the two concrete state
quadratic bounds. Reconstruction is exact and its Hilbert--Schmidt cost
is explicit. The state domination used here is discharged separately by
the finite Ruan argument.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance ruanNormalizationOrder {j : Type*} [Fintype j] [DecidableEq j] :
    PartialOrder (Matrix j j ℂ) := CStarAlgebra.spectralOrder _
local instance ruanNormalizationStarOrder {j : Type*} [Fintype j] [DecidableEq j] :
    StarOrderedRing (Matrix j j ℂ) := CStarAlgebra.spectralOrderedRing _

/-- Inverse roots turn state bounds into exact Hilbert--Schmidt trace tests. -/
theorem finiteRuan_normalized_trace_bound
    (Z : Matrix (A × ι) (A × ι) ℂ) (P Q H K : Matrix ι ι ℂ)
    (hH : H.PosDef) (hK : K.PosDef) (hPH : P ≤ H * H) (hQK : Q ≤ K * K)
    (hdom : ∀ (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
      (X : Matrix (A × κ) (A × κ) ℂ),
      ‖Matrix.trace (Z * scalarBlockSandwich a b X)‖ ≤
        Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
          schattenFourSandwichNorm X * Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re)
    (X : Matrix (A × κ) (A × κ) ℂ) (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ) :
    ‖Matrix.trace (scalarBlockSandwich K⁻¹ H⁻¹ Z * scalarBlockSandwich a b X)‖ ≤
      schattenFourSandwichNorm X * Real.sqrt (frobeniusSq a) * Real.sqrt (frobeniusSq b) := by
  rw [scalarBlockSandwich_trace_transpose, scalarBlockSandwich_comp]
  have hp := finiteRuan_left_trace_inverse_bound P H hH hPH a
  have hq := finiteRuan_right_trace_inverse_bound Q K hK hQK b
  calc
    _ ≤ Real.sqrt (Matrix.trace (P * ((H⁻¹ * a) *
          (H⁻¹ * a).conjTranspose))).re * schattenFourSandwichNorm X *
        Real.sqrt (Matrix.trace (Q * ((b * K⁻¹).conjTranspose * (b * K⁻¹)))).re :=
      hdom _ _ X
    _ ≤ Real.sqrt (frobeniusSq a) * schattenFourSandwichNorm X * Real.sqrt (frobeniusSq b) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) (schattenFourSandwichNorm_nonneg X))
        (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (schattenFourSandwichNorm_nonneg X))
    _ = _ := by ring

/-- Every amplification of the normalized density is contractive. -/
theorem finiteRuan_normalized_amplification_bound
    (Z : Matrix (A × ι) (A × ι) ℂ) (P Q H K : Matrix ι ι ℂ)
    (hH : H.PosDef) (hK : K.PosDef) (hPH : P ≤ H * H) (hQK : Q ≤ K * K)
    (hdom : ∀ (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
      (X : Matrix (A × κ) (A × κ) ℂ),
      ‖Matrix.trace (Z * scalarBlockSandwich a b X)‖ ≤
        Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
          schattenFourSandwichNorm X * Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re)
    (X : Matrix (A × κ) (A × κ) ℂ) :
    ‖finiteL1EntryAmplification (scalarBlockSandwich K⁻¹ H⁻¹ Z) X‖ ≤
      schattenFourSandwichNorm X := by
  apply matrix_opNorm_le_of_coefficient_bound _ _ (schattenFourSandwichNorm_nonneg X)
  intro U V
  rw [finiteL1EntryAmplification_scalar_pairing, scalarBlockSandwich_trace_transpose]
  simpa only [frobeniusSq_entrywiseStar, frobeniusSq_transpose] using
    finiteRuan_normalized_trace_bound Z P Q H K hH hK hPH hQK hdom X
      (fun i r => star (U i r)) V.transpose

omit [Fintype κ] [DecidableEq κ] in
/-- The independently defined q sandwich norm is at most one. -/
theorem finiteRuan_normalized_fourThirdSandwichNorm_le_one
    (Z : Matrix (A × ι) (A × ι) ℂ) (P Q H K : Matrix ι ι ℂ)
    (hH : H.PosDef) (hK : K.PosDef) (hPH : P ≤ H * H) (hQK : Q ≤ K * K)
    (hdom : ∀ (a b : Matrix ι ι ℂ) (X : Matrix (A × ι) (A × ι) ℂ),
      ‖Matrix.trace (Z * scalarBlockSandwich a b X)‖ ≤
        Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
          schattenFourSandwichNorm X * Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re) :
    finiteFourThirdSandwichNorm (scalarBlockSandwich K⁻¹ H⁻¹ Z) ≤ 1 := by
  apply finiteFourThirdSandwichNorm_le _ 1 zero_le_one
  apply finiteFourThirds_tests_bound_of_entryPairingAmplification _ 1 zero_le_one
  intro X
  simpa only [one_mul] using finiteRuan_normalized_amplification_bound Z P Q H K hH hK hPH hQK hdom X

omit [DecidableEq A] [Fintype κ] [DecidableEq κ] in
theorem finiteRuan_normalized_reconstruction (Z : Matrix (A × ι) (A × ι) ℂ)
    (H K : Matrix ι ι ℂ) (hH : H.PosDef) (hK : K.PosDef) :
    scalarBlockSandwich K H (scalarBlockSandwich K⁻¹ H⁻¹ Z) = Z := by
  rw [scalarBlockSandwich_comp,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit),
    scalarBlockSandwich_one]

omit [DecidableEq A] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Every functional on the finite matrix carrier has a literal bilinear trace density. -/
theorem finiteSandwichFunctional_trace_representation
    (F : NormedSpace.Dual ℂ (SchattenFourSandwichSpace A ι)) :
    ∃ Z : Matrix (A × ι) (A × ι) ℂ, ∀ X : Matrix (A × ι) (A × ι) ℂ,
      F (schattenFourSandwichSpaceLinearEquiv.symm X) = Matrix.trace (Z * X) := by
  let f : SchattenFourSpace (A × ι) (A × ι) →L[ℂ] ℂ :=
    ((F.toLinearMap.comp schattenFourSandwichSpaceLinearEquiv.symm.toLinearMap).comp
      schattenFourSpaceLinearEquiv.toLinearMap).toContinuousLinearMap
  obtain ⟨Z, hZ⟩ := (finiteSchattenFourBilinearFunctional_bijective (A := A × ι)).surjective f
  refine ⟨Z, fun X => ?_⟩
  have h := congrArg (fun t : NormedSpace.Dual ℂ (SchattenFourSpace (A × ι) (A × ι)) =>
    t (schattenFourSpaceLinearEquiv.symm X)) hZ
  dsimp only at h
  rw [finiteSchattenFourBilinearFunctional_apply] at h
  exact h.symm

end Parcet.Recovery
