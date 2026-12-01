import Parcet.GroupTrace.TracialScalarPartialTrace
import Parcet.Recovery.ScalarPartialTraceWeights

/-!
# Scalar eighth-root margins of represented tracial Gram operators

The canonical partial trace of each regularized Gram square is a
positive scalar matrix. A positive regularization makes it positive
definite, including at an empty scalar level. The two eighth-root
weights have exact trace moments, and their S8 norm product converges
to the actual represented tracial fourth root.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped Matrix ComplexOrder

universe uG uι

section AlgebraicWeights

variable {B : Type*} [CStarAlgebra B]

theorem partialTraceWeight_square_decomposition (H : B) (δ : ℝ) :
    (H + (δ : ℂ) • 1) ^ 2 =
      (H ^ 2 + ((2 * δ : ℝ) : ℂ) • H) + ((δ ^ 2 : ℝ) : ℂ) • 1 := by
  simp only [pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

theorem partialTraceWeight_trace_square (τ : B →ₗ[ℂ] ℂ) (H : B) (δ : ℝ) :
    τ ((H + (δ : ℂ) • 1) ^ 2) =
      τ (H ^ 2) + ((2 * δ : ℝ) : ℂ) * τ H + ((δ ^ 2 : ℝ) : ℂ) * τ 1 := by
  rw [partialTraceWeight_square_decomposition, map_add, map_add, map_smul, map_smul]
  rfl

theorem partialTraceWeight_trace_gram_square (τ : B →ₗ[ℂ] ℂ)
    (hτ : ∀ S R : B, τ (S * R) = τ (R * S)) (T : B) (δ : ℝ) :
    τ ((T * star T + (δ : ℂ) • 1) ^ 2) =
      τ ((star T * T + (δ : ℂ) • 1) ^ 2) := by
  rw [partialTraceWeight_trace_square, partialTraceWeight_trace_square]
  have h₂ : τ ((T * star T) ^ 2) = τ ((star T * T) ^ 2) := by
    simp only [pow_two, mul_assoc]
    rw [hτ T]
    simp only [mul_assoc]
  rw [h₂, hτ T (star T)]

variable [PartialOrder B] [StarOrderedRing B]

theorem partialTraceWeight_positive_map_gram_square
    {n : Type*} [Fintype n] [DecidableEq n] (E : B →ₗ[ℂ] Matrix n n ℂ)
    (hEone : E 1 = 1) (hEpos : ∀ H : B, 0 ≤ H → (E H).PosSemidef)
    (T : B) (δ : ℝ) (hδ : 0 < δ) :
    (E ((T * star T + (δ : ℂ) • 1) ^ 2)).PosDef := by
  have hH : 0 ≤ T * star T := mul_star_self_nonneg T
  have hrest : 0 ≤ (T * star T) ^ 2 + ((2 * δ : ℝ) : ℂ) • (T * star T) := by
    rw [Complex.coe_smul]
    exact add_nonneg (IsSelfAdjoint.of_nonneg hH).sq_nonneg
      (smul_nonneg (mul_nonneg (by norm_num) hδ.le) hH)
  rw [partialTraceWeight_square_decomposition, map_add, map_smul, hEone]
  exact matrix_posDef_add_real_smul_one _ (hEpos _ hrest) (δ ^ 2) (sq_pos_of_pos hδ)

end AlgebraicWeights

variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance tracialPartialTraceWeightsCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance tracialPartialTraceWeightsCoefficientStarOrder : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)
local instance tracialPartialTraceWeightsRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrder (matrixActionRange (G := G) (ι := ι))
local instance tracialPartialTraceWeightsRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing (matrixActionRange (G := G) (ι := ι))
local instance tracialPartialTraceWeightsRangeOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) :=
  StarOrderedRing.toIsOrderedAddMonoid
local instance tracialPartialTraceWeightsRangeAddLeftMono :
    AddLeftMono (matrixActionRange (G := G) (ι := ι)) :=
  IsOrderedAddMonoid.toAddLeftMono
local instance tracialPartialTraceWeightsRangeAddRightMono :
    AddRightMono (matrixActionRange (G := G) (ι := ι)) :=
  IsOrderedAddMonoid.toAddRightMono

theorem represented_regularizedRowGram_selfAdjoint
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    IsSelfAdjoint (T * star T + (δ : ℂ) • 1) := by
  change star (T * star T + (δ : ℂ) • 1) = T * star T + (δ : ℂ) • 1
  simp only [star_add, star_mul, star_star, star_smul, star_one,
    Complex.star_def, Complex.conj_ofReal]

theorem representedScalarPartialTrace_regularizedRowGram_sq_posSemidef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    (representedScalarPartialTrace (G := G) (ι := ι)
      ((T * star T + (δ : ℂ) • 1) ^ 2)).PosSemidef :=
  representedScalarPartialTrace_posSemidef_of_nonneg (G := G) (ι := ι) _
    (represented_regularizedRowGram_selfAdjoint T δ).sq_nonneg

theorem representedScalarPartialTrace_regularizedColGram_sq_posSemidef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    (representedScalarPartialTrace (G := G) (ι := ι)
      ((star T * T + (δ : ℂ) • 1) ^ 2)).PosSemidef := by
  simpa only [star_star] using
    representedScalarPartialTrace_regularizedRowGram_sq_posSemidef (G := G) (ι := ι) (star T) δ

theorem represented_regularizedSquare_decomposition
    (H : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    (H + (δ : ℂ) • 1) ^ 2 =
      (H ^ 2 + ((2 * δ : ℝ) : ℂ) • H) + ((δ ^ 2 : ℝ) : ℂ) • 1 :=
  partialTraceWeight_square_decomposition H δ

theorem representedScalarPartialTrace_regularizedRowGram_sq_posDef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) (hδ : 0 < δ) :
    (representedScalarPartialTrace (G := G) (ι := ι)
      ((T * star T + (δ : ℂ) • 1) ^ 2)).PosDef :=
  partialTraceWeight_positive_map_gram_square
    (representedScalarPartialTraceLinearMap (G := G) (ι := ι))
    (representedScalarPartialTrace_one (G := G) (ι := ι))
    (representedScalarPartialTrace_posSemidef_of_nonneg (G := G) (ι := ι)) T δ hδ

theorem representedScalarPartialTrace_regularizedColGram_sq_posDef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) (hδ : 0 < δ) :
    (representedScalarPartialTrace (G := G) (ι := ι)
      ((star T * T + (δ : ℂ) • 1) ^ 2)).PosDef := by
  simpa only [star_star] using
    representedScalarPartialTrace_regularizedRowGram_sq_posDef (G := G) (ι := ι) (star T) δ hδ

def representedPartialTraceLeftEighthWeight
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) : Matrix ι ι ℂ :=
  matrixPositiveEighthRoot
    (representedScalarPartialTrace_regularizedRowGram_sq_posSemidef (G := G) (ι := ι) T δ)

def representedPartialTraceRightEighthWeight
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) : Matrix ι ι ℂ :=
  matrixPositiveEighthRoot
    (representedScalarPartialTrace_regularizedColGram_sq_posSemidef (G := G) (ι := ι) T δ)

theorem representedPartialTraceLeftEighthWeight_posSemidef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ).PosSemidef :=
  matrixPositiveEighthRoot_posSemidef _

theorem representedPartialTraceRightEighthWeight_posSemidef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ).PosSemidef :=
  matrixPositiveEighthRoot_posSemidef _

theorem representedPartialTraceLeftEighthWeight_posDef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) (hδ : 0 < δ) :
    (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ).PosDef :=
  matrixPositiveEighthRoot_posDef
    (representedScalarPartialTrace_regularizedRowGram_sq_posDef (G := G) (ι := ι) T δ hδ)

theorem representedPartialTraceRightEighthWeight_posDef
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) (hδ : 0 < δ) :
    (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ).PosDef :=
  matrixPositiveEighthRoot_posDef
    (representedScalarPartialTrace_regularizedColGram_sq_posDef (G := G) (ι := ι) T δ hδ)

theorem representedPartialTraceLeftEighthWeight_pow_eight
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ ^ 8 =
      representedScalarPartialTrace (G := G) (ι := ι) ((T * star T + (δ : ℂ) • 1) ^ 2) :=
  matrixPositiveEighthRoot_pow_eight _

theorem representedPartialTraceRightEighthWeight_pow_eight
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ ^ 8 =
      representedScalarPartialTrace (G := G) (ι := ι) ((star T * T + (δ : ℂ) • 1) ^ 2) :=
  matrixPositiveEighthRoot_pow_eight _

theorem representedPartialTraceLeftEighthWeight_schattenEight_pow_eight
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ) ^ 8 =
      (representedTrace (G := G) (ι := ι) ((T * star T + (δ : ℂ) • 1) ^ 2)).re := by
  rw [schattenEight_pow_eight_of_isHermitian _
    (representedPartialTraceLeftEighthWeight_posSemidef (G := G) (ι := ι) T δ).isHermitian,
    representedPartialTraceLeftEighthWeight_pow_eight, representedScalarPartialTrace_trace]

theorem representedPartialTraceRightEighthWeight_schattenEight_pow_eight
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ) ^ 8 =
      (representedTrace (G := G) (ι := ι) ((star T * T + (δ : ℂ) • 1) ^ 2)).re := by
  rw [schattenEight_pow_eight_of_isHermitian _
    (representedPartialTraceRightEighthWeight_posSemidef (G := G) (ι := ι) T δ).isHermitian,
    representedPartialTraceRightEighthWeight_pow_eight, representedScalarPartialTrace_trace]

theorem representedTrace_add_real_smul_one_sq
    (H : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    representedTrace (G := G) (ι := ι) ((H + (δ : ℂ) • 1) ^ 2) =
      representedTrace (G := G) (ι := ι) (H ^ 2) +
        ((2 * δ : ℝ) : ℂ) * representedTrace (G := G) (ι := ι) H +
        ((δ ^ 2 : ℝ) : ℂ) * representedTrace (G := G) (ι := ι) 1 :=
  partialTraceWeight_trace_square (representedTraceLinear (G := G) (ι := ι)) H δ

theorem representedTrace_regularizedRowGram_sq_eq_col
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    representedTrace (G := G) (ι := ι) ((T * star T + (δ : ℂ) • 1) ^ 2) =
      representedTrace (G := G) (ι := ι) ((star T * T + (δ : ℂ) • 1) ^ 2) := by
  classical
  exact partialTraceWeight_trace_gram_square (representedTraceLinear (G := G) (ι := ι))
    (representedTrace_mul (G := G) (ι := ι)) T δ

theorem representedPartialTraceEighthWeight_schattenEight_eq
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ) =
      schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ) := by
  apply (pow_left_inj₀ (schattenEight_nonneg _) (schattenEight_nonneg _)
    (by decide : (8 : ℕ) ≠ 0)).mp
  rw [representedPartialTraceLeftEighthWeight_schattenEight_pow_eight,
    representedPartialTraceRightEighthWeight_schattenEight_pow_eight,
    representedTrace_regularizedRowGram_sq_eq_col]

theorem representedPartialTraceEighthWeight_normProduct_pow_four
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    (schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ) *
        schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ)) ^ 4 =
      (representedTrace (G := G) (ι := ι) ((T * star T + (δ : ℂ) • 1) ^ 2)).re := by
  rw [← representedPartialTraceEighthWeight_schattenEight_eq (G := G) (ι := ι) T δ,
    ← pow_two, ← pow_mul]
  exact representedPartialTraceLeftEighthWeight_schattenEight_pow_eight (G := G) (ι := ι) T δ

theorem representedPartialTraceEighthWeight_normProduct
    (T : matrixActionRange (G := G) (ι := ι)) (δ : ℝ) :
    schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ) *
        schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ) =
      Real.sqrt (Real.sqrt
        (representedTrace (G := G) (ι := ι) ((T * star T + (δ : ℂ) • 1) ^ 2)).re) := by
  rw [← representedPartialTraceEighthWeight_normProduct_pow_four (G := G) (ι := ι) T δ]
  have hp := mul_nonneg
    (schattenEight_nonneg (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ))
    (schattenEight_nonneg (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ))
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hp]

theorem representedPartialTraceEighthWeight_normProduct_zero
    (T : matrixActionRange (G := G) (ι := ι)) :
    schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T 0) *
        schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T 0) =
      representedTracialFourthRoot (G := G) (ι := ι) T := by
  rw [representedPartialTraceEighthWeight_normProduct,
    representedTracialFourthRoot, representedTracialFourthPower]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, pow_two]

theorem representedPartialTraceEighthWeight_normProduct_continuous
    (T : matrixActionRange (G := G) (ι := ι)) :
    Continuous (fun δ : ℝ =>
      schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ) *
        schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ)) := by
  simp_rw [representedPartialTraceEighthWeight_normProduct, representedTrace_add_real_smul_one_sq]
  fun_prop

theorem representedPartialTraceEighthWeight_normProduct_tendsto
    (T : matrixActionRange (G := G) (ι := ι)) :
    Filter.Tendsto (fun δ : ℝ =>
      schattenEight (representedPartialTraceLeftEighthWeight (G := G) (ι := ι) T δ) *
        schattenEight (representedPartialTraceRightEighthWeight (G := G) (ι := ι) T δ))
      (nhds 0) (nhds (representedTracialFourthRoot (G := G) (ι := ι) T)) := by
  simpa only [representedPartialTraceEighthWeight_normProduct_zero] using
    (representedPartialTraceEighthWeight_normProduct_continuous (G := G) (ι := ι) T).continuousAt.tendsto
      (x := 0)

end Parcet.GroupTrace
