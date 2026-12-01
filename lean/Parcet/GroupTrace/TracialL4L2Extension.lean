import Parcet.GroupTrace.TracialL4Completion
import Parcet.GroupTrace.TracialL4L2Comparison
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-!
# A continuous map from the tracial L4 completion to the tracial L2 completion

Combine the existing fourth-norm completion with the fixed-matrix-level
L4-to-L2 estimate. The coefficient map on the copied L4 core is bounded,
so it extends uniquely to the Banach completion with values in the closed
tracial Hilbert subspace. On bounded represented operators it agrees with
the existing L2 inclusion.

The continuity constant is the square root of the L2 norm of the unit;
its fourth power is the unnormalized trace mass. No nonempty-index
assumption or division by that constant is used. This file does not assert
injectivity of the completed map, an independent canonical Lp identification,
or a canonical cb-norm identification.
-/

noncomputable section
namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance tracialL4L2ExtensionCompleteSpace :
    CompleteSpace (representedTracialL2Completion (G := G) (ι := ι)) :=
  representedTracialL2Completion_completeSpace (G := G) (ι := ι)

/-- The fixed-level continuity constant, retaining the original trace normalization. -/
def representedTracialL4ToL2Constant : ℝ :=
  Real.sqrt ‖representedCoefficientHilbert
    (1 : matrixActionRange (G := G) (ι := ι))‖

omit [DecidableEq G] in
theorem representedTracialL4ToL2Constant_nonneg :
    0 ≤ representedTracialL4ToL2Constant (G := G) (ι := ι) :=
  Real.sqrt_nonneg _

theorem representedTracialL4ToL2Constant_fourth :
    representedTracialL4ToL2Constant (G := G) (ι := ι) ^ 4 =
      (representedTrace (1 : matrixActionRange (G := G) (ι := ι))).re :=
  representedL2_unit_constant_fourth (G := G) (ι := ι)

/-- The normed L4 copy includes isometrically into its own Banach completion. -/
def representedTracialL4CoreToCompletion :
    representedTracialL4Core G ι →ₗᵢ[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  UniformSpace.Completion.toComplₗᵢ

theorem representedTracialL4CoreToCompletion_dense :
    DenseRange (representedTracialL4CoreToCompletion (G := G) (ι := ι)) :=
  representedTracialL4Core_dense (G := G) (ι := ι)

/-- Coefficients on the tracial L4 copy, with values in the closed trace L2 range. -/
def representedTracialL4ToL2Linear :
    representedTracialL4Core G ι →ₗ[ℂ]
      representedTracialL2Completion (G := G) (ι := ι) :=
  ((representedCoefficientHilbertLinear (G := G) (ι := ι)).codRestrict
    (representedTracialL2Completion (G := G) (ι := ι))
    (fun T => representedCoefficientHilbert_mem_completion T)).comp
      (WithLp.linearEquiv 4 ℂ (matrixActionRange (G := G) (ι := ι))).toLinearMap

theorem representedTracialL4ToL2Linear_bound (X : representedTracialL4Core G ι) :
    ‖representedTracialL4ToL2Linear (G := G) (ι := ι) X‖ ≤
      representedTracialL4ToL2Constant (G := G) (ι := ι) * ‖X‖ := by
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X
  change ‖representedCoefficientHilbert T‖ ≤
    representedTracialL4ToL2Constant (G := G) (ι := ι) * representedTracialFourthRoot T
  calc
    ‖representedCoefficientHilbert T‖ ≤ representedTracialFourthRoot T *
        representedTracialL4ToL2Constant (G := G) (ι := ι) :=
      representedL2_le_fourthRoot_mul_unit T
    _ = representedTracialL4ToL2Constant (G := G) (ι := ι) *
        representedTracialFourthRoot T := mul_comm _ _

/-- The coefficient map is bounded for the fourth norm on the copied core. -/
def representedTracialL4ToL2Core :
    representedTracialL4Core G ι →L[ℂ]
      representedTracialL2Completion (G := G) (ι := ι) :=
  (representedTracialL4ToL2Linear (G := G) (ι := ι)).mkContinuous
    (representedTracialL4ToL2Constant (G := G) (ι := ι))
    (representedTracialL4ToL2Linear_bound (G := G) (ι := ι))

theorem representedTracialL4ToL2Core_opNorm_le :
    ‖representedTracialL4ToL2Core (G := G) (ι := ι)‖ ≤
      representedTracialL4ToL2Constant (G := G) (ι := ι) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (representedTracialL4ToL2Constant_nonneg (G := G) (ι := ι))
  exact representedTracialL4ToL2Linear_bound (G := G) (ι := ι)

/-- The continuous coefficient map between the two completed trace-norm spaces. -/
def representedTracialL4ToL2 :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialL2Completion (G := G) (ι := ι) :=
  (representedTracialL4ToL2Core (G := G) (ι := ι)).extend
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

theorem representedTracialL4ToL2_core (X : representedTracialL4Core G ι) :
    representedTracialL4ToL2 (G := G) (ι := ι)
        (representedTracialL4CoreToCompletion (G := G) (ι := ι) X) =
      representedTracialL4ToL2Core (G := G) (ι := ι) X :=
  ContinuousLinearMap.extend_eq
    (representedTracialL4ToL2Core (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing X

/-- The completed map agrees with the actual coefficient-vector inclusion on operators. -/
theorem representedTracialL4ToL2_inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4ToL2 (G := G) (ι := ι) (representedTracialL4Inclusion T) =
      representedTracialL2Inclusion T :=
  representedTracialL4ToL2_core (G := G) (ι := ι)
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))).symm T)

theorem representedTracialL4ToL2_opNorm_le :
    ‖representedTracialL4ToL2 (G := G) (ι := ι)‖ ≤
      representedTracialL4ToL2Constant (G := G) (ι := ι) := by
  have hext := ContinuousLinearMap.opNorm_extend_le
    (representedTracialL4ToL2Core (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (N := 1) (fun X => by
      rw [NNReal.coe_one, one_mul]
      exact ((representedTracialL4CoreToCompletion (G := G) (ι := ι)).norm_map X).symm.le)
  have hnorm : ‖representedTracialL4ToL2 (G := G) (ι := ι)‖ ≤
      ‖representedTracialL4ToL2Core (G := G) (ι := ι)‖ := by
    simpa only [NNReal.coe_one, one_mul, representedTracialL4ToL2] using hext
  exact hnorm.trans (representedTracialL4ToL2Core_opNorm_le (G := G) (ι := ι))

theorem representedTracialL4ToL2_bound
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖representedTracialL4ToL2 (G := G) (ι := ι) x‖ ≤
      representedTracialL4ToL2Constant (G := G) (ι := ι) * ‖x‖ := by
  exact ((representedTracialL4ToL2 (G := G) (ι := ι)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right
      (representedTracialL4ToL2_opNorm_le (G := G) (ι := ι)) (norm_nonneg x))

/-- Continuous linear maps agreeing on the bounded algebra give the same extension. -/
theorem representedTracialL4ToL2_unique
    (A : representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialL2Completion (G := G) (ι := ι))
    (hA : ∀ T : matrixActionRange (G := G) (ι := ι),
      A (representedTracialL4Inclusion T) = representedTracialL2Inclusion T) :
    A = representedTracialL4ToL2 (G := G) (ι := ι) := by
  apply DFunLike.coe_injective
  apply (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι)).equalizer
    A.continuous (representedTracialL4ToL2 (G := G) (ι := ι)).continuous
  funext X
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X
  exact (hA T).trans (representedTracialL4ToL2_inclusion (G := G) (ι := ι) T).symm

end Parcet.GroupTrace
