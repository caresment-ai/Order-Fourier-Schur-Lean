import Parcet.GroupTrace.TracialL4L2Extension
import Parcet.GroupTrace.ConcreteCutInterpolation
import Parcet.Recovery.SchattenFourSpace
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-!
# Extending the concrete cut to the tracial L4 completion

The fourth-moment estimate for the actual represented cut gives a bounded
linear map from the tracial L4 core into the finite Schatten-four space.
Completeness of that target extends the map uniquely to the L4 completion.
The extension agrees with the original cut on bounded represented operators
and retains the constant `sqrt 2 * sqrt (sqrt (N + 1))` at every finite
matrix level, including the empty index.

The source and target use their own fourth-root norms. This does not assert
a canonical operator-space identification, a cb-norm identification, or the
remaining Fourier-multiplier comparison in D025.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α]
variable [Fintype ι] [DecidableEq ι]

local instance representedFreeCutL4TargetComplete (N : ℕ) :
    CompleteSpace
      (SchattenFourSpace (FreeWordBall α N × ι) (FreeWordBall α N × ι)) :=
  schattenFourSpace_complete

/-- The radius-dependent extraction constant, independent of matrix size. -/
def representedFreeCutL4Constant (N : ℕ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ))

theorem representedFreeCutL4Constant_nonneg (N : ℕ) :
    0 ≤ representedFreeCutL4Constant N :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The original linear cut transported to the two fourth-norm carriers. -/
def representedFreeCutL4Linear (N : ℕ) :
    representedTracialL4Core (FreeGroup α) ι →ₗ[ℂ]
      SchattenFourSpace (FreeWordBall α N × ι) (FreeWordBall α N × ι) :=
  (schattenFourSpaceLinearEquiv
    (ι := FreeWordBall α N × ι) (κ := FreeWordBall α N × ι)).symm.toLinearMap.comp
      ((representedFreeCutMap (α := α) (ι := ι) N).toLinearMap.comp
        (WithLp.linearEquiv 4 ℂ
          (matrixActionRange (G := FreeGroup α) (ι := ι))).toLinearMap)

theorem representedFreeCutL4Linear_apply (N : ℕ)
    (X : representedTracialL4Core (FreeGroup α) ι) :
    representedFreeCutL4Linear (α := α) (ι := ι) N X =
      (schattenFourSpaceLinearEquiv
        (ι := FreeWordBall α N × ι) (κ := FreeWordBall α N × ι)).symm
        (freeRegularCut N (representedMatrix
          ((WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) X))) := rfl

theorem representedFreeCutL4Linear_bound (N : ℕ)
    (X : representedTracialL4Core (FreeGroup α) ι) :
    ‖representedFreeCutL4Linear (α := α) (ι := ι) N X‖ ≤
      representedFreeCutL4Constant N * ‖X‖ := by
  let T := (WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) X
  calc
    ‖representedFreeCutL4Linear (α := α) (ι := ι) N X‖ =
        schattenFour (freeRegularCut N (representedMatrix T)) :=
      schattenFourSpace_ofMatrix_norm _
    _ ≤ representedFreeCutL4Constant N * representedTracialFourthRoot T :=
      represented_freeCut_schattenFour_bound N T
    _ = representedFreeCutL4Constant N * ‖X‖ :=
      congrArg (fun r : ℝ => representedFreeCutL4Constant N * r)
        (representedTracialL4Core_norm (G := FreeGroup α) (ι := ι) X).symm

/-- The cut is bounded for the tracial fourth norm on its dense core. -/
def representedFreeCutL4Core (N : ℕ) :
    representedTracialL4Core (FreeGroup α) ι →L[ℂ]
      SchattenFourSpace (FreeWordBall α N × ι) (FreeWordBall α N × ι) :=
  (representedFreeCutL4Linear (α := α) (ι := ι) N).mkContinuous
    (representedFreeCutL4Constant N)
    (representedFreeCutL4Linear_bound (α := α) (ι := ι) N)

theorem representedFreeCutL4Core_opNorm_le (N : ℕ) :
    ‖representedFreeCutL4Core (α := α) (ι := ι) N‖ ≤
      representedFreeCutL4Constant N := by
  apply ContinuousLinearMap.opNorm_le_bound _ (representedFreeCutL4Constant_nonneg N)
  exact representedFreeCutL4Linear_bound (α := α) (ι := ι) N

/-- The concrete extraction on the complete tracial L4 space. -/
def representedFreeCutL4 (N : ℕ) :
    representedTracialL4Completion (G := FreeGroup α) (ι := ι) →L[ℂ]
      SchattenFourSpace (FreeWordBall α N × ι) (FreeWordBall α N × ι) :=
  (representedFreeCutL4Core (α := α) (ι := ι) N).extend
    (representedTracialL4CoreToCompletion
      (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (representedTracialL4CoreToCompletion
      (G := FreeGroup α) (ι := ι)).isometry.isUniformInducing

theorem representedFreeCutL4_core (N : ℕ)
    (X : representedTracialL4Core (FreeGroup α) ι) :
    representedFreeCutL4 (α := α) (ι := ι) N
        (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι) X) =
      representedFreeCutL4Core (α := α) (ι := ι) N X :=
  ContinuousLinearMap.extend_eq
    (representedFreeCutL4Core (α := α) (ι := ι) N)
    (representedTracialL4CoreToCompletion
      (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (representedTracialL4CoreToCompletion
      (G := FreeGroup α) (ι := ι)).isometry.isUniformInducing X

/-- On represented operators the extension extracts the original Fourier cut. -/
theorem representedFreeCutL4_inclusion (N : ℕ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedFreeCutL4 (α := α) (ι := ι) N (representedTracialL4Inclusion T) =
      (schattenFourSpaceLinearEquiv
        (ι := FreeWordBall α N × ι) (κ := FreeWordBall α N × ι)).symm
        (freeRegularCut N (representedMatrix T)) :=
  representedFreeCutL4_core (α := α) (ι := ι) N
    ((WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))).symm T)

theorem representedFreeCutL4_opNorm_le (N : ℕ) :
    ‖representedFreeCutL4 (α := α) (ι := ι) N‖ ≤
      representedFreeCutL4Constant N := by
  have hext := ContinuousLinearMap.opNorm_extend_le
    (representedFreeCutL4Core (α := α) (ι := ι) N)
    (representedTracialL4CoreToCompletion
      (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (N := 1) (fun X => by
      rw [NNReal.coe_one, one_mul]
      exact ((representedTracialL4CoreToCompletion
        (G := FreeGroup α) (ι := ι)).norm_map X).symm.le)
  have hnorm : ‖representedFreeCutL4 (α := α) (ι := ι) N‖ ≤
      ‖representedFreeCutL4Core (α := α) (ι := ι) N‖ := by
    simpa only [NNReal.coe_one, one_mul, representedFreeCutL4] using hext
  exact hnorm.trans (representedFreeCutL4Core_opNorm_le (α := α) (ι := ι) N)

theorem representedFreeCutL4_bound (N : ℕ)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    ‖representedFreeCutL4 (α := α) (ι := ι) N x‖ ≤
      representedFreeCutL4Constant N * ‖x‖ := by
  exact ((representedFreeCutL4 (α := α) (ι := ι) N).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right
      (representedFreeCutL4_opNorm_le (α := α) (ι := ι) N) (norm_nonneg x))

/-- Agreement on bounded represented operators uniquely determines the extension. -/
theorem representedFreeCutL4_unique (N : ℕ)
    (A : representedTracialL4Completion (G := FreeGroup α) (ι := ι) →L[ℂ]
      SchattenFourSpace (FreeWordBall α N × ι) (FreeWordBall α N × ι))
    (hA : ∀ T : matrixActionRange (G := FreeGroup α) (ι := ι),
      A (representedTracialL4Inclusion T) =
        (schattenFourSpaceLinearEquiv
          (ι := FreeWordBall α N × ι) (κ := FreeWordBall α N × ι)).symm
          (freeRegularCut N (representedMatrix T))) :
    A = representedFreeCutL4 (α := α) (ι := ι) N := by
  apply DFunLike.coe_injective
  apply (representedTracialL4CoreToCompletion_dense
    (G := FreeGroup α) (ι := ι)).equalizer
    A.continuous (representedFreeCutL4 (α := α) (ι := ι) N).continuous
  funext X
  let T := (WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) X
  exact (hA T).trans (representedFreeCutL4_inclusion (α := α) (ι := ι) N T).symm

end Parcet.GroupTrace
