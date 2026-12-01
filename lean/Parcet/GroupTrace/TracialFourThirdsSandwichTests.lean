import Parcet.Analysis.WeightedBilinearTestNorm
import Parcet.Recovery.SchattenEightThirdOperatorComparison
import Parcet.GroupTrace.TracialFourThirdsScalarSandwich
import Parcet.GroupTrace.TracialL4SandwichNorm

/-!
# The literal S8/3 sandwich supremum on completed tracial L4/3

Both scalar tests use the proved CFC eight-thirds weights. The output is
the norm of the actual completed q scalar action. Boundedness, arbitrary
weighted-test control, and the supremum characterization are proved from
homogeneity and the scalar ideal estimate. No operator-space dual norm
is substituted in this definition.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

local instance fourThirdSandwichTestsCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore G ι)).toModule
local instance fourThirdSandwichTestsCompletionMulAction :
    MulAction ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (fourThirdSandwichTestsCompletionModule (G := G) (ι := ι)).toDistribMulAction.toMulAction
local instance fourThirdSandwichTestsCompletionSMulComm :
    SMulCommClass ℂ ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) where
  smul_comm c d x := by rw [smul_smul, smul_smul, mul_comm c d]

/-- The bounded q inclusion is algebraically linear. -/
def representedTracialFourThirdsInclusionLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  (representedTracialFourThirdsCoreToCompletion (G := G) (ι := ι)).toLinearMap.comp
    (WithLp.linearEquiv (4 / 3) ℂ (matrixActionRange (G := G) (ι := ι))).symm.toLinearMap

@[simp] theorem representedTracialFourThirdsInclusion_add
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsInclusion (Y + Z) =
      representedTracialFourThirdsInclusion Y + representedTracialFourThirdsInclusion Z :=
  (representedTracialFourThirdsInclusionLinear (G := G) (ι := ι)).map_add Y Z

@[simp] theorem representedTracialFourThirdsInclusion_smul
    (c : ℂ) (Y : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsInclusion (c • Y) = c • representedTracialFourThirdsInclusion Y :=
  (representedTracialFourThirdsInclusionLinear (G := G) (ι := ι)).map_smul c Y

@[simp] theorem representedTracialFourThirdsInclusion_zero :
    representedTracialFourThirdsInclusion (0 : matrixActionRange (G := G) (ι := ι)) = 0 :=
  (representedTracialFourThirdsInclusionLinear (G := G) (ι := ι)).map_zero

theorem representedTracialFourThirdsScalarSandwich_add_left
    (A C B : Matrix ι ι ℂ) :
    representedTracialFourThirdsScalarSandwich (G := G) (A + C) B =
      representedTracialFourThirdsScalarSandwich (G := G) A B +
        representedTracialFourThirdsScalarSandwich (G := G) C B := by
  apply representedTracialFourThirds_continuousLinearMap_ext
  intro Y
  simp only [ContinuousLinearMap.add_apply, representedTracialFourThirdsScalarSandwich_inclusion,
    representedScalarSandwich_add_left, representedTracialFourThirdsInclusion_add]

theorem representedTracialFourThirdsScalarSandwich_add_right
    (A B D : Matrix ι ι ℂ) :
    representedTracialFourThirdsScalarSandwich (G := G) A (B + D) =
      representedTracialFourThirdsScalarSandwich (G := G) A B +
        representedTracialFourThirdsScalarSandwich (G := G) A D := by
  apply representedTracialFourThirds_continuousLinearMap_ext
  intro Y
  simp only [ContinuousLinearMap.add_apply, representedTracialFourThirdsScalarSandwich_inclusion,
    representedScalarSandwich_add_right, representedTracialFourThirdsInclusion_add]

theorem representedTracialFourThirdsScalarSandwich_smul_left
    (c : ℂ) (A B : Matrix ι ι ℂ)
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsScalarSandwich (G := G) (c • A) B y =
      c • representedTracialFourThirdsScalarSandwich (G := G) A B y := by
  apply isClosed_property (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (representedTracialFourThirdsScalarSandwich (G := G) (c • A) B).continuous
      ((representedTracialFourThirdsScalarSandwich (G := G) A B).continuous.const_smul c)) ?_ y
  intro T
  let Y := (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) T
  change representedTracialFourThirdsScalarSandwich (G := G) (c • A) B
      (representedTracialFourThirdsInclusion Y) =
    c • representedTracialFourThirdsScalarSandwich (G := G) A B (representedTracialFourThirdsInclusion Y)
  simp only [representedTracialFourThirdsScalarSandwich_inclusion,
    representedScalarSandwich_smul_left, representedTracialFourThirdsInclusion_smul]

theorem representedTracialFourThirdsScalarSandwich_smul_right
    (c : ℂ) (A B : Matrix ι ι ℂ)
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsScalarSandwich (G := G) A (c • B) y =
      c • representedTracialFourThirdsScalarSandwich (G := G) A B y := by
  apply isClosed_property (representedTracialFourThirdsCoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (representedTracialFourThirdsScalarSandwich (G := G) A (c • B)).continuous
      ((representedTracialFourThirdsScalarSandwich (G := G) A B).continuous.const_smul c)) ?_ y
  intro T
  let Y := (WithLp.equiv (4 / 3) (matrixActionRange (G := G) (ι := ι))) T
  change representedTracialFourThirdsScalarSandwich (G := G) A (c • B)
      (representedTracialFourThirdsInclusion Y) =
    c • representedTracialFourThirdsScalarSandwich (G := G) A B (representedTracialFourThirdsInclusion Y)
  simp only [representedTracialFourThirdsScalarSandwich_inclusion,
    representedScalarSandwich_smul_right, representedTracialFourThirdsInclusion_smul]

theorem representedTracialFourThirdsScalarSandwich_one :
    representedTracialFourThirdsScalarSandwich (G := G) (1 : Matrix ι ι ℂ) 1 =
      ContinuousLinearMap.id ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) := by
  apply representedTracialFourThirds_continuousLinearMap_ext
  intro Y
  simp only [representedTracialFourThirdsScalarSandwich_inclusion, representedScalarSandwich_one,
    ContinuousLinearMap.id_apply]

/-- The literal completed scalar sandwich as a two-variable test function. -/
def representedTracialFourThirdsSandwichTest
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι))
    (A B : Matrix ι ι ℂ) : representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  representedTracialFourThirdsScalarSandwich (G := G) A B y

theorem representedTracialFourThirdsSandwichTest_zero_left
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (B : Matrix ι ι ℂ) :
    representedTracialFourThirdsSandwichTest y 0 B = 0 := by
  simpa only [zero_smul] using
    representedTracialFourThirdsScalarSandwich_smul_left (0 : ℂ) (0 : Matrix ι ι ℂ) B y

theorem representedTracialFourThirdsSandwichTest_zero_right
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (A : Matrix ι ι ℂ) :
    representedTracialFourThirdsSandwichTest y A 0 = 0 := by
  simpa only [zero_smul] using
    representedTracialFourThirdsScalarSandwich_smul_right (0 : ℂ) A (0 : Matrix ι ι ℂ) y

theorem representedTracialFourThirdsSandwichTest_bound
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (A B : Matrix ι ι ℂ) :
    ‖representedTracialFourThirdsSandwichTest y A B‖ ≤
      ‖y‖ * schattenEightThird A * schattenEightThird B := by
  calc
    _ ≤ (‖A‖ * ‖B‖) * ‖y‖ := representedTracialFourThirdsScalarSandwich_bound (G := G) A B y
    _ ≤ (schattenEightThird A * schattenEightThird B) * ‖y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (matrix_opNorm_le_schattenEightThird A)
          (matrix_opNorm_le_schattenEightThird B) (norm_nonneg B) (schattenEightThird_nonneg A))
        (norm_nonneg y)
    _ = _ := by ring

/-- The literal supremum over true S8/3 unit weights, on the actual q completion. -/
def representedTracialFourThirdsSandwichNorm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) : ℝ :=
  weightedBilinearTestNorm schattenEightThird schattenEightThird
    (representedTracialFourThirdsSandwichTest y)

theorem representedTracialFourThirdsSandwichTests_bddAbove
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    BddAbove (weightedBilinearTestValues schattenEightThird schattenEightThird
      (representedTracialFourThirdsSandwichTest y)) :=
  weightedBilinearTestValues_bddAbove _ _ _ schattenEightThird_nonneg ‖y‖ (norm_nonneg y)
    (representedTracialFourThirdsSandwichTest_bound y)

theorem representedTracialFourThirdsSandwichNorm_nonneg
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    0 ≤ representedTracialFourThirdsSandwichNorm y :=
  weightedBilinearTestNorm_nonneg _ _ _ schattenEightThird_zero schattenEightThird_zero
    (representedTracialFourThirdsSandwichTest_zero_left y 0)
    (representedTracialFourThirdsSandwichTests_bddAbove y)

/-- Control of every actual weighted q test by the literal supremum. -/
theorem representedTracialFourThirdsSandwichNorm_bound
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (A B : Matrix ι ι ℂ) :
    ‖representedTracialFourThirdsScalarSandwich (G := G) A B y‖ ≤
      representedTracialFourThirdsSandwichNorm y * schattenEightThird A * schattenEightThird B :=
  weightedBilinearTestNorm_bound _ _ _ schattenEightThird_nonneg schattenEightThird_nonneg
    schattenEightThird_eq_zero_iff schattenEightThird_eq_zero_iff
    schattenEightThird_smul schattenEightThird_smul
    (representedTracialFourThirdsSandwichTest_zero_left y)
    (representedTracialFourThirdsSandwichTest_zero_right y)
    (fun c A B => representedTracialFourThirdsScalarSandwich_smul_left c A B y)
    (fun c A B => representedTracialFourThirdsScalarSandwich_smul_right c A B y)
    (representedTracialFourThirdsSandwichTests_bddAbove y) A B

/-- The supremum is bounded by any nonnegative constant controlling its actual weighted tests. -/
theorem representedTracialFourThirdsSandwichNorm_le
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ A B : Matrix ι ι ℂ, ‖representedTracialFourThirdsScalarSandwich (G := G) A B y‖ ≤
      K * schattenEightThird A * schattenEightThird B) :
    representedTracialFourThirdsSandwichNorm y ≤ K := by
  apply weightedBilinearTestNorm_le _ _ _ schattenEightThird_zero schattenEightThird_zero
    (representedTracialFourThirdsSandwichTest_zero_left y 0)
  intro A B hA hB
  calc
    _ ≤ K * schattenEightThird A * schattenEightThird B := h A B
    _ ≤ K * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hA hK) hB
      (schattenEightThird_nonneg B) (by simpa only [mul_one] using hK)
    _ = K := by ring

/-- The literal q sandwich supremum is finite and bounded by the q norm. -/
theorem representedTracialFourThirdsSandwichNorm_le_norm
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsSandwichNorm y ≤ ‖y‖ :=
  representedTracialFourThirdsSandwichNorm_le y ‖y‖ (norm_nonneg y)
    (representedTracialFourThirdsSandwichTest_bound y)

end Parcet.GroupTrace
