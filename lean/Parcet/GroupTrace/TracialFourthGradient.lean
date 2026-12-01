import Parcet.GroupTrace.TracialFourthOptimizationObjective
import Parcet.Analysis.PositiveFourthTangentRaw

/-!
# Actual partial-trace gradients of the fourth weight objective

The scalar gradients are computed from the represented partial trace.
Their trace pairings, Euler identities, positivity, and directional
derivatives are proved from the literal operator products. No critical
point equation is assumed here.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance fourthGradientOperatorRealSMul : SMul ℝ (MatrixOperator G ι) :=
  ContinuousLinearMap.instSMul
local instance fourthGradientRangeCStarAlgebra :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeNormedGroup :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeSeminormedGroup :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeRealModule :
    Module ℝ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeRealNormedSpace :
    NormedSpace ℝ (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthGradientRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance fourthGradientRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _

/-- The actual represented trace, as a continuous real linear functional. -/
def representedFourthRealTraceCLM : matrixActionRange (G := G) (ι := ι) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((representedTraceCLM (G := G) (ι := ι)).restrictScalars ℝ)

@[simp] theorem representedFourthRealTraceCLM_apply
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedFourthRealTraceCLM T = (representedTrace T).re := rfl

theorem representedFourthRealTraceCLM_cyclic
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedFourthRealTraceCLM (G := G) (T * U) =
      representedFourthRealTraceCLM (G := G) (U * T) :=
  congrArg Complex.re (representedTrace_mul T U)

/-- The literal scalar embedding is a continuous linear map. -/
def representedFourthScalarCLM :
    Matrix ι ι ℂ →L[ℂ] matrixActionRange (G := G) (ι := ι) where
  toLinearMap := (representedScalarMatrixStarAlgHom (G := G) (ι := ι)).toAlgHom.toLinearMap
  cont := representedScalarMatrixStarAlgHom_continuous

omit [DecidableEq G] in
@[simp] theorem representedFourthScalarCLM_apply (C : Matrix ι ι ℂ) :
    representedFourthScalarCLM (G := G) C = representedScalarMatrix (G := G) C := rfl

omit [DecidableEq G] in
/-- The actual partial trace converts scalar weight testing to the ordinary matrix trace. -/
theorem representedFourth_trace_scalar_partialTrace
    (C : Matrix ι ι ℂ) (T : matrixActionRange (G := G) (ι := ι)) :
    representedTrace (representedScalarMatrix (G := G) C * T) =
      Matrix.trace (C * representedScalarPartialTrace T) := by
  have he := representedScalarPartialTrace_scalar_mul_scalar C (1 : Matrix ι ι ℂ) T
  simp only [representedScalarMatrix_one, mul_one] at he
  calc
    _ = Matrix.trace (representedScalarPartialTrace (representedScalarMatrix (G := G) C * T)) :=
      (representedScalarPartialTrace_trace _).symm
    _ = _ := congrArg Matrix.trace he

/-- The left scalar gradient divided by the common factor two. -/
def representedFourthLeftGradient
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  representedScalarPartialTrace
    ((Y * representedScalarMatrix (G := G) D * star Y) * representedScalarMatrix (G := G) C *
      (Y * representedScalarMatrix (G := G) D * star Y))

/-- The right gradient is the adjoint-swapped left gradient. -/
def representedFourthRightGradient
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  representedFourthLeftGradient (star Y) D C

omit [DecidableEq G] in
theorem representedFourthLeftGradient_posSemidef
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (representedFourthLeftGradient Y C D).PosSemidef := by
  let P := Y * representedScalarMatrix (G := G) D * star Y
  have hP : 0 ≤ P := conjugate_nonneg' (representedScalarMatrix_posSemidef_nonneg D hD) Y
  have hp : 0 ≤ P * representedScalarMatrix (G := G) C * P := by
    simpa only [hP.star_eq] using
      conjugate_nonneg (representedScalarMatrix_posSemidef_nonneg C hC) P
  exact representedScalarPartialTrace_posSemidef_of_nonneg _ hp

omit [DecidableEq G] in
theorem representedFourthRightGradient_posSemidef
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (representedFourthRightGradient Y C D).PosSemidef :=
  representedFourthLeftGradient_posSemidef (star Y) D C hD hC

omit [DecidableEq G] in
theorem representedFourthLeftGradient_pairing
    (Y : matrixActionRange (G := G) (ι := ι)) (C D H : Matrix ι ι ℂ) :
    Matrix.trace (H * representedFourthLeftGradient Y C D) =
      representedTrace (representedScalarMatrix (G := G) H *
        (Y * representedScalarMatrix (G := G) D * star Y) * representedScalarMatrix (G := G) C *
        (Y * representedScalarMatrix (G := G) D * star Y)) := by
  rw [representedFourthLeftGradient, ← representedFourth_trace_scalar_partialTrace]
  simp only [mul_assoc]

/-- Euler's trace identity is exact for the actual quadratic objective. -/
theorem representedFourthLeftGradient_euler
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) :
    (Matrix.trace (C * representedFourthLeftGradient Y C D)).re =
      representedFourthOptimizationObjective Y C D := by
  rw [representedFourthLeftGradient_pairing]
  simp only [representedFourthOptimizationObjective, traceSquareProduct,
    ContinuousLinearMap.coe_coe, representedTraceCLM_apply, pow_two, mul_assoc]

theorem representedFourthRightGradient_euler
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) :
    (Matrix.trace (D * representedFourthRightGradient Y C D)).re =
      representedFourthOptimizationObjective Y C D := by
  change (Matrix.trace (D * representedFourthLeftGradient (star Y) D C)).re = _
  rw [representedFourthLeftGradient_euler, ← representedFourthOptimizationObjective_star_swap]

/-- Every differentiable scalar weight path has the literal partial-trace derivative. -/
theorem representedFourthOptimizationObjective_hasDerivAt_left
    (Y : matrixActionRange (G := G) (ι := ι)) (D : Matrix ι ι ℂ)
    {f : ℝ → Matrix ι ι ℂ} {H : Matrix ι ι ℂ} {t : ℝ} (hf : HasDerivAt f H t) :
    HasDerivAt (fun s => representedFourthOptimizationObjective Y (f s) D)
      (2 * (Matrix.trace (H * representedFourthLeftGradient Y (f t) D)).re) t := by
  let P := Y * representedScalarMatrix (G := G) D * star Y
  have hl : HasDerivAt (fun s => representedScalarMatrix (G := G) (f s))
      (representedScalarMatrix (G := G) H) t :=
    ((representedFourthScalarCLM (G := G) (ι := ι)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have ht := trace_square_product_hasDerivAt
    (representedFourthRealTraceCLM (G := G) (ι := ι))
    representedFourthRealTraceCLM_cyclic hl P
  have he : 2 * representedFourthRealTraceCLM (G := G) (ι := ι)
      (representedScalarMatrix (G := G) H * P * representedScalarMatrix (G := G) (f t) * P) =
      2 * (Matrix.trace (H * representedFourthLeftGradient Y (f t) D)).re := by
    rw [representedFourthRealTraceCLM_apply, representedFourthLeftGradient_pairing]
  rw [he] at ht
  exact ht

end Parcet.GroupTrace
