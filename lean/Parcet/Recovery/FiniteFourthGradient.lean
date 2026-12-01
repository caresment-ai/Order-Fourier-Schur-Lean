import Parcet.Recovery.FiniteFourthOptimizationObjective
import Parcet.Analysis.PositiveFourthTangentRaw

/-!
# Actual partial-trace gradients of the fourth weight objective

The scalar gradients are computed from the actual finite partial trace over the base A.
Their trace pairings, Euler identities, positivity, and directional
derivatives are proved from the literal operator products. No critical
point equation is assumed here.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

attribute [local instance] finiteFourthObjectiveOrder finiteFourthObjectiveStarOrder
  finiteFourthObjectiveSemigroup finiteFourthObjectiveNonUnitalSemiring
  finiteFourthObjectiveMonoid finiteFourthObjectiveStarMul

/-- The actual finite matrix trace, as a continuous real linear functional. -/
def finiteFourthRealTraceCLM : Matrix (A × ι) (A × ι) ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((finiteMatrixTraceCLM (σ := A × ι)).restrictScalars ℝ)

omit [DecidableEq A] [DecidableEq ι] in
@[simp] theorem finiteFourthRealTraceCLM_apply
    (T : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourthRealTraceCLM T = (Matrix.trace T).re := rfl

omit [DecidableEq A] [DecidableEq ι] in
theorem finiteFourthRealTraceCLM_cyclic
    (T U : Matrix (A × ι) (A × ι) ℂ) :
    finiteFourthRealTraceCLM (A := A) (T * U) =
      finiteFourthRealTraceCLM (A := A) (U * T) :=
  congrArg Complex.re (Matrix.trace_mul_comm T U)

/-- The literal scalar embedding is a continuous linear map. -/
def finiteFourthScalarCLM :
    Matrix ι ι ℂ →L[ℂ] Matrix (A × ι) (A × ι) ℂ where
  toLinearMap := (scalarBlockLiftStarAlgHom (A := A) (ι := ι)).toAlgHom.toLinearMap
  cont := scalarBlockLiftStarAlgHom_continuous

@[simp] theorem finiteFourthScalarCLM_apply (C : Matrix ι ι ℂ) :
    finiteFourthScalarCLM (A := A) C = scalarBlockLift (A := A) C := rfl

omit [DecidableEq ι] in
/-- The actual partial trace converts scalar weight testing to the ordinary matrix trace. -/
theorem finiteFourth_trace_scalar_partialTrace
    (C : Matrix ι ι ℂ) (T : Matrix (A × ι) (A × ι) ℂ) :
    Matrix.trace (scalarBlockLift (A := A) C * T) =
      Matrix.trace (C * scalarPartialTrace T) :=
  scalarPartialTrace_trace_lift_mul C T

/-- The left scalar gradient divided by the common factor two. -/
def finiteFourthLeftGradient
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  scalarPartialTrace
    ((Y * scalarBlockLift (A := A) D * star Y) * scalarBlockLift (A := A) C *
      (Y * scalarBlockLift (A := A) D * star Y))

/-- The right gradient is the adjoint-swapped left gradient. -/
def finiteFourthRightGradient
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  finiteFourthLeftGradient (star Y) D C

theorem finiteFourthLeftGradient_posSemidef
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (finiteFourthLeftGradient Y C D).PosSemidef := by
  let P := Y * scalarBlockLift (A := A) D * star Y
  have hP : 0 ≤ P := conjugate_nonneg' (scalarBlockLift_posSemidef_nonneg D hD) Y
  have hp : 0 ≤ P * scalarBlockLift (A := A) C * P := by
    simpa only [hP.star_eq] using
      conjugate_nonneg (scalarBlockLift_posSemidef_nonneg C hC) P
  exact scalarPartialTrace_posSemidef (matrix_posSemidef_of_spectral_nonneg hp)

theorem finiteFourthRightGradient_posSemidef
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (finiteFourthRightGradient Y C D).PosSemidef :=
  finiteFourthLeftGradient_posSemidef (star Y) D C hD hC

omit [DecidableEq ι] in
theorem finiteFourthLeftGradient_pairing
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D H : Matrix ι ι ℂ) :
    Matrix.trace (H * finiteFourthLeftGradient Y C D) =
      Matrix.trace (scalarBlockLift (A := A) H *
        (Y * scalarBlockLift (A := A) D * star Y) * scalarBlockLift (A := A) C *
        (Y * scalarBlockLift (A := A) D * star Y)) := by
  rw [finiteFourthLeftGradient, ← finiteFourth_trace_scalar_partialTrace]
  simp only [Matrix.mul_assoc]

/-- Euler's trace identity is exact for the actual quadratic objective. -/
theorem finiteFourthLeftGradient_euler
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) :
    (Matrix.trace (C * finiteFourthLeftGradient Y C D)).re =
      finiteFourthOptimizationObjective Y C D := by
  rw [finiteFourthLeftGradient_pairing]
  simp only [finiteFourthOptimizationObjective, traceSquareProduct,
    ContinuousLinearMap.coe_coe, finiteMatrixTraceCLM_apply, pow_two, Matrix.mul_assoc]

theorem finiteFourthRightGradient_euler
    (Y : Matrix (A × ι) (A × ι) ℂ) (C D : Matrix ι ι ℂ) :
    (Matrix.trace (D * finiteFourthRightGradient Y C D)).re =
      finiteFourthOptimizationObjective Y C D := by
  change (Matrix.trace (D * finiteFourthLeftGradient (star Y) D C)).re = _
  rw [finiteFourthLeftGradient_euler, ← finiteFourthOptimizationObjective_star_swap]

/-- Every differentiable scalar weight path has the literal partial-trace derivative. -/
theorem finiteFourthOptimizationObjective_hasDerivAt_left
    (Y : Matrix (A × ι) (A × ι) ℂ) (D : Matrix ι ι ℂ)
    {f : ℝ → Matrix ι ι ℂ} {H : Matrix ι ι ℂ} {t : ℝ} (hf : HasDerivAt f H t) :
    HasDerivAt (fun s => finiteFourthOptimizationObjective Y (f s) D)
      (2 * (Matrix.trace (H * finiteFourthLeftGradient Y (f t) D)).re) t := by
  let P := Y * scalarBlockLift (A := A) D * star Y
  have hl : HasDerivAt (fun s => scalarBlockLift (A := A) (f s))
      (scalarBlockLift (A := A) H) t :=
    ((finiteFourthScalarCLM (A := A) (ι := ι)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have ht := trace_square_product_hasDerivAt
    (finiteFourthRealTraceCLM (A := A) (ι := ι))
    finiteFourthRealTraceCLM_cyclic hl P
  have he : 2 * finiteFourthRealTraceCLM (A := A) (ι := ι)
      (scalarBlockLift (A := A) H * P * scalarBlockLift (A := A) (f t) * P) =
      2 * (Matrix.trace (H * finiteFourthLeftGradient Y (f t) D)).re := by
    rw [finiteFourthRealTraceCLM_apply, finiteFourthLeftGradient_pairing]
  rw [he] at ht
  exact ht

end Parcet.Recovery
