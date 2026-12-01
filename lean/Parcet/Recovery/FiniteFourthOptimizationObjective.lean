import Parcet.Analysis.TraceQuadraticObjective
import Parcet.Analysis.PositiveFourthOptimizer
import Parcet.Recovery.ScalarPartialTraceAnalytic
import Parcet.Recovery.FiniteTraceDensity

/-!
# The actual finite fourth-moment objective with amplification-only weights

The base index is `A`; the optimizing scalar matrices act only in `ι`.
The ordinary trace on `A × ι` is unnormalized. The generic compact
optimization therefore supplies positive definite weights at every
nonempty amplification level, including an empty base algebra.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

local instance finiteFourthObjectiveOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance finiteFourthObjectiveStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

local instance finiteFourthObjectiveSemigroup {n : Type*} [Fintype n] [DecidableEq n] :
    Semigroup (Matrix n n ℂ) := inferInstance
local instance finiteFourthObjectiveNonUnitalSemiring {n : Type*} [Fintype n] [DecidableEq n] :
    NonUnitalSemiring (Matrix n n ℂ) := inferInstance
local instance finiteFourthObjectiveMonoid {n : Type*} [Fintype n] [DecidableEq n] :
    Monoid (Matrix n n ℂ) := inferInstance
local instance finiteFourthObjectiveStarMul {n : Type*} [Fintype n] [DecidableEq n] :
    StarMul (Matrix n n ℂ) := inferInstance

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

/-- Actual positivity of the scalar amplification on the finite base. -/
theorem scalarBlockLift_posSemidef_nonneg (C : Matrix ι ι ℂ) (hC : C.PosSemidef) :
    0 ≤ scalarBlockLift (A := A) C := by
  have hs : star (scalarBlockLift (A := A) hC.sqrt) = scalarBlockLift (A := A) hC.sqrt := by
    rw [Matrix.star_eq_conjTranspose, scalarBlockLift_conjTranspose,
      hC.posSemidef_sqrt.isHermitian.eq]
  have he : scalarBlockLift (A := A) C =
      star (scalarBlockLift (A := A) hC.sqrt) * scalarBlockLift (A := A) hC.sqrt := by
    rw [hs, ← scalarBlockLift_mul, hC.sqrt_mul_self]
  rw [he]
  exact star_mul_self_nonneg _

/-- The genuine fourth trace polynomial with weights only on `ι`. -/
def finiteFourthOptimizationObjective (Y : Matrix (A × ι) (A × ι) ℂ)
    (C D : Matrix ι ι ℂ) : ℝ :=
  traceSquareProduct (finiteMatrixTraceCLM (σ := A × ι)).toLinearMap
    (scalarBlockLift (A := A) C) (Y * scalarBlockLift (A := A) D * star Y)

theorem finiteFourthOptimizationObjective_eq (Y : Matrix (A × ι) (A × ι) ℂ)
    (C D : Matrix ι ι ℂ) :
    finiteFourthOptimizationObjective Y C D =
      (Matrix.trace ((star Y * scalarBlockLift (A := A) C * Y * scalarBlockLift (A := A) D) ^ 2)).re := by
  change (Matrix.trace ((scalarBlockLift (A := A) C *
    (Y * scalarBlockLift (A := A) D * star Y)) ^ 2)).re = _
  rw [pow_two, pow_two]
  have ht := Matrix.trace_mul_comm
    (scalarBlockLift (A := A) C * Y * scalarBlockLift (A := A) D * star Y *
      scalarBlockLift (A := A) C * Y * scalarBlockLift (A := A) D) (star Y)
  simpa only [Matrix.mul_assoc] using congrArg Complex.re ht

theorem finiteFourthOptimizationObjective_star_swap (Y : Matrix (A × ι) (A × ι) ℂ)
    (C D : Matrix ι ι ℂ) :
    finiteFourthOptimizationObjective Y C D = finiteFourthOptimizationObjective (star Y) D C := by
  rw [finiteFourthOptimizationObjective_eq]
  simpa only [finiteFourthOptimizationObjective, traceSquareProduct,
    ContinuousLinearMap.coe_coe, finiteMatrixTraceCLM_apply, star_star] using
    traceSquareProduct_swap (finiteMatrixTraceCLM (σ := A × ι)).toLinearMap
      Matrix.trace_mul_comm (star Y * scalarBlockLift (A := A) C * Y) (scalarBlockLift (A := A) D)

theorem finiteFourthOptimizationObjective_nonneg (Y : Matrix (A × ι) (A × ι) ℂ)
    (C D : Matrix ι ι ℂ) (hC : C.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ finiteFourthOptimizationObjective Y C D :=
  traceSquareProduct_nonneg (finiteMatrixTraceCLM (σ := A × ι)).toLinearMap
    finiteMatrixTraceCLM_positive Matrix.trace_mul_comm _ _
    (scalarBlockLift_posSemidef_nonneg C hC)
    (conjugate_nonneg' (scalarBlockLift_posSemidef_nonneg D hD) Y)

theorem finiteFourthOptimizationObjective_add_left_le (Y : Matrix (A × ι) (A × ι) ℂ)
    (C D P : Matrix ι ι ℂ) (hC : C.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) :
    finiteFourthOptimizationObjective Y C D ≤ finiteFourthOptimizationObjective Y (C + P) D := by
  simp only [finiteFourthOptimizationObjective, scalarBlockLift_add]
  exact traceSquareProduct_mono_add_left (finiteMatrixTraceCLM (σ := A × ι)).toLinearMap
    finiteMatrixTraceCLM_positive Matrix.trace_mul_comm _ _ _
    (scalarBlockLift_posSemidef_nonneg C hC)
    (conjugate_nonneg' (scalarBlockLift_posSemidef_nonneg D hD) Y)
    (scalarBlockLift_posSemidef_nonneg P hP)

theorem finiteFourthOptimizationObjective_add_right_le (Y : Matrix (A × ι) (A × ι) ℂ)
    (C D P : Matrix ι ι ℂ) (hC : C.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) :
    finiteFourthOptimizationObjective Y C D ≤ finiteFourthOptimizationObjective Y C (D + P) := by
  rw [finiteFourthOptimizationObjective_star_swap Y C D,
    finiteFourthOptimizationObjective_star_swap Y C (D + P)]
  exact finiteFourthOptimizationObjective_add_left_le (star Y) D C P hD hC hP

theorem finiteFourthOptimizationObjective_real_smul_left (Y : Matrix (A × ι) (A × ι) ℂ)
    (r : ℝ) (C D : Matrix ι ι ℂ) :
    finiteFourthOptimizationObjective Y ((r : ℂ) • C) D =
      r ^ 2 * finiteFourthOptimizationObjective Y C D := by
  simp only [finiteFourthOptimizationObjective, scalarBlockLift_smul,
    traceSquareProduct_real_smul_left]

theorem finiteFourthOptimizationObjective_real_smul_right (Y : Matrix (A × ι) (A × ι) ℂ)
    (r : ℝ) (C D : Matrix ι ι ℂ) :
    finiteFourthOptimizationObjective Y C ((r : ℂ) • D) =
      r ^ 2 * finiteFourthOptimizationObjective Y C D := by
  simp only [finiteFourthOptimizationObjective, scalarBlockLift_smul,
    mul_smul_comm, smul_mul_assoc, traceSquareProduct_real_smul_right]

theorem finiteFourthOptimizationObjective_continuous (Y : Matrix (A × ι) (A × ι) ℂ) :
    Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ =>
      finiteFourthOptimizationObjective Y p.1 p.2) := by
  have hlift : Continuous (scalarBlockLift (A := A) (ι := ι) (κ := ι)) :=
    scalarBlockLiftStarAlgHom_continuous
  exact Complex.continuous_re.comp ((finiteMatrixTraceCLM (σ := A × ι)).continuous.comp
    (((hlift.comp continuous_fst).mul
      ((continuous_const.mul (hlift.comp continuous_snd)).mul continuous_const)).pow 2))

/-- Positive definite actual maximizing weights, independently of any
interpolation-norm identity or factorization assumption. -/
theorem exists_finiteFourth_regularized_max [Nonempty ι]
    (Y : Matrix (A × ι) (A × ι) ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C ∈ positiveFourthSphere ι, ∃ D ∈ positiveFourthSphere ι,
      C.PosDef ∧ D.PosDef ∧
      ∀ C' ∈ positiveFourthSphere ι, ∀ D' ∈ positiveFourthSphere ι,
        finiteFourthOptimizationObjective Y C' D' + ε * (Matrix.trace C').re * (Matrix.trace D').re ≤
          finiteFourthOptimizationObjective Y C D + ε * (Matrix.trace C).re * (Matrix.trace D).re :=
  exists_posDef_fourth_regularized_max (finiteFourthOptimizationObjective Y)
    (finiteFourthOptimizationObjective_continuous Y)
    (fun r _ C D _ _ => finiteFourthOptimizationObjective_real_smul_left Y r C D)
    (fun r _ C D _ _ => finiteFourthOptimizationObjective_real_smul_right Y r C D)
    (finiteFourthOptimizationObjective_add_left_le Y)
    (finiteFourthOptimizationObjective_add_right_le Y) ε hε

end Parcet.Recovery
