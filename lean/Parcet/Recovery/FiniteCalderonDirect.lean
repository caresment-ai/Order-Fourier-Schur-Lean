import Parcet.Analysis.CalderonFourthTraceBound
import Parcet.Analysis.PositiveWeightHilbertBoundary
import Parcet.Recovery.ScalarPartialTraceAnalytic
import Parcet.Recovery.SchattenSandwichPositiveTests

/-!
# The finite direct Calderón comparison from the actual endpoint tests

For matrices over a finite base, scalar weights act only on the matrix
level. Their actual block lifts and exponentials give the S8 weighted
fourth-root estimate for every genuine Calderón family. Positive weights
and the independent quotient infimum then give the sandwich norm bound.
The endpoint data and its S2 estimate are explicit; a concrete cb-L1
endpoint can therefore instantiate this theorem without any proposed
canonical norm equality as a premise.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

local instance finiteCalderonDirectSpectralOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder _
local instance finiteCalderonDirectStarOrderedRing {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing _

variable {A ι E₁ : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

local instance finiteCalderonDirectFamilyNormedGroup
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁) :
    NormedAddCommGroup (CalderonFamily j) := calderonFamilyGroup j
local instance finiteCalderonDirectFamilySeminormedGroup
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁) :
    SeminormedAddCommGroup (CalderonFamily j) :=
  (finiteCalderonDirectFamilyNormedGroup j).toSeminormedAddCommGroup
local instance finiteCalderonDirectFamilyNorm
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁) :
    Norm (CalderonFamily j) := (finiteCalderonDirectFamilyNormedGroup j).toNorm

/-- The Hilbert--Schmidt endpoint gives the exact S8 fourth-power boundary cost. -/
theorem finiteCalderon_right_bound_of_endpoint
    (B : E₁ →L[ℂ] Matrix (A × ι) (A × ι) ℂ →L[ℂ] ℂ)
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : Matrix (A × ι) (A × ι) ℂ),
      ‖B y (scalarBlockSandwich R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef)
    (z : ℂ) (hz : z.re = 1) (y : E₁) (Q : Matrix (A × ι) (A × ι) ℂ) :
    ‖B y (scaledExpFamily (scalarBlockLift (CFC.log b)) 4 z * Q *
        scaledExpFamily (scalarBlockLift (CFC.log a)) 4 z)‖ ≤
      (schattenEight a ^ 4 * schattenEight b ^ 4) * ‖y‖ * ‖Q‖ := by
  have h := hendpoint y (scaledExpFamily (CFC.log a) 4 z) (scaledExpFamily (CFC.log b) 4 z) Q
  rw [positiveMatrix_scaledExp_hilbertSchmidt ha z hz,
    positiveMatrix_scaledExp_hilbertSchmidt hb z hz] at h
  rw [scaledExpFamily_scalarBlockLift, scaledExpFamily_scalarBlockLift,
    ← scalarBlockSandwich_eq_lift_mul]
  exact h.trans_eq (congrArg (fun r : ℝ => r * ‖Q‖)
    (mul_rotate ‖y‖ (schattenEight a ^ 4) (schattenEight b ^ 4)))

/-- The generic analytic bound on the actual finite matrix algebra and usual trace. -/
theorem finiteCalderon_schattenFour_bound
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (B : E₁ →L[ℂ] Matrix (A × ι) (A × ι) ℂ →L[ℂ] ℂ)
    (hcore : ∀ X Y : Matrix (A × ι) (A × ι) ℂ, B (j X) Y = Matrix.trace (X * Y))
    (La Lb : Matrix (A × ι) (A × ι) ℂ)
    (ha : IsSelfAdjoint La) (hb : IsSelfAdjoint Lb) (C : ℝ) (hC : 0 ≤ C)
    (hright : ∀ z : ℂ, z.re = 1 → ∀ (y : E₁) (Q : Matrix (A × ι) (A × ι) ℂ),
      ‖B y (scaledExpFamily Lb 4 z * Q * scaledExpFamily La 4 z)‖ ≤ C * ‖y‖ * ‖Q‖)
    (f : CalderonFamily j) (X : Matrix (A × ι) (A × ι) ℂ)
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X) :
    schattenFour (NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb) ≤
      C ^ (1 / 4 : ℝ) * ‖f‖ := by
  have h := calderonFamily_weighted_fourth_root_bound
    (finiteMatrixTraceCLM (σ := A × ι)).toLinearMap
    finiteMatrixTraceCLM_positive finiteMatrixTraceCLM_cauchy_schwarz
    Matrix.trace_mul_comm j B hcore La Lb ha hb C hC hright f X hf
  simpa only [ContinuousLinearMap.coe_coe, pow_two, finiteMatrixTraceCLM_fourth_root] using h

/-- Every positive scalar sandwich of a family value has the exact S8 cost. -/
theorem finiteCalderon_weighted_bound_of_endpoint
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (B : E₁ →L[ℂ] Matrix (A × ι) (A × ι) ℂ →L[ℂ] ℂ)
    (hcore : ∀ X Y : Matrix (A × ι) (A × ι) ℂ, B (j X) Y = Matrix.trace (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : Matrix (A × ι) (A × ι) ℂ),
      ‖B y (scalarBlockSandwich R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (f : CalderonFamily j) (X : Matrix (A × ι) (A × ι) ℂ)
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X)
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef) :
    schattenFour (scalarBlockSandwich a b X) ≤ ‖f‖ * schattenEight a * schattenEight b := by
  have hC : 0 ≤ schattenEight a ^ 4 * schattenEight b ^ 4 :=
    mul_nonneg (pow_nonneg (schattenEight_nonneg a) 4) (pow_nonneg (schattenEight_nonneg b) 4)
  have h := finiteCalderon_schattenFour_bound j B hcore
    (scalarBlockLift (CFC.log a)) (scalarBlockLift (CFC.log b))
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint a))
    (scalarBlockLift_isSelfAdjoint (finiteMatrixLog_selfAdjoint b))
    (schattenEight a ^ 4 * schattenEight b ^ 4) hC
    (fun z hz y Q => finiteCalderon_right_bound_of_endpoint B hendpoint a b ha hb z hz y Q)
    f X hf
  rw [scalarBlockLift_exp, scalarBlockLift_exp, positiveMatrix_exp_log ha,
    positiveMatrix_exp_log hb, ← scalarBlockSandwich_eq_lift_mul,
    fourth_power_product_quarter_rpow _ _ (schattenEight_nonneg a) (schattenEight_nonneg b)] at h
  exact h.trans_eq (mul_rotate ‖f‖ (schattenEight a) (schattenEight b)).symm

/-- The finite sandwich norm is bounded by every genuine endpoint-valued family. -/
theorem finiteCalderon_sandwich_le_family_of_endpoint
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (B : E₁ →L[ℂ] Matrix (A × ι) (A × ι) ℂ →L[ℂ] ℂ)
    (hcore : ∀ X Y : Matrix (A × ι) (A × ι) ℂ, B (j X) Y = Matrix.trace (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : Matrix (A × ι) (A × ι) ℂ),
      ‖B y (scalarBlockSandwich R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (f : CalderonFamily j) (X : Matrix (A × ι) (A × ι) ℂ)
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X) :
    schattenFourSandwichNorm X ≤ ‖f‖ := by
  apply schattenFourSandwichNorm_le_of_posDef X ‖f‖ (norm_nonneg f)
  intro a b ha hb
  exact finiteCalderon_weighted_bound_of_endpoint j B hcore hendpoint f X hf a b ha hb

/-- Taking the actual quotient infimum gives the finite direct comparison. -/
theorem finiteCalderon_sandwich_le_core_of_endpoint
    (j : Matrix (A × ι) (A × ι) ℂ →L[ℂ] E₁)
    (B : E₁ →L[ℂ] Matrix (A × ι) (A × ι) ℂ →L[ℂ] ℂ)
    (hcore : ∀ X Y : Matrix (A × ι) (A × ι) ℂ, B (j X) Y = Matrix.trace (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : Matrix (A × ι) (A × ι) ℂ),
      ‖B y (scalarBlockSandwich R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm X ≤ ‖calderonCore j (1 / 4 : ℂ) X‖ := by
  apply calderonCore_lower_bound_of_all_families j (1 / 4 : ℂ) X
  intro f hf
  exact finiteCalderon_sandwich_le_family_of_endpoint j B hcore hendpoint f X hf

end Parcet.Recovery
