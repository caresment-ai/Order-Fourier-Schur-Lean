import Parcet.Analysis.CalderonFourthTraceBound
import Parcet.Analysis.PositiveWeightHilbertBoundary
import Parcet.GroupTrace.RepresentedRelativeTraceEndpoint
import Parcet.GroupTrace.TracialSandwichPositiveTests

/-!
# The direct represented sandwich estimate from the actual endpoint tests

This adapter has explicit continuous endpoint data. Rectangular S2
pairing bounds on that endpoint yield the direct estimate for every
admissible family, then for the independent quotient norm. The concrete
completed cb-L1 endpoint is instantiated separately.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {G ι E₁ : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

local instance calderonDirectOperatorRealSMul : SMul ℝ (MatrixOperator G ι) :=
  ContinuousLinearMap.instSMul
local instance calderonDirectRangeCStarAlgebra :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance calderonDirectRangeNormedRing :
    NormedRing (matrixActionRange (G := G) (ι := ι)) :=
  (calderonDirectRangeCStarAlgebra (G := G) (ι := ι)).toNormedRing
local instance calderonDirectRangeNormedGroup :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) :=
  { (calderonDirectRangeCStarAlgebra (G := G) (ι := ι)).toNormedRing with }
local instance calderonDirectRangeSeminormedGroup :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := ι)) :=
  (calderonDirectRangeNormedGroup (G := G) (ι := ι)).toSeminormedAddCommGroup
local instance calderonDirectRangeNorm :
    Norm (matrixActionRange (G := G) (ι := ι)) :=
  (calderonDirectRangeNormedGroup (G := G) (ι := ι)).toNorm
local instance calderonDirectRangeComplexNormedAlgebra :
    NormedAlgebra ℂ (matrixActionRange (G := G) (ι := ι)) :=
  (calderonDirectRangeCStarAlgebra (G := G) (ι := ι)).toNormedAlgebra
local instance calderonDirectRangeComplexModule :
    Module ℂ (matrixActionRange (G := G) (ι := ι)) :=
  (calderonDirectRangeComplexNormedAlgebra (G := G) (ι := ι)).toAlgebra.toModule
local instance calderonDirectRangeComplexNormedSpace :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := ι)) :=
  NormedAlgebra.toNormedSpace (matrixActionRange (G := G) (ι := ι))
local instance calderonDirectDualNormedGroup :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) := inferInstance
local instance calderonDirectDualSeminormedGroup :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) :=
  (calderonDirectDualNormedGroup (G := G) (ι := ι)).toSeminormedAddCommGroup
local instance calderonDirectDualComplexNormedSpace :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) := inferInstance
local instance calderonDirectRangeSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance calderonDirectRangeNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance calderonDirectRangeMonoid :
    Monoid (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance calderonDirectRangeStarMul :
    StarMul (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance calderonDirectRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrder _
local instance calderonDirectRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) := CStarAlgebra.spectralOrderedRing _
local instance calderonDirectRangeOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) := StarOrderedRing.toIsOrderedAddMonoid

local instance calderonDirectL4NormedGroup :
    NormedAddCommGroup (representedTracialL4Completion (G := G) (ι := ι)) := inferInstance
local instance calderonDirectL4SeminormedGroup :
    SeminormedAddCommGroup (representedTracialL4Completion (G := G) (ι := ι)) :=
  (calderonDirectL4NormedGroup (G := G) (ι := ι)).toSeminormedAddCommGroup
local instance calderonDirectL4Norm :
    Norm (representedTracialL4Completion (G := G) (ι := ι)) :=
  (calderonDirectL4NormedGroup (G := G) (ι := ι)).toNorm
local instance calderonDirectL4ComplexModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) := inferInstance
local instance calderonDirectL4ComplexNormedSpace :
    NormedSpace ℂ (representedTracialL4Completion (G := G) (ι := ι)) := inferInstance

local instance calderonDirectFamilyNormedGroup
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁) :
    NormedAddCommGroup (CalderonFamily j) := calderonFamilyGroup j
local instance calderonDirectFamilySeminormedGroup
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁) :
    SeminormedAddCommGroup (CalderonFamily j) :=
  (calderonDirectFamilyNormedGroup j).toSeminormedAddCommGroup
local instance calderonDirectFamilyNorm
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁) :
    Norm (CalderonFamily j) := (calderonDirectFamilyNormedGroup j).toNorm

omit [DecidableEq G] in
private theorem representedCalderon_exp_log_scalar
    (a : Matrix ι ι ℂ) (ha : a.PosDef) :
    NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log a)) =
      representedScalarMatrix (G := G) a := by
  rw [← representedScalarMatrix_exp, positiveMatrix_exp_log ha]

private theorem representedCalderon_sandwich_inclusion_norm
    (a b : Matrix ι ι ℂ) (X : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL4ScalarSandwich (G := G) a b
      (representedTracialL4Inclusion (G := G) (ι := ι) X)‖ =
      representedTracialFourthRoot (G := G) (ι := ι)
        (representedScalarMatrix (G := G) a * X * representedScalarMatrix (G := G) b) := by
  rw [representedTracialL4ScalarSandwich_inclusion, representedTracialL4Inclusion_norm,
    representedScalarSandwich_eq_mul]

omit [DecidableEq G] in
theorem representedCalderon_right_bound_of_endpoint
    (B : E₁ →L[ℂ] matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (representedScalarSandwich (G := G) R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef)
    (z : ℂ) (hz : z.re = 1) (y : E₁) (Q : matrixActionRange (G := G) (ι := ι)) :
    ‖B y (scaledExpFamily (representedScalarMatrix (G := G) (CFC.log b)) 4 z * Q *
        scaledExpFamily (representedScalarMatrix (G := G) (CFC.log a)) 4 z)‖ ≤
      (schattenEight a ^ 4 * schattenEight b ^ 4) * ‖y‖ * ‖Q‖ := by
  have h := hendpoint y (scaledExpFamily (CFC.log a) 4 z) (scaledExpFamily (CFC.log b) 4 z) Q
  rw [positiveMatrix_scaledExp_hilbertSchmidt ha z hz,
    positiveMatrix_scaledExp_hilbertSchmidt hb z hz] at h
  rw [representedScalarMatrix_scaledExpFamily (G := G) (CFC.log b) 4 z,
    representedScalarMatrix_scaledExpFamily (G := G) (CFC.log a) 4 z,
    ← representedScalarSandwich_eq_mul (G := G)]
  exact h.trans_eq (congrArg (fun r : ℝ => r * ‖Q‖)
    (mul_rotate ‖y‖ (schattenEight a ^ 4) (schattenEight b ^ 4)))

private theorem representedCalderon_fourthRoot_eq
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot (G := G) (ι := ι) T =
      Real.sqrt (Real.sqrt ((representedTraceCLM (G := G) (ι := ι))
        ((T * star T) ^ 2)).re) := by
  rw [representedTracialFourthRoot, representedTracialFourthPower, pow_two,
    representedTraceCLM_apply]

/-- The generic fourth-moment closure on the actual represented algebra. -/
theorem representedCalderon_fourth_root_bound
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (B : E₁ →L[ℂ] matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
    (hcore : ∀ X Y : matrixActionRange (G := G) (ι := ι),
      B (j X) Y = representedTrace (G := G) (ι := ι) (X * Y))
    (La Lb : matrixActionRange (G := G) (ι := ι))
    (ha : IsSelfAdjoint La) (hb : IsSelfAdjoint Lb) (C : ℝ) (hC : 0 ≤ C)
    (hright : ∀ z : ℂ, z.re = 1 → ∀ (y : E₁)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (scaledExpFamily Lb 4 z * Q * scaledExpFamily La 4 z)‖ ≤ C * ‖y‖ * ‖Q‖)
    (f : CalderonFamily j) (X : matrixActionRange (G := G) (ι := ι))
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X) :
    representedTracialFourthRoot (G := G) (ι := ι)
      (NormedSpace.exp ℂ La * X * NormedSpace.exp ℂ Lb) ≤ C ^ (1 / 4 : ℝ) * ‖f‖ := by
  rw [representedCalderon_fourthRoot_eq]
  exact calderonFamily_weighted_fourth_root_bound
    (A := matrixActionRange (G := G) (ι := ι)) (E₁ := E₁)
    (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι))
    (representedTraceCLM_cauchy_schwarz (G := G) (ι := ι))
    (fun U V => representedTrace_mul (G := G) (ι := ι) U V) j B hcore La Lb ha hb
    C hC hright f X hf

/-- The logarithmic scalar weights satisfy the exact fourth-moment family bound. -/
theorem representedCalderon_weighted_log_bound_of_endpoint
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (B : E₁ →L[ℂ] matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
    (hcore : ∀ X Y : matrixActionRange (G := G) (ι := ι), B (j X) Y = representedTrace (G := G) (ι := ι) (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (representedScalarSandwich (G := G) R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (f : CalderonFamily j) (X : matrixActionRange (G := G) (ι := ι))
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X)
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef) :
    representedTracialFourthRoot (G := G) (ι := ι)
      (NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log a)) * X *
        NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log b))) ≤
      (schattenEight a ^ 4 * schattenEight b ^ 4) ^ (1 / 4 : ℝ) * ‖f‖ := by
  let La := representedScalarMatrix (G := G) (CFC.log a)
  let Lb := representedScalarMatrix (G := G) (CFC.log b)
  let C := schattenEight a ^ 4 * schattenEight b ^ 4
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (schattenEight_nonneg a) 4)
    (pow_nonneg (schattenEight_nonneg b) 4)
  have hright : ∀ z : ℂ, z.re = 1 → ∀ (y : E₁)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (scaledExpFamily Lb 4 z * Q * scaledExpFamily La 4 z)‖ ≤ C * ‖y‖ * ‖Q‖ := by
    intro z hz y Q
    exact representedCalderon_right_bound_of_endpoint (G := G) (ι := ι)
      B hendpoint a b ha hb z hz y Q
  have h := representedCalderon_fourth_root_bound (G := G) (ι := ι) j B hcore La Lb
    (representedScalarMatrix_selfAdjoint (G := G) (CFC.log a) (finiteMatrixLog_selfAdjoint a))
    (representedScalarMatrix_selfAdjoint (G := G) (CFC.log b) (finiteMatrixLog_selfAdjoint b))
    C hC hright f X hf
  exact h

/-- Conversion of the logarithmic core bound to the completed S8 sandwich bound. -/
private theorem representedCalderon_weighted_bound_transfer
    (X : matrixActionRange (G := G) (ι := ι))
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef) (D : ℝ)
    (h : representedTracialFourthRoot (G := G) (ι := ι)
      (NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log a)) * X *
        NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log b))) ≤
      (schattenEight a ^ 4 * schattenEight b ^ 4) ^ (1 / 4 : ℝ) * D) :
    ‖representedTracialL4ScalarSandwich (G := G) a b
      (representedTracialL4Inclusion (G := G) (ι := ι) X)‖ ≤
      D * schattenEight a * schattenEight b := by
  calc
    ‖representedTracialL4ScalarSandwich (G := G) a b
        (representedTracialL4Inclusion (G := G) (ι := ι) X)‖ =
        representedTracialFourthRoot (G := G) (ι := ι)
          (representedScalarMatrix (G := G) a * X * representedScalarMatrix (G := G) b) :=
      representedCalderon_sandwich_inclusion_norm a b X
    _ = representedTracialFourthRoot (G := G) (ι := ι)
        (NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log a)) * X *
          NormedSpace.exp ℂ (representedScalarMatrix (G := G) (CFC.log b))) := by
      rw [representedCalderon_exp_log_scalar (G := G) a ha,
        representedCalderon_exp_log_scalar (G := G) b hb]
    _ ≤ (schattenEight a ^ 4 * schattenEight b ^ 4) ^ (1 / 4 : ℝ) * D := h
    _ = D * schattenEight a * schattenEight b := by
      rw [fourth_power_product_quarter_rpow _ _ (schattenEight_nonneg a) (schattenEight_nonneg b)]
      exact (mul_rotate D (schattenEight a) (schattenEight b)).symm

/-- Exact S8 weighted bound for every genuine family, under explicit S2 endpoint tests. -/
theorem representedCalderon_weighted_bound_of_endpoint
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (B : E₁ →L[ℂ] matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
    (hcore : ∀ X Y : matrixActionRange (G := G) (ι := ι), B (j X) Y = representedTrace (G := G) (ι := ι) (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (representedScalarSandwich (G := G) R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (f : CalderonFamily j) (X : matrixActionRange (G := G) (ι := ι))
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X)
    (a b : Matrix ι ι ℂ) (ha : a.PosDef) (hb : b.PosDef) :
    ‖representedTracialL4ScalarSandwich (G := G) a b (representedTracialL4Inclusion (G := G) (ι := ι) X)‖ ≤
      ‖f‖ * schattenEight a * schattenEight b := by
  exact representedCalderon_weighted_bound_transfer X a b ha hb ‖f‖
    (representedCalderon_weighted_log_bound_of_endpoint (G := G) (ι := ι)
      j B hcore hendpoint f X hf a b ha hb)

/-- Positive scalar tests extend the bound to the actual completed sandwich norm. -/
theorem representedCalderon_sandwich_le_family_of_endpoint
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (B : E₁ →L[ℂ] matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
    (hcore : ∀ X Y : matrixActionRange (G := G) (ι := ι), B (j X) Y = representedTrace (G := G) (ι := ι) (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (representedScalarSandwich (G := G) R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (f : CalderonFamily j) (X : matrixActionRange (G := G) (ι := ι))
    (hf : calderonEvaluation j (1 / 4 : ℂ) f = j X) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) (representedTracialL4Inclusion (G := G) (ι := ι) X) ≤ ‖f‖ := by
  apply representedTracialL4SandwichNorm_le_of_posDef (representedTracialL4Inclusion (G := G) (ι := ι) X) ‖f‖
    (norm_nonneg f)
  intro a b ha hb
  exact representedCalderon_weighted_bound_of_endpoint j B hcore hendpoint f X hf a b ha hb

/-- The lower bound holds for the independent interpolation quotient norm. -/
theorem representedCalderon_sandwich_le_core_of_endpoint
    (j : matrixActionRange (G := G) (ι := ι) →L[ℂ] E₁)
    (B : E₁ →L[ℂ] matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
    (hcore : ∀ X Y : matrixActionRange (G := G) (ι := ι), B (j X) Y = representedTrace (G := G) (ι := ι) (X * Y))
    (hendpoint : ∀ (y : E₁) (L R : Matrix ι ι ℂ)
      (Q : matrixActionRange (G := G) (ι := ι)),
      ‖B y (representedScalarSandwich (G := G) R L Q)‖ ≤
        ‖y‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) * ‖Q‖)
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) (representedTracialL4Inclusion (G := G) (ι := ι) X) ≤
      ‖calderonCore j (1 / 4 : ℂ) X‖ := by
  apply calderonCore_lower_bound_of_all_families j (1 / 4 : ℂ) X
  intro f hf
  exact representedCalderon_sandwich_le_family_of_endpoint j B hcore hendpoint f X hf

end Parcet.GroupTrace
