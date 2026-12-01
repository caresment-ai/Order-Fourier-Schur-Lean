import Parcet.Recovery.FiniteL1MatrixPairing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The exact finite rectangular S2 endpoint criterion -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators Matrix.L2OpNorm

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The actual amplification is linear in its operator argument. -/
def finiteL1AmplificationLinear (Y : Matrix (A × ι) (A × ι) ℂ) :
    Matrix (A × κ) (A × κ) ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun := finiteL1EntryAmplification Y
  map_add' X Z := by
    apply Matrix.ext
    intro u v
    simp only [finiteL1EntryAmplification_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    apply Matrix.ext
    intro u v
    simp only [finiteL1EntryAmplification_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply, mul_left_comm]

def finiteL1Amplification (Y : Matrix (A × ι) (A × ι) ℂ) :
    Matrix (A × κ) (A × κ) ℂ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  LinearMap.toContinuousLinearMap (finiteL1AmplificationLinear Y)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem finiteL1Amplification_apply
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ) :
    finiteL1Amplification Y X = finiteL1EntryAmplification Y X := rfl

/-- Rectangular S2 tests control every scalar matrix coefficient, hence
the actual operator norm at this amplification level. -/
theorem finiteL1EntryAmplification_bound_of_traceDensity_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
      ‖finiteTraceDensityFunctional (scalarBlockSandwich A B Y)‖ ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B))
    (X : Matrix (A × κ) (A × κ) ℂ) :
    ‖finiteL1EntryAmplification Y X‖ ≤ K * ‖X‖ := by
  apply matrix_opNorm_le_of_coefficient_bound _ _ (mul_nonneg hK (norm_nonneg X))
  intro U V
  rw [finiteL1EntryAmplification_scalar_pairing]
  calc
    _ ≤ ‖finiteTraceDensityFunctional
        (scalarBlockSandwich V.transpose (fun i r => star (U i r)) Y)‖ * ‖X‖ :=
      (finiteTraceDensityFunctional
        (scalarBlockSandwich V.transpose (fun i r => star (U i r)) Y)).le_opNorm X
    _ ≤ (K * Real.sqrt (frobeniusSq V.transpose) *
        Real.sqrt (frobeniusSq (fun i r => star (U i r) : Matrix ι κ ℂ))) * ‖X‖ :=
      mul_le_mul_of_nonneg_right (h V.transpose (fun i r => star (U i r))) (norm_nonneg X)
    _ = _ := by rw [frobeniusSq_transpose, frobeniusSq_entrywiseStar]; ring

/-- Conversely, the actual norm of each density functional is determined
by its evaluations on the represented operator algebra. -/
theorem finiteL1TraceDensity_tests_bound_of_amplification
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ X : Matrix (A × κ) (A × κ) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤ K * ‖X‖)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖finiteTraceDensityFunctional (scalarBlockSandwich A B Y)‖ ≤
      K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  intro X
  rw [finiteTraceDensityFunctional_apply]
  calc
    _ ≤ ‖finiteL1EntryAmplification Y X‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
      finiteL1TraceSandwich_le_amplification Y X A B
    _ ≤ (K * ‖X‖) * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h X) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Exact endpoint equivalence at a fixed amplification level. All norms
on the left are actual represented/scalar operator norms; the norm on
the right is the actual continuous-dual norm. -/
theorem finiteL1EntryAmplification_bound_iff_traceDensity_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K) :
    (∀ X : Matrix (A × κ) (A × κ) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤ K * ‖X‖) ↔
    (∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
      ‖finiteTraceDensityFunctional (scalarBlockSandwich A B Y)‖ ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) := by
  constructor
  · exact finiteL1TraceDensity_tests_bound_of_amplification Y K hK
  · exact finiteL1EntryAmplification_bound_of_traceDensity_tests Y K hK


/-- The actual continuous amplification norm is characterized by the rectangular S2 tests. -/
theorem finiteL1Amplification_norm_le_iff_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K) :
    ‖finiteL1Amplification (κ := κ) Y‖ ≤ K ↔
      ∀ (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ),
        ‖finiteTraceDensityFunctional (scalarBlockSandwich L R Y)‖ ≤
          K * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) := by
  constructor
  · intro h
    apply finiteL1TraceDensity_tests_bound_of_amplification Y K hK
    intro X
    exact ((finiteL1Amplification (κ := κ) Y).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg X))
  · intro h
    exact ContinuousLinearMap.opNorm_le_bound _ hK
      (finiteL1EntryAmplification_bound_of_traceDensity_tests Y K hK h)

end Parcet.Recovery
