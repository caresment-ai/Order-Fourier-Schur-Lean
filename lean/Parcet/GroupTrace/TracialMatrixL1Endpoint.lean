import Parcet.Analysis.MatrixHilbertSchmidtPairing
import Parcet.GroupTrace.RepresentedTraceDensity
import Parcet.GroupTrace.RepresentedMatrixPairingTranspose
import Parcet.GroupTrace.RepresentedScalarCompression

/-!
# The genuine matrix L1 endpoint on bounded trace densities

The input algebra carries its actual represented operator norm. The
output is the ordinary scalar matrix operator norm of the amplified
trace-density map, with the opposite convention written as a literal
transpose. At each amplification level, its uniform bounds are exactly
the bounds on rectangular Hilbert--Schmidt sandwiches in the existing
operator dual. The absolute-trace formula is a proved consequence of
that independently defined dual norm.

There is no matrix-norm identification, factorization, or interpolation
hypothesis in these endpoint statements.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance tracialMatrixL1GroupDecidable : DecidableEq G := Classical.decEq G

/-- The literal amplification of `X ↦ [τ(Yⱼᵢ X)]`, with the opposite
matrix convention explicit in the actual entries. -/
def representedL1EntryAmplification
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) : Matrix (ι × κ) (ι × κ) ℂ :=
  representedEntryPairingAmplification X (representedMatrixTranspose Y)

@[simp] theorem representedL1EntryAmplification_apply
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (u v : ι × κ) :
    representedL1EntryAmplification Y X u v =
      canonicalTrace (representedMatrix Y v.1 u.1 * representedMatrix X u.2 v.2) := by
  simp only [representedL1EntryAmplification,
    representedEntryPairingAmplification_apply, representedMatrixTranspose_matrix,
    Matrix.transpose_apply]

/-- Euclidean matrix coefficients give exactly the rectangular density
`Vᵀ Y conjugate(U)` at the amplification size. -/
theorem representedL1EntryAmplification_scalar_pairing
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ,
      star (U u.1 u.2) * representedL1EntryAmplification Y X u v * V v.1 v.2) =
      representedTrace (representedScalarSandwich V.transpose (fun i r => star (U i r)) Y * X) := by
  rw [representedL1EntryAmplification, representedEntryPairingAmplification_scalar_pairing,
    representedMatrixTranspose_transpose, representedScalarSandwich_trace_transpose]

/-- A rectangular density test is bounded by the actual amplified
operator norm and the two actual Hilbert--Schmidt norms. -/
theorem representedL1TraceSandwich_le_amplification
    (Y : matrixActionRange (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ))
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖representedTrace (representedScalarSandwich A B Y * X)‖ ≤
      ‖representedL1EntryAmplification Y X‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  have h := matrix_coefficient_opNorm_bound (representedL1EntryAmplification Y X)
    (fun i r => star (B i r)) A.transpose
  rw [representedL1EntryAmplification_scalar_pairing Y X
    (fun i r => star (B i r)) A.transpose] at h
  simp only [star_star, Matrix.transpose_transpose, frobeniusSq_entrywiseStar,
    frobeniusSq_transpose] at h
  nlinarith [h]

/-- Rectangular S2 tests control every scalar matrix coefficient, hence
the actual operator norm at this amplification level. -/
theorem representedL1EntryAmplification_bound_of_traceDensity_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
      ‖representedTraceDensityFunctional (representedScalarSandwich A B Y)‖ ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B))
    (X : matrixActionRange (G := G) (ι := κ)) :
    ‖representedL1EntryAmplification Y X‖ ≤ K * ‖X‖ := by
  apply matrix_opNorm_le_of_coefficient_bound _ _ (mul_nonneg hK (norm_nonneg X))
  intro U V
  rw [representedL1EntryAmplification_scalar_pairing]
  calc
    _ ≤ ‖representedTraceDensityFunctional
        (representedScalarSandwich V.transpose (fun i r => star (U i r)) Y)‖ * ‖X‖ :=
      (representedTraceDensityFunctional
        (representedScalarSandwich V.transpose (fun i r => star (U i r)) Y)).le_opNorm X
    _ ≤ (K * Real.sqrt (frobeniusSq V.transpose) *
        Real.sqrt (frobeniusSq (fun i r => star (U i r) : Matrix ι κ ℂ))) * ‖X‖ :=
      mul_le_mul_of_nonneg_right (h V.transpose (fun i r => star (U i r))) (norm_nonneg X)
    _ = _ := by rw [frobeniusSq_transpose, frobeniusSq_entrywiseStar]; ring

/-- Conversely, the actual norm of each density functional is determined
by its evaluations on the represented operator algebra. -/
theorem representedL1TraceDensity_tests_bound_of_amplification
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ X : matrixActionRange (G := G) (ι := κ),
      ‖representedL1EntryAmplification Y X‖ ≤ K * ‖X‖)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖representedTraceDensityFunctional (representedScalarSandwich A B Y)‖ ≤
      K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  intro X
  rw [representedTraceDensityFunctional_apply]
  calc
    _ ≤ ‖representedL1EntryAmplification Y X‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
      representedL1TraceSandwich_le_amplification Y X A B
    _ ≤ (K * ‖X‖) * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h X) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Exact endpoint equivalence at a fixed amplification level. All norms
on the left are actual represented/scalar operator norms; the norm on
the right is the actual continuous-dual norm. -/
theorem representedL1EntryAmplification_bound_iff_traceDensity_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    (∀ X : matrixActionRange (G := G) (ι := κ),
      ‖representedL1EntryAmplification Y X‖ ≤ K * ‖X‖) ↔
    (∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
      ‖representedTraceDensityFunctional (representedScalarSandwich A B Y)‖ ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) := by
  constructor
  · exact representedL1TraceDensity_tests_bound_of_amplification Y K hK
  · exact representedL1EntryAmplification_bound_of_traceDensity_tests Y K hK

/-- The absolute-trace endpoint follows from the operator-dual norming
theorem, rather than being imposed as the definition of the dual norm. -/
theorem representedL1EntryAmplification_bound_iff_absoluteTrace_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    (∀ X : matrixActionRange (G := G) (ι := κ),
      ‖representedL1EntryAmplification Y X‖ ≤ K * ‖X‖) ↔
    (∀ (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ),
      representedAbsoluteTrace (representedScalarSandwich A B Y) ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) := by
  rw [representedL1EntryAmplification_bound_iff_traceDensity_tests Y K hK]
  simp only [representedTraceDensityFunctional_norm,
    representedAbsoluteTrace, representedCfcSqrt]

omit [Fintype κ] [DecidableEq κ] in
/-- Taking all finite amplification levels preserves the exact endpoint
equivalence, including level zero. -/
theorem representedL1EntryAmplifications_bound_iff_absoluteTrace_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    (∀ k : ℕ, ∀ X : matrixActionRange (G := G) (ι := Fin k),
      ‖representedL1EntryAmplification Y X‖ ≤ K * ‖X‖) ↔
    (∀ k : ℕ, ∀ (A : Matrix (Fin k) ι ℂ) (B : Matrix ι (Fin k) ℂ),
      representedAbsoluteTrace (representedScalarSandwich A B Y) ≤
        K * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B)) := by
  exact forall_congr' (fun k =>
    representedL1EntryAmplification_bound_iff_absoluteTrace_tests (κ := Fin k) Y K hK)

end Parcet.GroupTrace
