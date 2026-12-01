import Parcet.Analysis.MatrixHilbertSchmidtPairing
import Parcet.Recovery.HilbertSchmidtEightThirdFactorization
import Parcet.GroupTrace.RepresentedMatrixPairingTranspose
import Parcet.GroupTrace.TracialSandwichMatrixAction
import Parcet.GroupTrace.RepresentedScalarCompression

/-!
# All matrix amplifications are bounded by the concrete q sandwich tests

Hilbert--Schmidt test matrices factor exactly as S8/3 times S8, with
arbitrarily close cost. The actual rectangular L4 sandwich estimate and
the bilinear q--L4 trace norm then control every amplified pairing.
The transpose in the resulting operator-space dual bound is literal.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery Filter
open scoped Matrix.L2OpNorm Topology

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem representedTrace_pairing_fourThirds_four_bound
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (Y * Z)‖ ≤
      ‖representedTracialFourThirdsInclusion Y‖ * ‖representedTracialL4Inclusion Z‖ := by
  have h := (representedTracialFourThirdsTraceMap (G := G) (ι := ι)
    (representedTracialFourThirdsInclusion Y)).le_opNorm (representedTracialL4Inclusion Z)
  simpa only [representedTracialFourThirdsTraceMap_inclusion_apply,
    representedTracialFourThirdsTraceMap_norm] using h

/-- The exact factored coefficient estimate, before removing the factorization error. -/
theorem representedTrace_factoredSandwich_bound_of_fourThirds_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ C F : Matrix ι ι ℂ,
      ‖representedTracialFourThirdsInclusion (representedScalarSandwich C F Y)‖ ≤
        K * schattenEightThird C * schattenEightThird F)
    (X : matrixActionRange (G := G) (ι := κ))
    (C F : Matrix ι ι ℂ) (D : Matrix ι κ ℂ) (E : Matrix κ ι ℂ) :
    ‖representedTrace (Y * representedScalarSandwich (C * D) (E * F) X)‖ ≤
      K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X) *
        (schattenEightThird C * schattenEight D) *
        (schattenEight E * schattenEightThird F) := by
  let W := representedScalarSandwich D E X
  have hW : ‖representedTracialL4Inclusion W‖ ≤
      representedTracialL4SandwichNorm (representedTracialL4Inclusion X) *
        schattenEight D * schattenEight E := by
    simpa only [representedTracialL4ScalarSandwich_inclusion] using
      representedTracialL4SandwichNorm_rectangular_bound
        (representedTracialL4Inclusion X) D E
  rw [← representedScalarSandwich_comp C F D E X,
    representedScalarSandwich_trace_transpose]
  calc
    _ ≤ ‖representedTracialFourThirdsInclusion (representedScalarSandwich F C Y)‖ *
        ‖representedTracialL4Inclusion W‖ := representedTrace_pairing_fourThirds_four_bound _ _
    _ ≤ (K * schattenEightThird F * schattenEightThird C) *
        (representedTracialL4SandwichNorm (representedTracialL4Inclusion X) *
          schattenEight D * schattenEight E) :=
      mul_le_mul (hq F C) hW (norm_nonneg _)
        (mul_nonneg (mul_nonneg hK (schattenEightThird_nonneg F)) (schattenEightThird_nonneg C))
    _ = _ := by ring

/-- The two factorization costs converge to the exact Hilbert--Schmidt norms. -/
theorem representedTrace_scalarSandwich_bound_of_fourThirds_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ C F : Matrix ι ι ℂ,
      ‖representedTracialFourThirdsInclusion (representedScalarSandwich C F Y)‖ ≤
        K * schattenEightThird C * schattenEightThird F)
    (X : matrixActionRange (G := G) (ι := κ))
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    ‖representedTrace (Y * representedScalarSandwich A B X)‖ ≤
      K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X) *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  let σ := representedTracialL4SandwichNorm (representedTracialL4Inclusion X)
  have hσ : 0 ≤ σ := representedTracialL4SandwichNorm_nonneg _
  have hc : Continuous (fun ε : ℝ => K * σ *
      (Real.sqrt (frobeniusSq A) + ε) * (Real.sqrt (frobeniusSq B) + ε)) :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add continuous_id)
  have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, D, hA, hcostA⟩ := exists_hilbertSchmidt_eightThird_eight_factorization A hε
  obtain ⟨E, F, hB, hcostB⟩ := exists_hilbertSchmidt_eight_eightThird_factorization B hε
  calc
    _ = ‖representedTrace (Y * representedScalarSandwich (C * D) (E * F) X)‖ := by
      rw [← hA, ← hB]
    _ ≤ K * σ * (schattenEightThird C * schattenEight D) *
        (schattenEight E * schattenEightThird F) :=
      representedTrace_factoredSandwich_bound_of_fourThirds_tests Y K hK hq X C F D E
    _ ≤ K * σ * (Real.sqrt (frobeniusSq A) + ε) *
        (Real.sqrt (frobeniusSq B) + ε) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hcostA.le (mul_nonneg hK hσ)) hcostB.le
        (mul_nonneg (schattenEight_nonneg E) (schattenEightThird_nonneg F))
        (mul_nonneg (mul_nonneg hK hσ) (add_nonneg (Real.sqrt_nonneg _) hε.le))

/-- Every finite amplification is controlled by the q tests on the literal transpose. -/
theorem representedEntryPairingAmplification_bound_of_fourThirds_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ C F : Matrix ι ι ℂ,
      ‖representedTracialFourThirdsInclusion
        (representedScalarSandwich C F (representedMatrixTranspose Y))‖ ≤
        K * schattenEightThird C * schattenEightThird F)
    (X : matrixActionRange (G := G) (ι := κ)) :
    ‖representedEntryPairingAmplification X Y‖ ≤
      K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X) := by
  apply matrix_opNorm_le_of_coefficient_bound _ _
    (mul_nonneg hK (representedTracialL4SandwichNorm_nonneg _))
  intro U V
  rw [representedEntryPairingAmplification_scalar_pairing]
  have h := representedTrace_scalarSandwich_bound_of_fourThirds_tests
    (representedMatrixTranspose Y) K hK hq X (fun i r => star (U i r)) V.transpose
  simpa only [frobeniusSq_entrywiseStar, frobeniusSq_transpose] using h

end Parcet.GroupTrace
