import Parcet.Recovery.FiniteL1MatrixPairing
import Parcet.Recovery.HilbertSchmidtEightThirdFactorization
import Parcet.Recovery.SchattenSandwichMatrixAction

/-!
# All matrix amplifications are bounded by the concrete q sandwich tests

Hilbert--Schmidt test matrices factor exactly as S8/3 times S8, with
arbitrarily close cost. The actual rectangular L4 sandwich estimate and
the bilinear q--L4 trace norm then control every amplified pairing.
The amplification has the opposite trace indices already explicit in
`finiteL1EntryAmplification`; the tests therefore use the density itself.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace Filter
open scoped Matrix.L2OpNorm Topology

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem finiteTrace_pairing_fourThirds_four_bound
    (Y Z : Matrix (A × ι) (A × ι) ℂ) :
    ‖Matrix.trace (Y * Z)‖ ≤
      schattenFourThird Y * schattenFour Z := by
  exact matrix_trace_mul_le_fourThird_four Y Z

omit [DecidableEq κ] in
/-- The exact factored coefficient estimate, before removing the factorization error. -/
theorem finiteTrace_factoredSandwich_bound_of_fourThirds_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ C F : Matrix ι ι ℂ,
      schattenFourThird (scalarBlockSandwich C F Y) ≤
        K * schattenEightThird C * schattenEightThird F)
    (X : Matrix (A × κ) (A × κ) ℂ)
    (C F : Matrix ι ι ℂ) (D : Matrix ι κ ℂ) (E : Matrix κ ι ℂ) :
    ‖Matrix.trace (Y * scalarBlockSandwich (C * D) (E * F) X)‖ ≤
      K * schattenFourSandwichNorm X *
        (schattenEightThird C * schattenEight D) *
        (schattenEight E * schattenEightThird F) := by
  let W := scalarBlockSandwich D E X
  have hW : schattenFour W ≤
      schattenFourSandwichNorm X * schattenEight D * schattenEight E :=
    schattenFourSandwichNorm_rectangular_bound X D E
  rw [← scalarBlockSandwich_comp C F D E X,
    ← scalarBlockSandwich_trace_transpose F C Y (scalarBlockSandwich D E X)]
  calc
    _ ≤ schattenFourThird (scalarBlockSandwich F C Y) *
        schattenFour W := finiteTrace_pairing_fourThirds_four_bound _ _
    _ ≤ (K * schattenEightThird F * schattenEightThird C) *
        (schattenFourSandwichNorm X *
          schattenEight D * schattenEight E) :=
      mul_le_mul (hq F C) hW (schattenFour_nonneg _)
        (mul_nonneg (mul_nonneg hK (schattenEightThird_nonneg F)) (schattenEightThird_nonneg C))
    _ = _ := by ring

omit [DecidableEq κ] in
/-- The two factorization costs converge to the exact Hilbert--Schmidt norms. -/
theorem finiteTrace_scalarSandwich_bound_of_fourThirds_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ C F : Matrix ι ι ℂ,
      schattenFourThird (scalarBlockSandwich C F Y) ≤
        K * schattenEightThird C * schattenEightThird F)
    (X : Matrix (A × κ) (A × κ) ℂ)
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    ‖Matrix.trace (Y * scalarBlockSandwich A B X)‖ ≤
      K * schattenFourSandwichNorm X *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  let σ := schattenFourSandwichNorm X
  have hσ : 0 ≤ σ := schattenFourSandwichNorm_nonneg _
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
    _ = ‖Matrix.trace (Y * scalarBlockSandwich (C * D) (E * F) X)‖ := by
      rw [← hA, ← hB]
    _ ≤ K * σ * (schattenEightThird C * schattenEight D) *
        (schattenEight E * schattenEightThird F) :=
      finiteTrace_factoredSandwich_bound_of_fourThirds_tests Y K hK hq X C F D E
    _ ≤ K * σ * (Real.sqrt (frobeniusSq A) + ε) *
        (Real.sqrt (frobeniusSq B) + ε) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hcostA.le (mul_nonneg hK hσ)) hcostB.le
        (mul_nonneg (schattenEight_nonneg E) (schattenEightThird_nonneg F))
        (mul_nonneg (mul_nonneg hK hσ) (add_nonneg (Real.sqrt_nonneg _) hε.le))

/-- Every opposite trace amplification is controlled by the q tests on its density. -/
theorem finiteEntryPairingAmplification_bound_of_fourThirds_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ C F : Matrix ι ι ℂ,
      schattenFourThird (scalarBlockSandwich C F Y) ≤
        K * schattenEightThird C * schattenEightThird F)
    (X : Matrix (A × κ) (A × κ) ℂ) :
    ‖finiteL1EntryAmplification Y X‖ ≤
      K * schattenFourSandwichNorm X := by
  apply matrix_opNorm_le_of_coefficient_bound _ _
    (mul_nonneg hK (schattenFourSandwichNorm_nonneg _))
  intro U V
  rw [finiteL1EntryAmplification_scalar_pairing, scalarBlockSandwich_trace_transpose]
  have h := finiteTrace_scalarSandwich_bound_of_fourThirds_tests
    Y K hK hq X (fun i r => star (U i r)) V.transpose
  simpa only [frobeniusSq_entrywiseStar, frobeniusSq_transpose] using h

end Parcet.Recovery
