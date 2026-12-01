import Parcet.Recovery.FiniteFullDualMatrixUpperBound
import Parcet.Recovery.SchattenFourMarginalFactorization

/-!
# The same-size amplification norms every concrete q sandwich test

The actual tracial S4 factorization and scalar S8/3--S8 Holder estimate
bound every q trace functional from a single amplification of the entry
pairing. Together with the converse estimate, this proves equivalence of
the two explicit uniform-bound predicates, without an operator-space
identification as an extra hypothesis.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace Filter
open scoped Matrix.L2OpNorm Topology

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The reverse direction of the literal coefficient adapter, with actual norms. -/
theorem finiteTrace_scalarSandwich_le_pairingAmplification
    (X : Matrix (A × κ) (A × κ) ℂ)
    (Y : Matrix (A × ι) (A × ι) ℂ)
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    ‖Matrix.trace (Y * scalarBlockSandwich A B X)‖ ≤
      ‖finiteL1EntryAmplification Y X‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  have h := finiteL1TraceSandwich_le_amplification Y X B A
  rw [scalarBlockSandwich_trace_transpose] at h
  exact h.trans_eq (by ring)

omit [Fintype κ] [DecidableEq κ] in
/-- Core trace tests determine the exact norm of an included q element. -/
theorem finiteFourThirds_norm_le_of_pairing_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ Z : Matrix (A × ι) (A × ι) ℂ,
      ‖Matrix.trace (Y * Z)‖ ≤ K * schattenFour Z) :
    schattenFourThird Y ≤ K := by
  rw [← schattenFourTraceFunctional_norm,
    ← schattenFourTraceFunctional_conjTranspose_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro Z
  change ‖Matrix.trace (schattenFourSpaceLinearEquiv Z * Y.conjTranspose.conjTranspose)‖ ≤
    K * schattenFour (schattenFourSpaceLinearEquiv Z)
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  exact h (schattenFourSpaceLinearEquiv Z)

omit [Fintype κ] [DecidableEq κ] in
/-- Factored L4 tests are bounded using only the same-size pairing amplification. -/
theorem finiteTrace_fourThirds_factored_test_bound
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ X : Matrix (A × ι) (A × ι) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤
        K * schattenFourSandwichNorm X)
    (C F a b : Matrix ι ι ℂ) (U : Matrix (A × ι) (A × ι) ℂ)
    (hU : schattenFourSandwichNorm U ≤ 1) :
    ‖Matrix.trace (scalarBlockSandwich C F Y *
      scalarBlockSandwich a b U)‖ ≤
      (K * schattenEightThird C * schattenEightThird F) * (schattenEight a * schattenEight b) := by
  have hMU : ‖finiteL1EntryAmplification Y U‖ ≤ K :=
    (hM U).trans ((mul_le_mul_of_nonneg_left hU hK).trans_eq (mul_one K))
  rw [scalarBlockSandwich_trace_transpose C F Y
    (scalarBlockSandwich a b U), scalarBlockSandwich_comp]
  calc
    _ ≤ ‖finiteL1EntryAmplification Y U‖ *
        Real.sqrt (frobeniusSq (F * a)) * Real.sqrt (frobeniusSq (b * C)) :=
      finiteTrace_scalarSandwich_le_pairingAmplification U Y _ _
    _ ≤ K * (schattenEightThird F * schattenEight a) *
        (schattenEight b * schattenEightThird C) := by
      exact mul_le_mul
        (mul_le_mul hMU (sqrt_frobeniusSq_mul_le_eightThird_eight F a)
          (Real.sqrt_nonneg _) hK)
        (sqrt_frobeniusSq_mul_le_eight_eightThird b C) (Real.sqrt_nonneg _)
        (mul_nonneg hK (mul_nonneg (schattenEightThird_nonneg F) (schattenEight_nonneg a)))
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- Removing the exact L4 factorization cost leaves the sharp trace bound. -/
theorem finiteTrace_fourThirds_test_bound_of_amplification
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ X : Matrix (A × ι) (A × ι) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤
        K * schattenFourSandwichNorm X)
    (C F : Matrix ι ι ℂ) (Z : Matrix (A × ι) (A × ι) ℂ) :
    ‖Matrix.trace (scalarBlockSandwich C F Y * Z)‖ ≤
      (K * schattenEightThird C * schattenEightThird F) * schattenFour Z := by
  let L := K * schattenEightThird C * schattenEightThird F
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hK (schattenEightThird_nonneg C)) (schattenEightThird_nonneg F)
  have hc : Continuous (fun ε : ℝ => L * (schattenFour Z + ε)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨a, b, U, _, _, hZ, hU, hcost⟩ :=
    exists_schattenFour_sandwich_factorization Z hε
  calc
    _ = ‖Matrix.trace (scalarBlockSandwich C F Y *
        scalarBlockSandwich a b U)‖ := by rw [← hZ]
    _ ≤ L * (schattenEight a * schattenEight b) :=
      finiteTrace_fourThirds_factored_test_bound Y K hK hM C F a b U hU
    _ ≤ L * (schattenFour Z + ε) := mul_le_mul_of_nonneg_left hcost.le hL

omit [Fintype κ] [DecidableEq κ] in
/-- The q sandwich tests are bounded by the actual same-size amplification. -/
theorem finiteFourThirds_tests_bound_of_entryPairingAmplification
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ X : Matrix (A × ι) (A × ι) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤
        K * schattenFourSandwichNorm X)
    (C F : Matrix ι ι ℂ) :
    schattenFourThird (scalarBlockSandwich C F Y) ≤
        K * schattenEightThird C * schattenEightThird F := by
  apply finiteFourThirds_norm_le_of_pairing_bound _ _
    (mul_nonneg (mul_nonneg hK (schattenEightThird_nonneg C)) (schattenEightThird_nonneg F))
  intro Z
  exact finiteTrace_fourThirds_test_bound_of_amplification Y K hK hM C F Z

omit [Fintype κ] [DecidableEq κ] in
/-- Exact equivalence of two concrete bounds; no canonical compatibility is a hypothesis. -/
theorem finiteEntryPairing_bound_iff_fourThirds_tests
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K) :
    (∀ X : Matrix (A × ι) (A × ι) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤
        K * schattenFourSandwichNorm X) ↔
    (∀ C F : Matrix ι ι ℂ,
      schattenFourThird (scalarBlockSandwich C F Y) ≤
          K * schattenEightThird C * schattenEightThird F) := by
  constructor
  · intro h C F
    exact finiteFourThirds_tests_bound_of_entryPairingAmplification Y K hK h C F
  · intro h X
    exact finiteEntryPairingAmplification_bound_of_fourThirds_tests Y K hK h X

end Parcet.Recovery
