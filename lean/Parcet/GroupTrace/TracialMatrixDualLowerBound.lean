import Parcet.GroupTrace.TracialMatrixDualUpperBound
import Parcet.GroupTrace.TracialFourthMarginalFactorization
import Parcet.GroupTrace.TracialFourThirdsScalarSandwich

/-!
# The same-size amplification norms every concrete q sandwich test

The actual tracial S4 factorization and scalar S8/3--S8 Holder estimate
bound every q trace functional from a single amplification of the entry
pairing. Together with the converse estimate, this proves equivalence of
the two explicit uniform-bound predicates, without an operator-space
identification as an extra hypothesis.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery Filter
open scoped Matrix.L2OpNorm Topology

variable {G ι κ : Type*} [Group G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq G] in
/-- The reverse direction of the literal coefficient adapter, with actual norms. -/
theorem representedTrace_scalarSandwich_le_pairingAmplification
    (X : matrixActionRange (G := G) (ι := κ))
    (Y : matrixActionRange (G := G) (ι := ι))
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    ‖representedTrace (representedMatrixTranspose Y * representedScalarSandwich A B X)‖ ≤
      ‖representedEntryPairingAmplification X Y‖ *
        Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq B) := by
  have h := matrix_coefficient_opNorm_bound (representedEntryPairingAmplification X Y)
    (fun i r => star (A i r)) B.transpose
  rw [representedEntryPairingAmplification_scalar_pairing X Y
    (fun i r => star (A i r)) B.transpose] at h
  simpa only [star_star, Matrix.transpose_transpose, frobeniusSq_entrywiseStar,
    frobeniusSq_transpose] using h

omit [Fintype κ] [DecidableEq κ] in
/-- Core trace tests determine the exact norm of an included q element. -/
theorem representedTracialFourThirdsInclusion_norm_le_of_pairing_bound
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ Z : matrixActionRange (G := G) (ι := ι),
      ‖representedTrace (Y * Z)‖ ≤ K * representedTracialFourthRoot Z) :
    ‖representedTracialFourThirdsInclusion Y‖ ≤ K := by
  rw [← representedTracialFourThirdsTraceMap_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_le
      (representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y)).continuous.norm
      (continuous_const.mul continuous_norm))
  intro T
  let Z := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) T
  change ‖representedTracialFourThirdsTraceMap (G := G) (ι := ι)
      (representedTracialFourThirdsInclusion Y) (representedTracialL4Inclusion Z)‖ ≤
      K * ‖representedTracialL4Inclusion Z‖
  rw [representedTracialFourThirdsTraceMap_inclusion_apply, representedTracialL4Inclusion_norm]
  exact h Z

omit [Fintype κ] [DecidableEq κ] in
/-- Factored L4 tests are bounded using only the same-size pairing amplification. -/
theorem representedTrace_fourThirds_factored_test_bound
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ X : matrixActionRange (G := G) (ι := ι),
      ‖representedEntryPairingAmplification X Y‖ ≤
        K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X))
    (C F a b : Matrix ι ι ℂ) (U : matrixActionRange (G := G) (ι := ι))
    (hU : representedTracialL4SandwichNorm (representedTracialL4Inclusion U) ≤ 1) :
    ‖representedTrace (representedScalarSandwich C F (representedMatrixTranspose Y) *
      representedScalarSandwich a b U)‖ ≤
      (K * schattenEightThird C * schattenEightThird F) * (schattenEight a * schattenEight b) := by
  have hMU : ‖representedEntryPairingAmplification U Y‖ ≤ K :=
    (hM U).trans ((mul_le_mul_of_nonneg_left hU hK).trans_eq (mul_one K))
  rw [← representedScalarSandwich_trace_transpose F C (representedMatrixTranspose Y)
    (representedScalarSandwich a b U), representedScalarSandwich_comp]
  calc
    _ ≤ ‖representedEntryPairingAmplification U Y‖ *
        Real.sqrt (frobeniusSq (F * a)) * Real.sqrt (frobeniusSq (b * C)) :=
      representedTrace_scalarSandwich_le_pairingAmplification U Y _ _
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
theorem representedTrace_fourThirds_test_bound_of_amplification
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ X : matrixActionRange (G := G) (ι := ι),
      ‖representedEntryPairingAmplification X Y‖ ≤
        K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X))
    (C F : Matrix ι ι ℂ) (Z : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (representedScalarSandwich C F (representedMatrixTranspose Y) * Z)‖ ≤
      (K * schattenEightThird C * schattenEightThird F) * representedTracialFourthRoot Z := by
  let L := K * schattenEightThird C * schattenEightThird F
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hK (schattenEightThird_nonneg C)) (schattenEightThird_nonneg F)
  have hc : Continuous (fun ε : ℝ => L * (representedTracialFourthRoot Z + ε)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨a, b, U, _, _, hZ, hU, hcost⟩ :=
    exists_representedTracialFourth_sandwich_factorization Z hε
  calc
    _ = ‖representedTrace (representedScalarSandwich C F (representedMatrixTranspose Y) *
        representedScalarSandwich a b U)‖ := by rw [← hZ]
    _ ≤ L * (schattenEight a * schattenEight b) :=
      representedTrace_fourThirds_factored_test_bound Y K hK hM C F a b U hU
    _ ≤ L * (representedTracialFourthRoot Z + ε) := mul_le_mul_of_nonneg_left hcost.le hL

omit [Fintype κ] [DecidableEq κ] in
/-- The q sandwich tests are bounded by the actual same-size amplification. -/
theorem representedFourThirds_tests_bound_of_entryPairingAmplification
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ X : matrixActionRange (G := G) (ι := ι),
      ‖representedEntryPairingAmplification X Y‖ ≤
        K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X))
    (C F : Matrix ι ι ℂ) :
    ‖representedTracialFourThirdsInclusion
      (representedScalarSandwich C F (representedMatrixTranspose Y))‖ ≤
        K * schattenEightThird C * schattenEightThird F := by
  apply representedTracialFourThirdsInclusion_norm_le_of_pairing_bound _ _
    (mul_nonneg (mul_nonneg hK (schattenEightThird_nonneg C)) (schattenEightThird_nonneg F))
  intro Z
  exact representedTrace_fourThirds_test_bound_of_amplification Y K hK hM C F Z

omit [Fintype κ] [DecidableEq κ] in
/-- Exact equivalence of two concrete bounds; no canonical compatibility is a hypothesis. -/
theorem representedEntryPairing_bound_iff_fourThirds_tests
    (Y : matrixActionRange (G := G) (ι := ι)) (K : ℝ) (hK : 0 ≤ K) :
    (∀ X : matrixActionRange (G := G) (ι := ι),
      ‖representedEntryPairingAmplification X Y‖ ≤
        K * representedTracialL4SandwichNorm (representedTracialL4Inclusion X)) ↔
    (∀ C F : Matrix ι ι ℂ,
      ‖representedTracialFourThirdsInclusion
        (representedScalarSandwich C F (representedMatrixTranspose Y))‖ ≤
          K * schattenEightThird C * schattenEightThird F) := by
  constructor
  · intro h C F
    exact representedFourThirds_tests_bound_of_entryPairingAmplification Y K hK h C F
  · intro h X
    exact representedEntryPairingAmplification_bound_of_fourThirds_tests Y K hK h X

end Parcet.GroupTrace
