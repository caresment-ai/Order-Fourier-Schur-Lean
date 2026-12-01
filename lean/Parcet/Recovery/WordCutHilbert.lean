import Parcet.Recovery.WordCutPositions
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hilbert--Schmidt energy of the actual free-word cut matrix

The coefficient function below is arbitrary: it is not assumed to vanish
outside the ball. The finite energy identity counts actual fibers of the
group-difference map and proves the factor N+1. Identifying the coefficient
energy with a tracial L2 norm is a separate analytic construction.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators ENNReal

variable {α ι κ : Type*} [DecidableEq α] [Fintype α]
variable [Fintype ι] [Fintype κ]

/-- The Hilbert--Schmidt energy of the flattened cut matrix is its block energy. -/
theorem freeWordCut_hilbert_energy (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    frobeniusSq (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C) =
      ∑ p ∈ freeWordCutPairs N, frobeniusSq (C (freeWordPairDifference N p).val) := by
  classical
  calc
    frobeniusSq (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
        WordCutNoCancellation C) =
        ∑ u : FreeWordBall α N, ∑ t : FreeWordBall α N,
          frobeniusSq (wordGramCutBlock (fun g : FreeGroup α => g.toWord.length ≤ N)
            WordCutNoCancellation C u t) := by
      simp only [frobeniusSq, wordGramCutMatrix, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ p ∈ freeWordCutPairs N,
        frobeniusSq (C (freeWordPairDifference N p).val) := by
      rw [freeWordCutPairs, Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : WordCutNoCancellation u.val t.val <;>
        simp [wordGramCutBlock, freeWordPairDifference, h, frobeniusSq]

/-- Exact energy grouped by the actual cut fibers. -/
theorem freeWordCut_hilbert_energy_eq_fibers (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    frobeniusSq (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C) =
      ∑ z : FreeWordBall α (2 * N),
        (((freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z)).card : ℝ) *
          frobeniusSq (C z.val) := by
  classical
  rw [freeWordCut_hilbert_energy]
  symm
  calc
    (∑ z : FreeWordBall α (2 * N),
        (((freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z)).card : ℝ) *
          frobeniusSq (C z.val)) =
        ∑ z : FreeWordBall α (2 * N),
          ∑ p ∈ (freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z),
            frobeniusSq (C (freeWordPairDifference N p).val) := by
      apply Finset.sum_congr rfl
      intro z _
      calc
        _ = ∑ _p ∈ (freeWordCutPairs N).filter (fun p => freeWordPairDifference N p = z),
            frobeniusSq (C z.val) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ freeWordCutPairs N,
        frobeniusSq (C (freeWordPairDifference N p).val) := by
      rw [Finset.sum_fiberwise]

/-- The exact triangular multiplicity formula for the actual coefficient matrix. -/
theorem freeWordCut_hilbert_energy_eq_multiplicity (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    frobeniusSq (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C) =
      ∑ z : FreeWordBall α (2 * N),
        (wordCutMultiplicity N z.val.toWord.length : ℝ) * frobeniusSq (C z.val) := by
  rw [freeWordCut_hilbert_energy_eq_fibers]
  apply Finset.sum_congr rfl
  intro z _
  rw [freeWordCutPairs_fiber_card_eq]

/-- The finite L2 endpoint for arbitrary coefficients, with no support assumption. -/
theorem freeWordCut_hilbert_energy_bound (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    frobeniusSq (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C) ≤
      ((N + 1 : ℕ) : ℝ) * ∑ z : FreeWordBall α (2 * N), frobeniusSq (C z.val) := by
  classical
  rw [freeWordCut_hilbert_energy_eq_fibers, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_right _ (frobeniusSq_nonneg (C z.val))
  exact_mod_cast freeWordCutPairs_fiber_card_le N z

/-- The same endpoint uses the full square-summable coefficient energy.
No coefficient truncation or L4 contractivity of a Fourier projection is used. -/
theorem freeWordCut_hilbert_tsum_bound (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ)
    (hC : Summable (fun g => frobeniusSq (C g))) :
    frobeniusSq (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C) ≤
      ((N + 1 : ℕ) : ℝ) * ∑' g, frobeniusSq (C g) := by
  have hsub : (∑ z : FreeWordBall α (2 * N), frobeniusSq (C z.val)) ≤
      ∑' g, frobeniusSq (C g) := by
    have ht : (∑' z : FreeWordBall α (2 * N), frobeniusSq (C z.val)) ≤
        ∑' g, frobeniusSq (C g) :=
      Summable.tsum_subtype_le (fun g => frobeniusSq (C g))
        {g : FreeGroup α | g.toWord.length ≤ 2 * N}
        (fun g => frobeniusSq_nonneg (C g)) hC
    simpa only [tsum_fintype] using ht
  exact (freeWordCut_hilbert_energy_bound N C).trans
    (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))

section FrobeniusOperator

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

private theorem wordCut_frobeniusSq_eq_norm_sq (X : Matrix ι κ ℂ) :
    frobeniusSq X = ‖X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Complex.sq_norm]
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (frobeniusSq_nonneg X)).symm

/-- The cut map is bounded on the actual Hilbert space of matrix coefficients.
This is a coefficient-space endpoint, not yet group-von-Neumann Plancherel. -/
theorem freeWordCut_hilbert_norm_bound (N : ℕ)
    (C : lp (fun _ : FreeGroup α => Matrix ι κ ℂ) 2) :
    ‖wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
      WordCutNoCancellation C‖ ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖C‖ := by
  have hsum : Summable (fun g => frobeniusSq (C g)) := by
    simpa only [wordCut_frobeniusSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp C).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hnorm : ‖C‖ ^ 2 = ∑' g, frobeniusSq (C g) := by
    simpa only [wordCut_frobeniusSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) C
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg C))).1
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnorm,
    ← wordCut_frobeniusSq_eq_norm_sq]
  exact freeWordCut_hilbert_tsum_bound N C hsum

/-- A continuous linear extraction map with the Hilbert--Schmidt norm at both levels. -/
def freeWordCutHilbertMap (N : ℕ) :
    lp (fun _ : FreeGroup α => Matrix ι κ ℂ) 2 →L[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × κ) ℂ := by
  classical
  let L : lp (fun _ : FreeGroup α => Matrix ι κ ℂ) 2 →ₗ[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × κ) ℂ :=
    { toFun := fun C => wordGramCutMatrix
        (fun g : FreeGroup α => g.toWord.length ≤ N) WordCutNoCancellation C
      map_add' := by
        intro C D
        ext u t
        by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
          simp [wordGramCutMatrix, wordGramCutBlock, h]
      map_smul' := by
        intro c C
        ext u t
        by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
          simp [wordGramCutMatrix, wordGramCutBlock, h] }
  exact L.mkContinuous (Real.sqrt ((N + 1 : ℕ) : ℝ))
    (fun C => freeWordCut_hilbert_norm_bound N C)

theorem freeWordCutHilbertMap_norm_le (N : ℕ) :
    ‖freeWordCutHilbertMap (α := α) (ι := ι) (κ := κ) N‖ ≤
      Real.sqrt ((N + 1 : ℕ) : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  exact freeWordCut_hilbert_norm_bound N

end FrobeniusOperator

end Parcet.Recovery
