import Parcet.Recovery.GeneratorMoments
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite algebra for the word-cut comparison

These declarations count admissible cut positions, prove a matrix-energy
estimate for finite fibers, and combine the scalar fourth-moment bounds.
The group-specific word bijections, Gram reconstruction and finite endpoint
estimates are formalized in the WordSuffix, WordGram and WordCut modules.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

/-- Positions at which both parts of a word of length d have length at most N. -/
def wordCutIndices (N d : ℕ) : Finset ℕ :=
  Finset.Icc (d - N) (min N d)

/-- The triangular multiplicity of a coefficient in the cut matrix. -/
def wordCutMultiplicity (N d : ℕ) : ℕ :=
  min N d + 1 - (d - N)

theorem mem_wordCutIndices (N d j : ℕ) :
    j ∈ wordCutIndices N d ↔ j ≤ d ∧ j ≤ N ∧ d - j ≤ N := by
  simp only [wordCutIndices, Finset.mem_Icc, le_min_iff]
  omega

theorem wordCutIndices_card (N d : ℕ) :
    (wordCutIndices N d).card = wordCutMultiplicity N d := by
  simp only [wordCutIndices, Nat.card_Icc, wordCutMultiplicity]

theorem wordCutMultiplicity_le (N d : ℕ) :
    wordCutMultiplicity N d ≤ N + 1 := by
  unfold wordCutMultiplicity
  have h := Nat.min_le_left N d
  omega

theorem wordCutMultiplicity_of_le {N d : ℕ} (h : d ≤ N) :
    wordCutMultiplicity N d = d + 1 := by
  simp [wordCutMultiplicity, Nat.min_eq_right h, Nat.sub_eq_zero_of_le h]

theorem wordCutMultiplicity_of_ge {N d : ℕ} (h : N ≤ d) :
    wordCutMultiplicity N d = 2 * N + 1 - d := by
  unfold wordCutMultiplicity
  rw [Nat.min_eq_left h]
  omega

theorem wordCutMultiplicity_outside {N d : ℕ} (h : 2 * N < d) :
    wordCutMultiplicity N d = 0 := by
  have hNd : N ≤ d := by omega
  rw [wordCutMultiplicity_of_ge hNd]
  omega

theorem wordCutMultiplicity_at_radius (N : ℕ) :
    wordCutMultiplicity N N = N + 1 :=
  wordCutMultiplicity_of_le (le_refl N)

theorem wordCutMultiplicity_at_zero (N : ℕ) :
    wordCutMultiplicity N 0 = 1 := by
  simpa using wordCutMultiplicity_of_le (Nat.zero_le N)

theorem wordCutIndices_card_le (N d : ℕ) :
    (wordCutIndices N d).card ≤ N + 1 := by
  rw [wordCutIndices_card]
  exact wordCutMultiplicity_le N d

/-- The multiplicity bound controls every nonnegative finite coefficient energy. -/
theorem wordCut_weighted_energy_le {σ : Type*} (s : Finset σ)
    (N : ℕ) (length : σ → ℕ) (energy : σ → ℝ)
    (henergy : ∀ i ∈ s, 0 ≤ energy i) :
    (∑ i ∈ s, (wordCutMultiplicity N (length i) : ℝ) * energy i) ≤
      ((N + 1 : ℕ) : ℝ) * ∑ i ∈ s, energy i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (henergy i hi)
  exact_mod_cast wordCutMultiplicity_le N (length i)

/-- Matrix Cauchy--Schwarz on an arbitrary finite set of indices. -/
theorem wordCut_frobeniusSq_sum_le {σ ι κ : Type*}
    [Fintype ι] [Fintype κ] (s : Finset σ) (A : σ → Matrix ι κ ℂ) :
    frobeniusSq (∑ i ∈ s, A i) ≤
      (s.card : ℝ) * ∑ i ∈ s, frobeniusSq (A i) := by
  classical
  simpa only [Finset.sum_coe_sort s A,
    Finset.sum_coe_sort s (fun i => frobeniusSq (A i)), Fintype.card_coe] using
    (frobeniusSq_sum_le (fun i : s => A i))

/-- Finite recovery by disjoint fibers, with an explicit bound on each fiber size.
The group-specific recovery identity and its fiber cardinalities are separate. -/
theorem wordCut_fiber_energy_bound {σ γ ι κ : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype ι] [Fintype κ]
    (s : Finset σ) (fiber : σ → γ) (A : σ → Matrix ι κ ℂ) (N : ℕ)
    (hcard : ∀ g, (s.filter (fun i => fiber i = g)).card ≤ N + 1) :
    (∑ g, frobeniusSq (∑ i ∈ s.filter (fun i => fiber i = g), A i)) ≤
      ((N + 1 : ℕ) : ℝ) * ∑ i ∈ s, frobeniusSq (A i) := by
  classical
  calc
    (∑ g, frobeniusSq (∑ i ∈ s.filter (fun i => fiber i = g), A i)) ≤
        ∑ g, ((N + 1 : ℕ) : ℝ) *
          ∑ i ∈ s.filter (fun i => fiber i = g), frobeniusSq (A i) := by
      apply Finset.sum_le_sum
      intro g _
      calc
        frobeniusSq (∑ i ∈ s.filter (fun i => fiber i = g), A i) ≤
            ((s.filter (fun i => fiber i = g)).card : ℝ) *
              ∑ i ∈ s.filter (fun i => fiber i = g), frobeniusSq (A i) :=
          wordCut_frobeniusSq_sum_le _ A
        _ ≤ ((N + 1 : ℕ) : ℝ) *
              ∑ i ∈ s.filter (fun i => fiber i = g), frobeniusSq (A i) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hcard g
          · exact Finset.sum_nonneg fun i _ => frobeniusSq_nonneg (A i)
    _ = ((N + 1 : ℕ) : ℝ) * ∑ i ∈ s, frobeniusSq (A i) := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise]

/-- Compose recovery, the Schur fourth-power bound, and encoding.
All three analytic inequalities remain explicit inputs to this scalar lemma. -/
theorem wordCut_moment_chain (N : ℕ) {Y EY EF F D : ℝ}
    (hrecover : Y ≤ ((N : ℝ) + 1) * EY)
    (hschur : EY ≤ D ^ 4 * EF)
    (hencode : EF ≤ 4 * ((N : ℝ) + 1) * F) :
    Y ≤ 4 * ((N : ℝ) + 1) ^ 2 * D ^ 4 * F := by
  have hn : 0 ≤ (N : ℝ) + 1 := by positivity
  have hd : 0 ≤ D ^ 4 := by positivity
  calc
    Y ≤ ((N : ℝ) + 1) * EY := hrecover
    _ ≤ ((N : ℝ) + 1) * (D ^ 4 * EF) :=
      mul_le_mul_of_nonneg_left hschur hn
    _ = (((N : ℝ) + 1) * D ^ 4) * EF := by ring
    _ ≤ (((N : ℝ) + 1) * D ^ 4) * (4 * ((N : ℝ) + 1) * F) :=
      mul_le_mul_of_nonneg_left hencode (mul_nonneg hn hd)
    _ = 4 * ((N : ℝ) + 1) ^ 2 * D ^ 4 * F := by ring

theorem wordCut_coefficient_fourth_power (N : ℕ) :
    Real.sqrt (2 * ((N : ℝ) + 1)) ^ 4 = 4 * ((N : ℝ) + 1) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * ((N : ℝ) + 1))]
  ring

/-- Convert the fourth-power comparison to the stated square-root coefficient. -/
theorem wordCut_fourth_root_bound (N : ℕ) {x z : ℝ} (hz : 0 ≤ z)
    (h : x ^ 4 ≤ 4 * ((N : ℝ) + 1) ^ 2 * z ^ 4) :
    x ≤ Real.sqrt (2 * ((N : ℝ) + 1)) * z := by
  by_contra hn
  have hlt : Real.sqrt (2 * ((N : ℝ) + 1)) * z < x := lt_of_not_ge hn
  have hp :
      (Real.sqrt (2 * ((N : ℝ) + 1)) * z) ^ 4 < x ^ 4 :=
    pow_lt_pow_left₀ hlt
      (mul_nonneg (Real.sqrt_nonneg _) hz) (by norm_num)
  rw [mul_pow, wordCut_coefficient_fourth_power] at hp
  exact (not_lt_of_ge h) hp

end Parcet.Recovery
