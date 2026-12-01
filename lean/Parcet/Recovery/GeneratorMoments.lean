import Parcet.Recovery.FourthMoment

/-!
# Matrix moments for the symmetric free generating set

All moments below are explicit finite sums of squared absolute values of complex
matrix entries.  The trace identities and the estimates between the row and
column moments are proved for actual matrices, rather than assumed as scalar
hypotheses.  The combinatorial identification of the off-diagonal terms with
distinct reduced words is kept separate from these matrix identities.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {σ ι κ μ : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype μ]

/-- The squared Hilbert--Schmidt norm, without selecting an ambient matrix norm. -/
def frobeniusSq (X : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (X i j)

theorem frobeniusSq_nonneg (X : Matrix ι κ ℂ) : 0 ≤ frobeniusSq X := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j)

theorem frobeniusSq_eq_zero_iff (X : Matrix ι κ ℂ) :
    frobeniusSq X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro h
    unfold frobeniusSq at h
    ext i j
    have hi : (∑ j, Complex.normSq (X i j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j))).mp
          h i (Finset.mem_univ i)
    have hij : Complex.normSq (X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (X i j))).mp
        hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · intro h
    simp [h, frobeniusSq]

theorem frobeniusSq_eq_trace (X : Matrix ι κ ℂ) :
    frobeniusSq X = (Matrix.trace (X * X.conjTranspose)).re := by
  simp [frobeniusSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]

theorem frobeniusSq_conjTranspose (X : Matrix ι κ ℂ) :
    frobeniusSq X.conjTranspose = frobeniusSq X := by
  simp only [frobeniusSq, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.normSq_conj]
  exact Finset.sum_comm

theorem fourthMoment_eq_frobeniusSq (X : Matrix ι κ ℂ) :
    fourthMoment X = frobeniusSq (rowGram X) := rfl

theorem frobeniusSq_mul_conjTranspose (X : Matrix ι κ ℂ) (Y : Matrix μ κ ℂ) :
    frobeniusSq (X * Y.conjTranspose) =
      (Matrix.trace ((X.conjTranspose * X) * (Y.conjTranspose * Y))).re := by
  rw [frobeniusSq_eq_trace, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem fourthMoment_conjTranspose (X : Matrix ι κ ℂ) :
    fourthMoment X.conjTranspose = fourthMoment X := by
  rw [fourthMoment_eq_frobeniusSq, rowGram, frobeniusSq_mul_conjTranspose]
  simpa only [rowGram, Matrix.conjTranspose_conjTranspose] using
    (fourthMoment_eq_trace X).symm

theorem fourthMoment_eq_col_trace (X : Matrix ι κ ℂ) :
    fourthMoment X =
      (Matrix.trace ((X.conjTranspose * X) * (X.conjTranspose * X))).re :=
  frobeniusSq_mul_conjTranspose X X

theorem frobeniusSq_conjTranspose_mul (X : Matrix ι κ ℂ) :
    frobeniusSq (X.conjTranspose * X) = fourthMoment X := by
  simpa only [fourthMoment_eq_frobeniusSq, rowGram,
    Matrix.conjTranspose_conjTranspose] using fourthMoment_conjTranspose X

section FrobeniusEstimates

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem frobeniusSq_eq_frobenius_norm_sq (X : Matrix ι κ ℂ) :
    frobeniusSq X = ‖X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Complex.sq_norm]
  rw [← Real.sqrt_eq_rpow]
  change frobeniusSq X = Real.sqrt (frobeniusSq X) ^ 2
  rw [Real.sq_sqrt (frobeniusSq_nonneg X)]

theorem frobeniusSq_mul_le (X : Matrix ι κ ℂ) (Y : Matrix κ μ ℂ) :
    frobeniusSq (X * Y) ≤ frobeniusSq X * frobeniusSq Y := by
  simp only [frobeniusSq_eq_frobenius_norm_sq]
  calc
    ‖X * Y‖ ^ 2 ≤ (‖X‖ * ‖Y‖) ^ 2 := by
      gcongr
      exact Matrix.frobenius_norm_mul X Y
    _ = ‖X‖ ^ 2 * ‖Y‖ ^ 2 := mul_pow _ _ _

theorem frobeniusSq_sum_le (X : σ → Matrix ι κ ℂ) :
    frobeniusSq (∑ s, X s) ≤ (Fintype.card σ : ℝ) * ∑ s, frobeniusSq (X s) := by
  classical
  simp only [frobeniusSq_eq_frobenius_norm_sq]
  calc
    ‖∑ s, X s‖ ^ 2 ≤ (∑ s, ‖X s‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (Fintype.card σ : ℝ) * ∑ s, ‖X s‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : σ => (1 : ℝ)) (fun s => ‖X s‖)

end FrobeniusEstimates

theorem trace_re_sq_le_card_frobeniusSq (X : Matrix ι ι ℂ) :
    (Matrix.trace X).re ^ 2 ≤ (Fintype.card ι : ℝ) * frobeniusSq X := by
  classical
  have hdiag : (∑ i, (X i i).re ^ 2) ≤ frobeniusSq X := by
    apply Finset.sum_le_sum
    intro i _
    calc
      (X i i).re ^ 2 ≤ Complex.normSq (X i i) := by
        simpa only [pow_two] using Complex.re_sq_le_normSq (X i i)
      _ ≤ ∑ j, Complex.normSq (X i j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (X i j))
          (Finset.mem_univ i)
  calc
    (Matrix.trace X).re ^ 2 = (∑ i, (X i i).re) ^ 2 := by
      simp [Matrix.trace, Matrix.diag_apply]
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, (X i i).re ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : ι => (1 : ℝ)) (fun i => (X i i).re)
    _ ≤ (Fintype.card ι : ℝ) * frobeniusSq X :=
      mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)

/-- Sum of the row Gram matrices. -/
def generatorRowGram (A : σ → Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  ∑ s, rowGram (A s)

/-- Sum of the column Gram matrices. -/
def generatorColGram (A : σ → Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  ∑ s, (A s).conjTranspose * A s

/-- Row moment `Re Tr((Σ A_s A_s*)²)`. -/
def generatorB (A : σ → Matrix ι κ ℂ) : ℝ :=
  frobeniusSq (generatorRowGram A)

/-- Column moment `Re Tr((Σ A_s* A_s)²)`. -/
def generatorC (A : σ → Matrix ι κ ℂ) : ℝ :=
  frobeniusSq (generatorColGram A)

/-- Sum of the individual fourth moments. -/
def generatorU (A : σ → Matrix ι κ ℂ) : ℝ :=
  ∑ s, fourthMoment (A s)

/-- The grouped fourth moment for distinct free words of length two. -/
def generatorD (A : σ → Matrix ι κ ℂ) : ℝ :=
  generatorB A + generatorC A - generatorU A

theorem generatorB_nonneg (A : σ → Matrix ι κ ℂ) : 0 ≤ generatorB A :=
  frobeniusSq_nonneg _

theorem generatorC_nonneg (A : σ → Matrix ι κ ℂ) : 0 ≤ generatorC A :=
  frobeniusSq_nonneg _

theorem generatorU_nonneg (A : σ → Matrix ι κ ℂ) : 0 ≤ generatorU A := by
  exact Finset.sum_nonneg fun s _ => fourthMoment_nonneg (A s)

omit [Fintype ι] in
theorem generatorRowGram_conjTranspose (A : σ → Matrix ι κ ℂ) :
    (generatorRowGram A).conjTranspose = generatorRowGram A := by
  simp only [generatorRowGram, Matrix.conjTranspose_sum, rowGram_conjTranspose]

omit [Fintype κ] in
theorem generatorColGram_conjTranspose (A : σ → Matrix ι κ ℂ) :
    (generatorColGram A).conjTranspose = generatorColGram A := by
  simp only [generatorColGram, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem generatorB_eq_trace (A : σ → Matrix ι κ ℂ) :
    generatorB A =
      (Matrix.trace (generatorRowGram A * generatorRowGram A)).re := by
  rw [generatorB, frobeniusSq_eq_trace, generatorRowGram_conjTranspose]

theorem generatorC_eq_trace (A : σ → Matrix ι κ ℂ) :
    generatorC A =
      (Matrix.trace (generatorColGram A * generatorColGram A)).re := by
  rw [generatorC, frobeniusSq_eq_trace, generatorColGram_conjTranspose]

theorem generatorU_eq_trace (A : σ → Matrix ι κ ℂ) :
    generatorU A = ∑ s,
      (Matrix.trace (((A s).conjTranspose * A s) *
        ((A s).conjTranspose * A s))).re := by
  simp only [generatorU, fourthMoment_eq_col_trace]

/-- The column moment is the sum of all cross row energies. -/
theorem generatorC_eq_sum_pairEnergy (A : σ → Matrix ι κ ℂ) :
    generatorC A = ∑ s, ∑ t, frobeniusSq (A s * (A t).conjTranspose) := by
  classical
  rw [generatorC_eq_trace]
  simp only [generatorColGram, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    Complex.re_sum, frobeniusSq_mul_conjTranspose]
  exact Finset.sum_comm

/-- The row moment is the sum of all cross column energies. -/
theorem generatorB_eq_sum_pairEnergy (A : σ → Matrix ι κ ℂ) :
    generatorB A = ∑ s, ∑ t, frobeniusSq ((A s).conjTranspose * A t) := by
  classical
  rw [generatorB_eq_trace]
  simp only [generatorRowGram, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simpa only [Matrix.conjTranspose_conjTranspose, rowGram] using
    (frobeniusSq_mul_conjTranspose (A s).conjTranspose (A t).conjTranspose).symm

/-- The diagonal energies are a sub-sum of the row moment. -/
theorem generatorU_le_B (A : σ → Matrix ι κ ℂ) : generatorU A ≤ generatorB A := by
  classical
  rw [generatorU, generatorB_eq_sum_pairEnergy]
  apply Finset.sum_le_sum
  intro s _
  rw [← frobeniusSq_conjTranspose_mul]
  exact Finset.single_le_sum (fun t _ => frobeniusSq_nonneg ((A s).conjTranspose * A t))
    (Finset.mem_univ s)

/-- The diagonal energies are also a sub-sum of the column moment. -/
theorem generatorU_le_C (A : σ → Matrix ι κ ℂ) : generatorU A ≤ generatorC A := by
  classical
  rw [generatorU, generatorC_eq_sum_pairEnergy]
  apply Finset.sum_le_sum
  intro s _
  exact Finset.single_le_sum (fun t _ => frobeniusSq_nonneg (A s * (A t).conjTranspose))
    (Finset.mem_univ s)

/-- Exact grouped energy: the identity coefficient plus every distinct pair. -/
theorem generatorD_eq_offDiagonal [DecidableEq σ] (A : σ → Matrix ι κ ℂ) :
    generatorD A = generatorB A +
      ∑ s, ∑ t ∈ Finset.univ.erase s, frobeniusSq (A s * (A t).conjTranspose) := by
  have hC : generatorC A = generatorU A +
      ∑ s, ∑ t ∈ Finset.univ.erase s, frobeniusSq (A s * (A t).conjTranspose) := by
    rw [generatorC_eq_sum_pairEnergy, generatorU, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact (Finset.add_sum_erase Finset.univ
      (fun t => frobeniusSq (A s * (A t).conjTranspose)) (Finset.mem_univ s)).symm
  unfold generatorD
  rw [hC]
  ring

theorem generatorB_le_D (A : σ → Matrix ι κ ℂ) : generatorB A ≤ generatorD A := by
  have h := generatorU_le_C A
  unfold generatorD
  linarith

theorem generatorD_nonneg (A : σ → Matrix ι κ ℂ) : 0 ≤ generatorD A :=
  (generatorB_nonneg A).trans (generatorB_le_D A)

/-- Matrix Cauchy--Schwarz for the sum of column Gram matrices. -/
theorem generatorC_le_card_mul_U (A : σ → Matrix ι κ ℂ) :
    generatorC A ≤ (Fintype.card σ : ℝ) * generatorU A := by
  simpa only [generatorC, generatorColGram, generatorU,
    frobeniusSq_conjTranspose_mul] using
    frobeniusSq_sum_le (fun s => (A s).conjTranspose * A s)

/-- Stack the members of the family vertically. -/
def generatorStack (A : σ → Matrix ι κ ℂ) : Matrix (σ × ι) κ ℂ :=
  fun si j => A si.1 si.2 j

omit [Fintype κ] in
theorem generatorStack_colGram (A : σ → Matrix ι κ ℂ) :
    (generatorStack A).conjTranspose * generatorStack A = generatorColGram A := by
  classical
  ext i j
  simp [generatorStack, generatorColGram, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem generatorStack_frobeniusSq (A : σ → Matrix ι κ ℂ) :
    frobeniusSq (generatorStack A) = ∑ s, frobeniusSq (A s) := by
  simp [frobeniusSq, generatorStack, Fintype.sum_prod_type]

theorem generatorRowGram_trace_re (A : σ → Matrix ι κ ℂ) :
    (Matrix.trace (generatorRowGram A)).re = ∑ s, frobeniusSq (A s) := by
  classical
  simp only [generatorRowGram, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact (frobeniusSq_eq_trace (A s)).symm

/-- Positivity of the column Gram matrix gives `Tr(C²) ≤ Tr(C)²` here
    through the Hilbert--Schmidt product inequality on its explicit factor. -/
theorem generatorC_le_trace_sq (A : σ → Matrix ι κ ℂ) :
    generatorC A ≤ (Matrix.trace (generatorRowGram A)).re ^ 2 := by
  calc
    generatorC A = frobeniusSq
        ((generatorStack A).conjTranspose * generatorStack A) := by
      rw [generatorStack_colGram]
      rfl
    _ ≤ frobeniusSq (generatorStack A).conjTranspose * frobeniusSq (generatorStack A) :=
      frobeniusSq_mul_le _ _
    _ = (Matrix.trace (generatorRowGram A)).re ^ 2 := by
      rw [frobeniusSq_conjTranspose, generatorStack_frobeniusSq, generatorRowGram_trace_re]
      ring

/-- The dimension is the number of matrix rows; no matrix inequality is assumed. -/
theorem generatorC_le_rowCard_mul_B (A : σ → Matrix ι κ ℂ) :
    generatorC A ≤ (Fintype.card ι : ℝ) * generatorB A :=
  (generatorC_le_trace_sq A).trans (trace_re_sq_le_card_frobeniusSq (generatorRowGram A))

/-- Cardinal support bound, including the empty family. -/
theorem generatorD_le_card_mul_B (A : σ → Matrix ι κ ℂ) :
    generatorD A ≤ (Fintype.card σ : ℝ) * generatorB A := by
  classical
  cases isEmpty_or_nonempty σ with
  | inl h =>
      letI := h
      simp [generatorD, generatorB, generatorC, generatorU, generatorRowGram,
        generatorColGram, frobeniusSq]
  | inr h =>
      letI := h
      have hN : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card σ))
      have hCU := generatorC_le_card_mul_U A
      have hUB := mul_le_mul_of_nonneg_left (generatorU_le_B A) (sub_nonneg.mpr hN)
      unfold generatorD
      nlinarith

/-- Dimension-sensitive bound with the denominator cleared. -/
theorem generator_card_mul_D_le (A : σ → Matrix ι κ ℂ) :
    (Fintype.card σ : ℝ) * generatorD A ≤
      ((Fintype.card σ : ℝ) + (Fintype.card ι : ℝ) * ((Fintype.card σ : ℝ) - 1)) *
        generatorB A := by
  classical
  cases isEmpty_or_nonempty σ with
  | inl h =>
      letI := h
      simp [generatorD, generatorB, generatorC, generatorU, generatorRowGram,
        generatorColGram, frobeniusSq]
  | inr h =>
      letI := h
      have hN : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card σ))
      have hCU := generatorC_le_card_mul_U A
      have hCB := mul_le_mul_of_nonneg_left (generatorC_le_rowCard_mul_B A)
        (sub_nonneg.mpr hN)
      unfold generatorD
      nlinarith

/-- Vanishing row moment forces every matrix coefficient to vanish. -/
theorem generatorB_eq_zero_iff (A : σ → Matrix ι κ ℂ) :
    generatorB A = 0 ↔ ∀ s, A s = 0 := by
  classical
  constructor
  · intro h
    have hB : generatorRowGram A = 0 := (frobeniusSq_eq_zero_iff _).mp h
    have hsum : (∑ s, frobeniusSq (A s)) = 0 := by
      rw [← generatorRowGram_trace_re, hB]
      simp
    intro s
    apply (frobeniusSq_eq_zero_iff _).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => frobeniusSq_nonneg (A s))).mp hsum s (Finset.mem_univ s)
  · intro h
    simp [generatorB, generatorRowGram, h, rowGram, frobeniusSq]

theorem generatorD_eq_zero_iff (A : σ → Matrix ι κ ℂ) :
    generatorD A = 0 ↔ ∀ s, A s = 0 := by
  constructor
  · intro h
    apply (generatorB_eq_zero_iff A).mp
    have hBD := generatorB_le_D A
    have hB := generatorB_nonneg A
    linarith
  · intro h
    simp [generatorD, generatorB, generatorC, generatorU, generatorRowGram,
      generatorColGram, h, rowGram, fourthMoment, frobeniusSq]

/-- The denominator is strictly positive exactly for a nonzero family. -/
theorem generatorD_pos_iff (A : σ → Matrix ι κ ℂ) :
    0 < generatorD A ↔ ∃ s, A s ≠ 0 := by
  classical
  constructor
  · intro hpos
    by_contra hnone
    push_neg at hnone
    have hzero := (generatorD_eq_zero_iff A).mpr hnone
    linarith
  · rintro ⟨s, hs⟩
    have hne : generatorD A ≠ 0 := by
      intro hzero
      exact hs ((generatorD_eq_zero_iff A).mp hzero s)
    rcases eq_or_lt_of_le (generatorD_nonneg A) with hzero | hpos
    · exact (hne hzero.symm).elim
    · exact hpos

theorem generatorD_pos_iff_ne_zero (A : σ → Matrix ι κ ℂ) :
    0 < generatorD A ↔ A ≠ 0 := by
  classical
  rw [generatorD_pos_iff]
  constructor
  · rintro ⟨s, hs⟩ hzero
    exact hs (congrFun hzero s)
  · intro hne
    by_contra hnone
    push_neg at hnone
    exact hne (funext hnone)

end Parcet.Recovery
