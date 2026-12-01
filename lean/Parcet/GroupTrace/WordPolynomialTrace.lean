import Parcet.GroupTrace.MatrixTrace
import Parcet.Recovery.WordGramFreeGroup

/-!
# Word-polynomial Gram coefficients and their actual tracial fourth moment

A finite family of complex matrices is realized entry by entry as a polynomial
in the concrete left regular representation. Its row-Gram Fourier coefficients
are exactly `wordGramCoefficient`, with the order `C_g C_h*` preserved.

For free-group balls this identifies the previously finite coefficient moment
with the unnormalized tracial fourth moment of the bounded polynomial operator.
It does not construct the completed tracial L4 space, its operator-space
structure, an interpolation theorem, or a cb norm. The finite support here is
the polynomial output in D025; no truncation of an arbitrary input is asserted.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators ComplexConjugate
open Parcet.Recovery

section FiniteSupport

variable {G ι κ : Type*} [Group G]
variable (P : G → Prop) [Fintype {g : G // P g}]

/-- A finite matrix-valued polynomial in the actual regular group unitaries. -/
def wordPolynomialMatrix (C : G → Matrix ι κ ℂ) :
    Matrix ι κ (groupVonNeumann G) :=
  fun i j => ∑ g : {g : G // P g}, C g.val i j • groupUnitary g.val

/-- The polynomial has the prescribed coefficients when they vanish off its support set. -/
theorem matrixFourierCoefficient_wordPolynomialMatrix
    (C : G → Matrix ι κ ℂ) (hC : ∀ g, ¬ P g → C g = 0) (z : G) :
    matrixFourierCoefficient (wordPolynomialMatrix P C) z = C z := by
  classical
  ext i j
  simp only [matrixFourierCoefficient, wordPolynomialMatrix, fourierCoefficient_sum,
    fourierCoefficient_smul, fourierCoefficient_groupUnitary]
  by_cases hz : P z
  · rw [Finset.sum_eq_single (⟨z, hz⟩ : {g : G // P g})]
    · simp
    · intro g _ hg
      have hne : g.val ≠ z := fun he => hg (Subtype.ext he)
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · have hzero : C z i j = 0 := by rw [hC z hz]; rfl
    rw [hzero]
    apply Finset.sum_eq_zero
    intro g _
    have hne : g.val ≠ z := by
      intro he
      exact hz (he ▸ g.property)
    simp [hne]

omit [Fintype {g : G // P g}] in
private theorem fourierCoefficient_polynomialGramAtom
    [DecidableEq G] (a b : ℂ) (g h z : G) :
    fourierCoefficient ((a • groupUnitary g) * star (b • groupUnitary h)) z =
      if g * h⁻¹ = z then a * star b else 0 := by
  classical
  have hmul : (a • groupUnitary g) * star (b • groupUnitary h) =
      (a * star b) • groupUnitary (g * h⁻¹) := by
    apply Subtype.ext
    change (a • leftRegular g) * star (b • leftRegular h) =
      (a * star b) • leftRegular (g * h⁻¹)
    rw [star_smul, leftRegular_star]
    ext ξ x
    simp [ContinuousLinearMap.mul_apply, leftRegular_apply, mul_assoc, mul_left_comm]
  rw [hmul, fourierCoefficient_smul, fourierCoefficient_groupUnitary]
  by_cases he : g * h⁻¹ = z <;> simp [he]

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- The exact noncommutative row-Gram coefficient formula for the bounded polynomial.
No support hypothesis is needed here: both sides use the same finite set P. -/
theorem matrixFourierCoefficient_wordPolynomialMatrix_gram
    (C : G → Matrix ι κ ℂ) (z : G) :
    matrixFourierCoefficient
        (wordPolynomialMatrix P C * (wordPolynomialMatrix P C).conjTranspose) z =
      wordGramCoefficient P C z := by
  classical
  ext i j
  simp only [matrixFourierCoefficient, Matrix.mul_apply,
    Matrix.conjTranspose_apply, wordPolynomialMatrix, star_sum,
    Finset.sum_mul, Finset.mul_sum, fourierCoefficient_sum]
  simp only [fourierCoefficient_polynomialGramAtom]
  calc
    (∑ k : κ, ∑ h : {g : G // P g}, ∑ g : {g : G // P g},
        if g.val * h.val⁻¹ = z then C g.val i k * star (C h.val j k) else 0) =
        ∑ h : {g : G // P g}, ∑ k : κ, ∑ g : {g : G // P g},
          if g.val * h.val⁻¹ = z then C g.val i k * star (C h.val j k) else 0 :=
      Finset.sum_comm
    _ = ∑ h : {g : G // P g}, ∑ g : {g : G // P g}, ∑ k : κ,
        if g.val * h.val⁻¹ = z then C g.val i k * star (C h.val j k) else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      exact Finset.sum_comm
    _ = ∑ g : {g : G // P g}, ∑ h : {g : G // P g}, ∑ k : κ,
        if g.val * h.val⁻¹ = z then C g.val i k * star (C h.val j k) else 0 :=
      Finset.sum_comm
    _ = wordGramCoefficient P C z i j := by
      simp only [wordGramCoefficient, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro h _
      by_cases he : g.val * h.val⁻¹ = z
      · simp only [he, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · simp only [he, ↓reduceIte, Finset.sum_const_zero, Matrix.zero_apply]

end FiniteSupport

section FreeBall

variable {α ι κ : Type*} [DecidableEq α] [Fintype α]
variable [Fintype ι] [Fintype κ]

/-- The concrete bounded matrix polynomial associated with coefficients on B_N. -/
abbrev freeWordPolynomialMatrix (N : ℕ) (C : FreeGroup α → Matrix ι κ ℂ) :=
  wordPolynomialMatrix (fun g : FreeGroup α => g.toWord.length ≤ N) C

/-- The finite coefficient expression is the actual unnormalized tracial fourth moment.
This identifies moments of bounded polynomials, without invoking an L4 completion. -/
theorem freeWordPolynomialMatrix_fourthMoment (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ) :
    matrixTracialFourthMoment (freeWordPolynomialMatrix N C) =
      freeWordPolynomialFourthMoment N C := by
  classical
  rw [matrixTracialFourthMoment_eq_tsum]
  simp only [freeWordPolynomialMatrix, matrixFourierCoefficient_wordPolynomialMatrix_gram,
    Complex.sq_norm]
  change (∑' z : FreeGroup α, frobeniusSq
      (wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z)) = _
  have hs : Function.support (fun z : FreeGroup α => frobeniusSq
        (wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z)) ⊆
      {z : FreeGroup α | z.toWord.length ≤ 2 * N} := by
    intro z hz
    by_contra hnot
    apply hz
    change frobeniusSq
      (wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z) = 0
    rw [freeWordGramCoefficient_zero_of_outside N C z (Nat.lt_of_not_ge hnot)]
    simp [frobeniusSq]
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑' z : FreeWordBall α (2 * N), frobeniusSq
    (wordGramCoefficient (fun g : FreeGroup α => g.toWord.length ≤ N) C z.val)) = _
  rw [tsum_fintype]
  rfl

/-- D025's existing recovery estimate, now with a concrete tracial polynomial on the left. -/
theorem freeWordPolynomialMatrix_fourthMoment_bound (N : ℕ)
    (C : FreeGroup α → Matrix ι κ ℂ)
    (hC : ∀ g, N < g.toWord.length → C g = 0) :
    matrixTracialFourthMoment (freeWordPolynomialMatrix N C) ≤
      ((N + 1 : ℕ) : ℝ) *
        fourthMoment (wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
          WordCutNoCancellation C) := by
  rw [freeWordPolynomialMatrix_fourthMoment]
  exact freeWordGram_fourthMoment_bound N C hC

end FreeBall

end Parcet.GroupTrace
