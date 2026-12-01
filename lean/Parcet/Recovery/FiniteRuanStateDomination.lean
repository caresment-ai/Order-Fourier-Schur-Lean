import Parcet.Recovery.FiniteRuanStateTests
import Parcet.Recovery.FiniteRuanPolarization

/-!
# Simultaneous finite matrix state domination

The two states are constructed from the compact affine alternative.  The
cone property comes from the proved Ruan direct-sum identity, and each
individual test has a nonnegative value at its concrete norming vector
states.  No complete isometry into a bidual is assumed.

This is the finite matrix state estimate of Effros and Ruan,
*On the abstract characterization of operator spaces* (1993), Theorem C.
The compact affine alternative supplies the simultaneous states directly.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] {n : ℕ}

theorem finiteRuanStateTest_nonneg_somewhere (hn : 0 < n)
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) (hF : ‖F‖ ≤ 1)
    (t : FiniteRuanStateTest (A := A) n) :
    ∃ P ∈ finiteRuanStateSpace (Fin n), ∃ Q ∈ finiteRuanStateSpace (Fin n),
      0 ≤ finiteRuanStateTestAffine F t (P, Q) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨P, hP, hPa⟩ := finiteRuanStateSpace_norming_rowGram t.left
  obtain ⟨Q, hQ, hQb⟩ := finiteRuanStateSpace_norming_gram t.right
  refine ⟨P, hP, Q, hQ, ?_⟩
  have hnorm := F.le_opNorm ((schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm
    (scalarBlockSandwich t.left t.right t.matrix))
  change ‖finiteRuanFunctionalMatrix F (scalarBlockSandwich t.left t.right t.matrix)‖ ≤
    ‖F‖ * schattenFourSandwichNorm (scalarBlockSandwich t.left t.right t.matrix) at hnorm
  have hRe : (finiteRuanFunctionalMatrix F (scalarBlockSandwich t.left t.right t.matrix)).re ≤
      ‖t.left‖ * ‖t.right‖ := by
    calc
      _ ≤ ‖finiteRuanFunctionalMatrix F (scalarBlockSandwich t.left t.right t.matrix)‖ :=
        Complex.re_le_norm _
      _ ≤ ‖F‖ * schattenFourSandwichNorm (scalarBlockSandwich t.left t.right t.matrix) := hnorm
      _ ≤ schattenFourSandwichNorm (scalarBlockSandwich t.left t.right t.matrix) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hF
          (schattenFourSandwichNorm_nonneg _)
      _ ≤ ‖t.left‖ * schattenFourSandwichNorm t.matrix * ‖t.right‖ :=
        schattenFourSandwichNorm_scalarBlockSandwich_le t.left t.right t.matrix
      _ ≤ ‖t.left‖ * ‖t.right‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left t.norm_le (norm_nonneg t.left)) (norm_nonneg t.right)
  rw [finiteRuanStateTestAffine_apply, hPa, hQb]
  nlinarith [sq_nonneg (‖t.left‖ - ‖t.right‖)]

/-- Constructed simultaneous states for all finite amplification tests.
The multiplicative estimate follows separately by phase and real scaling. -/
theorem finiteRuan_exists_states_additive (n : ℕ) (hn : 0 < n)
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) (hF : ‖F‖ ≤ 1) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ (Matrix.trace P).re = 1 ∧ (Matrix.trace Q).re = 1 ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (a : Matrix (Fin n) κ ℂ) (b : Matrix κ (Fin n) ℂ)
        (X : Matrix (A × κ) (A × κ) ℂ), schattenFourSandwichNorm X ≤ 1 →
        2 * (F ((schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm
          (scalarBlockSandwich a b X))).re ≤
          (Matrix.trace (P * (a * a.conjTranspose))).re +
            (Matrix.trace (Q * (b.conjTranspose * b))).re := by
  let C := finiteRuanStateSpace (Fin n) ×ˢ finiteRuanStateSpace (Fin n)
  have hpoint : ∀ f ∈ finiteRuanStateTestCone F, ∃ x ∈ C, 0 ≤ f x := by
    rintro f ⟨t, rfl⟩
    obtain ⟨P, hP, Q, hQ, ht⟩ := finiteRuanStateTest_nonneg_somewhere hn F hF t
    exact ⟨(P, Q), ⟨hP, hQ⟩, ht⟩
  obtain ⟨⟨P, Q⟩, hPQ, hall⟩ := exists_nonneg_on_compact_convex_of_affine_cone C
    (finiteRuanStateSpace_isCompact.prod finiteRuanStateSpace_isCompact)
    (finiteRuanStateSpace_convex.prod finiteRuanStateSpace_convex)
    (finiteRuanStateTestCone F) (finiteRuanStateTestCone_zero F)
    (fun f _ => f.continuous_of_finiteDimensional) hpoint
  refine ⟨P, Q, hPQ.1.1, hPQ.2.1, hPQ.1.2, hPQ.2.2, ?_⟩
  intro κ _ _ a b X hX
  let t : FiniteRuanStateTest (A := A) n :=
    { index := κ
      left := a
      right := b
      matrix := X
      norm_le := hX }
  have ht := hall (finiteRuanStateTestAffine F t) (Set.mem_range_self t)
  rw [finiteRuanStateTestAffine_apply] at ht
  exact sub_nonneg.mp ht

/-- Two concrete matrix states dominate the functional simultaneously at every
finite amplification level.  Both states are constructed, including when the
base index type is empty; no invertibility of either state is asserted. -/
theorem finiteRuan_exists_states (n : ℕ) (hn : 0 < n)
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) (hF : ‖F‖ ≤ 1) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ (Matrix.trace P).re = 1 ∧ (Matrix.trace Q).re = 1 ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (a : Matrix (Fin n) κ ℂ) (b : Matrix κ (Fin n) ℂ)
        (X : Matrix (A × κ) (A × κ) ℂ),
        ‖F ((schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm
          (scalarBlockSandwich a b X))‖ ≤
          Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
            schattenFourSandwichNorm X *
              Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re := by
  obtain ⟨P, Q, hP, hQ, hPtrace, hQtrace, hdom⟩ :=
    finiteRuan_exists_states_additive n hn F hF
  refine ⟨P, Q, hP, hQ, hPtrace, hQtrace, ?_⟩
  intro κ _ _ a b X
  exact finiteRuan_multiplicative_of_additive (finiteRuanFunctionalMatrix F) P Q
    (hdom κ) a b X

end Parcet.Recovery
