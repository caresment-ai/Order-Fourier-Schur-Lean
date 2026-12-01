import Parcet.Recovery.SchattenFourSpace
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Nondegeneracy of the real trace pairing on Hermitian matrices

Testing a Hermitian matrix against itself gives its actual Frobenius
square. Thus equality of all Hermitian real trace tests is genuine matrix
equality, including empty matrices.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery

variable {ι : Type*} [Fintype ι]

theorem hermitian_eq_zero_of_real_trace_tests
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian)
    (h : ∀ H : Matrix ι ι ℂ, H.IsHermitian → (Matrix.trace (H * M)).re = 0) : M = 0 := by
  apply (frobeniusSq_eq_zero_iff M).mp
  rw [frobeniusSq_eq_trace, hM.eq]
  exact h M hM

theorem hermitian_eq_of_real_trace_tests
    (M N : Matrix ι ι ℂ) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (h : ∀ H : Matrix ι ι ℂ, H.IsHermitian →
      (Matrix.trace (H * M)).re = (Matrix.trace (H * N)).re) : M = N := by
  apply sub_eq_zero.mp
  apply hermitian_eq_zero_of_real_trace_tests (M - N) (hM.sub hN)
  intro H hH
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, h H hH, sub_self]

end Parcet.Analysis
