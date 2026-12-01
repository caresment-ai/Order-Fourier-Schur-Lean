import Parcet.GroupTrace.ConcreteCutInterpolation
import Parcet.GroupTrace.WordPolynomialTrace
import Parcet.Recovery.WordCutSchattenFour

/-!
# Finite-symbol multipliers on the bounded represented algebra

The input is any bounded represented matrix. A symbol supported on the free
ball gives a finite polynomial output, whose global Fourier coefficients are
the symbol times those of the input. Recovery, Schur intertwining and the
concrete fourth-moment extraction yield the explicit multiplier bound.

All fourth moments use the existing unnormalized matrix trace. The Schur
constant is stated at the same finite amplification. No completed-space
extension or canonical completely bounded norm identification is asserted.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

section Transport

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Transport a bounded matrix into the represented algebra and recover it exactly. -/
@[simp] theorem representedMatrix_matrixActionCStarEquiv_ofMatrix
    (X : Matrix ι ι (groupVonNeumann G)) :
    representedMatrix
      ((matrixActionCStarEquiv (G := G) (ι := ι))
        (CStarMatrix.ofMatrix X)) = X := by
  unfold representedMatrix
  rw [StarAlgEquiv.symm_apply_apply]
  rfl

end Transport

section FiniteSymbol

variable {α ι : Type*} [Fintype α] [DecidableEq α]
variable [Fintype ι] [DecidableEq ι]

/-- The output polynomial satisfies the D025 bound for an arbitrary bounded input.
Only the symbol, and consequently the output coefficients, have finite support. -/
theorem represented_freeSymbol_fourthRoot_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    Real.sqrt (Real.sqrt
      (matrixTracialFourthMoment
        (freeWordPolynomialMatrix N
          (fun g => a g • matrixFourierCoefficient (representedMatrix T) g)))) ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D *
        representedTracialFourthRoot T := by
  let C : FreeGroup α → Matrix ι ι ℂ :=
    matrixFourierCoefficient (representedMatrix T)
  have hC : ∀ g, N < g.toWord.length → a g • C g = 0 := by
    intro g hg
    rw [ha g hg, zero_smul]
  calc
    Real.sqrt (Real.sqrt
        (matrixTracialFourthMoment
          (freeWordPolynomialMatrix N (fun g => a g • C g)))) =
        Real.sqrt (Real.sqrt
          (freeWordPolynomialFourthMoment N (fun g => a g • C g))) := by
      rw [freeWordPolynomialMatrix_fourthMoment]
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFour
          (wordGramCutMatrix
            (fun g : FreeGroup α => g.toWord.length ≤ N)
            WordCutNoCancellation (fun g => a g • C g)) :=
      freeWordGram_schattenFour_recovery N (fun g => a g • C g) hC
    _ = Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFour
          (freeWordBallSchur N a (freeRegularCut N (representedMatrix T))) := by
      rw [freeWordCutMatrix_intertwining]
      rfl
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        (D * schattenFour (freeRegularCut N (representedMatrix T))) :=
      mul_le_mul_of_nonneg_left (hSchur _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        (D * (Real.sqrt 2 * Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
          representedTracialFourthRoot T)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (represented_freeCut_schattenFour_bound N T) hD)
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 *
        Real.sqrt 2 * D * representedTracialFourthRoot T := by ring
    _ = Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt 2 * D *
        representedTracialFourthRoot T := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D *
        representedTracialFourthRoot T := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- The finite polynomial output, as an element of the same represented algebra.
Without a support assumption this definition uses the symbol restricted to B_N. -/
def representedFreeSymbolOutput
    (N : ℕ) (a : FreeGroup α → ℂ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    matrixActionRange (G := FreeGroup α) (ι := ι) :=
  (matrixActionCStarEquiv (G := FreeGroup α) (ι := ι))
    (CStarMatrix.ofMatrix
      (freeWordPolynomialMatrix N
        (fun g => a g • matrixFourierCoefficient (representedMatrix T) g)))

/-- Recover the concrete polynomial matrix from its represented output. -/
@[simp] theorem representedFreeSymbolOutput_matrix
    (N : ℕ) (a : FreeGroup α → ℂ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedMatrix (representedFreeSymbolOutput (α := α) (ι := ι) N a T) =
      freeWordPolynomialMatrix N
        (fun g => a g • matrixFourierCoefficient (representedMatrix T) g) := by
  unfold representedFreeSymbolOutput
  exact representedMatrix_matrixActionCStarEquiv_ofMatrix _

/-- A supported symbol gives the exact multiplier coefficients at every group element. -/
theorem representedFreeSymbolOutput_coefficient
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι))
    (g : FreeGroup α) :
    matrixFourierCoefficient
      (representedMatrix (representedFreeSymbolOutput (α := α) (ι := ι) N a T)) g =
      a g • matrixFourierCoefficient (representedMatrix T) g := by
  rw [representedFreeSymbolOutput_matrix]
  apply matrixFourierCoefficient_wordPolynomialMatrix
  intro z hz
  rw [ha z (Nat.lt_of_not_ge hz), zero_smul]

/-- The support restriction belongs to the output, even when the input has infinite support. -/
theorem representedFreeSymbolOutput_coefficient_zero_of_outside
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι))
    (g : FreeGroup α) (hg : N < g.toWord.length) :
    matrixFourierCoefficient
      (representedMatrix (representedFreeSymbolOutput (α := α) (ι := ι) N a T)) g = 0 := by
  rw [representedFreeSymbolOutput_coefficient N a ha T g, ha g hg, zero_smul]

/-- The represented multiplier intertwines the actual cut with the finite Schur action. -/
theorem representedFreeSymbolOutput_cut
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    freeRegularCut N
        (representedMatrix (representedFreeSymbolOutput (α := α) (ι := ι) N a T)) =
      freeWordBallSchur N a (freeRegularCut N (representedMatrix T)) := by
  have hcoeff :
      matrixFourierCoefficient
        (representedMatrix (representedFreeSymbolOutput (α := α) (ι := ι) N a T)) =
        fun g => a g • matrixFourierCoefficient (representedMatrix T) g :=
    funext (representedFreeSymbolOutput_coefficient N a ha T)
  unfold freeRegularCut
  rw [hcoeff]
  exact freeWordCutMatrix_intertwining N a
    (matrixFourierCoefficient (representedMatrix T))

/-- The represented fourth-root size is exactly that of the concrete output polynomial. -/
theorem representedFreeSymbolOutput_fourthRoot
    (N : ℕ) (a : FreeGroup α → ℂ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialFourthRoot
        (representedFreeSymbolOutput (α := α) (ι := ι) N a T) =
      Real.sqrt (Real.sqrt
        (matrixTracialFourthMoment
          (freeWordPolynomialMatrix N
            (fun g => a g • matrixFourierCoefficient (representedMatrix T) g)))) := by
  rw [representedTracialFourthRoot, representedTracialFourthPower_eq_energy,
    representedFreeSymbolOutput_matrix, matrixTracialFourthMoment_eq_energy]

/-- The finite-symbol bound on the bounded represented algebra, with arbitrary input. -/
theorem representedFreeSymbolOutput_fourthRoot_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialFourthRoot
        (representedFreeSymbolOutput (α := α) (ι := ι) N a T) ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D *
        representedTracialFourthRoot T := by
  rw [representedFreeSymbolOutput_fourthRoot]
  exact represented_freeSymbol_fourthRoot_bound N a ha D hD hSchur T

end FiniteSymbol

end Parcet.GroupTrace
