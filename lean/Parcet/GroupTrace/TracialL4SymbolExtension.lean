import Parcet.GroupTrace.FiniteSymbolMultiplier
import Parcet.GroupTrace.TracialL4L2Extension

/-!
# Finite-symbol multipliers on the tracial L4 completion

The polynomial output is complex linear for every symbol, before imposing a
support restriction. Transport that map to the existing tracial L4 core.
Under the finite-symbol Schur bound, its fourth-norm estimate gives a unique
continuous linear extension to the Banach completion, with the same explicit
constant and the expected action on all bounded represented operators.

The only support assumption concerns the symbol. The target is the same
tracial L4 completion already constructed; no external Lp or cb-norm
identification is used.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α ι : Type*} [Fintype α] [DecidableEq α]
variable [Fintype ι] [DecidableEq ι]

/-- The polynomial output is additive without any support restriction. -/
theorem representedFreeSymbolOutput_add
    (N : ℕ) (a : FreeGroup α → ℂ)
    (T U : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedFreeSymbolOutput (α := α) (ι := ι) N a (T + U) =
      representedFreeSymbolOutput (α := α) (ι := ι) N a T +
        representedFreeSymbolOutput (α := α) (ι := ι) N a U := by
  apply representedMatrix_injective
  simp only [representedFreeSymbolOutput_matrix, representedMatrix_add]
  ext i j
  simp [freeWordPolynomialMatrix, wordPolynomialMatrix, matrixFourierCoefficient,
    representedMatrix_add, Matrix.smul_apply, mul_add, add_smul, Finset.sum_add_distrib]

/-- The polynomial output is complex homogeneous without any support restriction. -/
theorem representedFreeSymbolOutput_smul
    (N : ℕ) (a : FreeGroup α → ℂ) (c : ℂ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedFreeSymbolOutput (α := α) (ι := ι) N a (c • T) =
      c • representedFreeSymbolOutput (α := α) (ι := ι) N a T := by
  apply representedMatrix_injective
  simp only [representedFreeSymbolOutput_matrix, representedMatrix_smul]
  ext i j
  simp [freeWordPolynomialMatrix, wordPolynomialMatrix, matrixFourierCoefficient,
    representedMatrix_smul, Matrix.smul_apply, Finset.smul_sum, smul_smul,
    mul_assoc, mul_left_comm]

/-- The finite polynomial multiplier as a linear map on the represented algebra. -/
def representedFreeSymbolLinear (N : ℕ) (a : FreeGroup α → ℂ) :
    matrixActionRange (G := FreeGroup α) (ι := ι) →ₗ[ℂ]
      matrixActionRange (G := FreeGroup α) (ι := ι) where
  toFun := representedFreeSymbolOutput (α := α) (ι := ι) N a
  map_add' := representedFreeSymbolOutput_add (α := α) (ι := ι) N a
  map_smul' c T := representedFreeSymbolOutput_smul N a c T

/-- Transport the algebraic multiplier to the copy carrying the tracial L4 norm. -/
def representedTracialL4SymbolLinear (N : ℕ) (a : FreeGroup α → ℂ) :
    representedTracialL4Core (FreeGroup α) ι →ₗ[ℂ]
      representedTracialL4Core (FreeGroup α) ι :=
  (WithLp.linearEquiv 4 ℂ
    (matrixActionRange (G := FreeGroup α) (ι := ι))).symm.toLinearMap.comp
      ((representedFreeSymbolLinear (α := α) (ι := ι) N a).comp
        (WithLp.linearEquiv 4 ℂ
          (matrixActionRange (G := FreeGroup α) (ι := ι))).toLinearMap)

/-- The existing polynomial bound is exactly the bound for the copied L4 norm. -/
theorem representedTracialL4SymbolLinear_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (X : representedTracialL4Core (FreeGroup α) ι) :
    ‖representedTracialL4SymbolLinear (α := α) (ι := ι) N a X‖ ≤
      (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D) * ‖X‖ := by
  let T := (WithLp.equiv 4
    (matrixActionRange (G := FreeGroup α) (ι := ι))) X
  change representedTracialFourthRoot
      (representedFreeSymbolOutput (α := α) (ι := ι) N a T) ≤
    Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D * representedTracialFourthRoot T
  exact representedFreeSymbolOutput_fourthRoot_bound N a ha D hD hSchur T

/-- The bounded map from the L4 core into its own completion. -/
def representedTracialL4SymbolCore
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z) :
    representedTracialL4Core (FreeGroup α) ι →L[ℂ]
      representedTracialL4Completion (G := FreeGroup α) (ι := ι) :=
  ((representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).toLinearMap.comp
    (representedTracialL4SymbolLinear (α := α) (ι := ι) N a)).mkContinuous
      (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D) (fun X => by
        change ‖representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)
          (representedTracialL4SymbolLinear (α := α) (ι := ι) N a X)‖ ≤ _
        rw [(representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).norm_map]
        exact representedTracialL4SymbolLinear_bound N a ha D hD hSchur X)

theorem representedTracialL4SymbolCore_apply
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (X : representedTracialL4Core (FreeGroup α) ι) :
    representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur X =
      representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)
        (representedTracialL4SymbolLinear (α := α) (ι := ι) N a X) := rfl

theorem representedTracialL4SymbolCore_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z) :
    ‖representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hD)
  intro X
  rw [representedTracialL4SymbolCore_apply,
    (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).norm_map]
  exact representedTracialL4SymbolLinear_bound N a ha D hD hSchur X

/-- The unique continuous finite-symbol multiplier on the tracial L4 completion. -/
def representedTracialL4Symbol
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z) :
    representedTracialL4Completion (G := FreeGroup α) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := FreeGroup α) (ι := ι) :=
  (representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur).extend
    (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).isometry.isUniformInducing

theorem representedTracialL4Symbol_core
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (X : representedTracialL4Core (FreeGroup α) ι) :
    representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur
        (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι) X) =
      representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur X :=
  ContinuousLinearMap.extend_eq
    (representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur)
    (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).isometry.isUniformInducing X

/-- Computation on every bounded represented operator, with no support condition on it. -/
theorem representedTracialL4Symbol_inclusion
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur
        (representedTracialL4Inclusion T) =
      representedTracialL4Inclusion
        (representedFreeSymbolOutput (α := α) (ι := ι) N a T) :=
  representedTracialL4Symbol_core (α := α) (ι := ι) N a ha D hD hSchur
    ((WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))).symm T)

/-- The completion preserves the explicit finite-symbol operator-norm bound. -/
theorem representedTracialL4Symbol_opNorm_le
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z) :
    ‖representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur‖ ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D := by
  have hext := ContinuousLinearMap.opNorm_extend_le
    (representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur)
    (representedTracialL4CoreToCompletion (G := FreeGroup α) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := FreeGroup α) (ι := ι))
    (N := 1) (fun X => by
      rw [NNReal.coe_one, one_mul]
      exact ((representedTracialL4CoreToCompletion
        (G := FreeGroup α) (ι := ι)).norm_map X).symm.le)
  have hnorm :
      ‖representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur‖ ≤
        ‖representedTracialL4SymbolCore (α := α) (ι := ι) N a ha D hD hSchur‖ := by
    simpa only [NNReal.coe_one, one_mul, representedTracialL4Symbol] using hext
  exact hnorm.trans
    (representedTracialL4SymbolCore_opNorm_le (α := α) (ι := ι) N a ha D hD hSchur)

theorem representedTracialL4Symbol_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    ‖representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur x‖ ≤
      (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * D) * ‖x‖ := by
  exact ((representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right
      (representedTracialL4Symbol_opNorm_le (α := α) (ι := ι) N a ha D hD hSchur)
      (norm_nonneg x))

/-- Agreement on the dense represented algebra determines the extension uniquely. -/
theorem representedTracialL4Symbol_unique
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hSchur :
      ∀ Z : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ,
        schattenFour (freeWordBallSchur N a Z) ≤ D * schattenFour Z)
    (A : representedTracialL4Completion (G := FreeGroup α) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := FreeGroup α) (ι := ι))
    (hA : ∀ T : matrixActionRange (G := FreeGroup α) (ι := ι),
      A (representedTracialL4Inclusion T) =
        representedTracialL4Inclusion
          (representedFreeSymbolOutput (α := α) (ι := ι) N a T)) :
    A = representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur := by
  apply DFunLike.coe_injective
  apply (representedTracialL4CoreToCompletion_dense
    (G := FreeGroup α) (ι := ι)).equalizer A.continuous
      (representedTracialL4Symbol (α := α) (ι := ι) N a ha D hD hSchur).continuous
  funext X
  let T := (WithLp.equiv 4 (matrixActionRange (G := FreeGroup α) (ι := ι))) X
  exact (hA T).trans
    (representedTracialL4Symbol_inclusion (α := α) (ι := ι) N a ha D hD hSchur T).symm

end Parcet.GroupTrace
