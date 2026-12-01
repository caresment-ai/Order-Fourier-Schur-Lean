import Parcet.GroupTrace.TracialL4SandwichNorm
import Parcet.GroupTrace.TracialL4CutExtension
import Parcet.Recovery.SchattenFourSandwich

/-!
# Direct extraction and recovery estimates in the S8 sandwich norms

The actual cut commutes with scalar matrix multiplication. Applying the
proved fourth-norm extraction and recovery inequalities to every scalar
test yields the corresponding sandwich estimates. In particular this
route can use the local Schur sandwich norm directly; it does not require
the converse Schatten factorization identity.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped BigOperators

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype α] in
/-- Literal rectangular naturality of the same Fourier cut used in D025. -/
theorem freeRegularCut_scalarSandwich (N : ℕ)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    freeRegularCut N (representedMatrix (representedScalarSandwich L R T)) =
      scalarBlockSandwich L R (freeRegularCut N (representedMatrix T)) := by
  classical
  ext u v
  simp only [freeRegularCut_apply, scalarBlockSandwich]
  by_cases h : WordCutNoCancellation u.1.val v.1.val
  · simp only [if_pos h]
    have hm := representedScalarSandwich_coefficient L R T (u.1.val * v.1.val⁻¹)
    rw [Matrix.mul_assoc] at hm
    have hc := congrFun (congrFun hm u.2) v.2
    simpa only [matrixFourierCoefficient, Matrix.mul_apply,
      Finset.mul_sum, mul_assoc] using hc
  · simp only [if_neg h, mul_zero, zero_mul, Finset.sum_const_zero]

omit [Fintype α] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem freeWordBallSchur_scalarBlockSandwich (N : ℕ) (a : FreeGroup α → ℂ)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ) :
    freeWordBallSchur N a (scalarBlockSandwich L R X) =
      scalarBlockSandwich L R (freeWordBallSchur N a X) :=
  finiteSectionSchur_scalarBlockSandwich (fun g : FreeWordBall α N => g.val) a L R X

/-- The recovery estimate before inserting any Schur bound. -/
theorem representedFreeSymbolOutput_recovery_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialFourthRoot (representedFreeSymbolOutput N a T) ≤
      Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFour (freeWordBallSchur N a (freeRegularCut N (representedMatrix T))) := by
  rw [representedFreeSymbolOutput_fourthRoot, freeWordPolynomialMatrix_fourthMoment]
  have hC : ∀ g, N < g.toWord.length →
      a g • matrixFourierCoefficient (representedMatrix T) g = 0 := by
    intro g hg
    rw [ha g hg, zero_smul]
  have h := freeWordGram_schattenFour_recovery N
    (fun g => a g • matrixFourierCoefficient (representedMatrix T) g) hC
  rw [freeWordCutMatrix_intertwining] at h
  exact h

/-- Extraction in the actual finite and represented sandwich norms. -/
theorem representedFreeCut_sandwichNorm_bound (N : ℕ)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    schattenFourSandwichNorm (freeRegularCut N (representedMatrix T)) ≤
      representedFreeCutL4Constant N *
        representedTracialL4SandwichNorm (representedTracialL4Inclusion T) := by
  apply schattenFourSandwichNorm_le _ _
    (mul_nonneg (representedFreeCutL4Constant_nonneg N)
      (representedTracialL4SandwichNorm_nonneg _))
  intro L R
  rw [← freeRegularCut_scalarSandwich]
  have ht := representedTracialL4SandwichNorm_bound (representedTracialL4Inclusion T) L R
  rw [representedTracialL4ScalarSandwich_inclusion, representedTracialL4Inclusion_norm] at ht
  calc
    schattenFour (freeRegularCut N (representedMatrix (representedScalarSandwich L R T))) ≤
        representedFreeCutL4Constant N *
          representedTracialFourthRoot (representedScalarSandwich L R T) :=
      represented_freeCut_schattenFour_bound N _
    _ ≤ representedFreeCutL4Constant N *
        (representedTracialL4SandwichNorm (representedTracialL4Inclusion T) *
          schattenEight L * schattenEight R) :=
      mul_le_mul_of_nonneg_left ht (representedFreeCutL4Constant_nonneg N)
    _ = _ := by ring

/-- Recovery in the sandwich norms, without a factorization hypothesis. -/
theorem representedFreeSymbolOutput_sandwichRecovery_bound
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTracialL4SandwichNorm
        (representedTracialL4Inclusion (representedFreeSymbolOutput N a T)) ≤
      Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFourSandwichNorm
          (freeWordBallSchur N a (freeRegularCut N (representedMatrix T))) := by
  apply representedTracialL4SandwichNorm_le _ _
    (mul_nonneg (Real.sqrt_nonneg _) (schattenFourSandwichNorm_nonneg _))
  intro L R
  rw [representedTracialL4ScalarSandwich_inclusion,
    ← representedFreeSymbolOutput_scalarSandwich N a ha,
    representedTracialL4Inclusion_norm]
  calc
    representedTracialFourthRoot
        (representedFreeSymbolOutput N a (representedScalarSandwich L R T)) ≤
      Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFour (freeWordBallSchur N a
          (freeRegularCut N (representedMatrix (representedScalarSandwich L R T)))) :=
      representedFreeSymbolOutput_recovery_bound N a ha _
    _ = Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        schattenFour (scalarBlockSandwich L R
          (freeWordBallSchur N a (freeRegularCut N (representedMatrix T)))) := by
      rw [freeRegularCut_scalarSandwich, freeWordBallSchur_scalarBlockSandwich]
    _ ≤ Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) *
        (schattenFourSandwichNorm
          (freeWordBallSchur N a (freeRegularCut N (representedMatrix T))) *
            schattenEight L * schattenEight R) :=
      mul_le_mul_of_nonneg_left (schattenFourSandwichNorm_bound _ L R) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Parcet.GroupTrace
