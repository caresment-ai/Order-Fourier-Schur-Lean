import Parcet.Recovery.FiniteL1CbNorm
import Parcet.Analysis.EquivalentFunctionNorm

/-! # Finite matrix-functional norm and its proved equivalence bounds -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

theorem finiteL1CbNorm_le_operatorNorm (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbNorm Y ≤
      ((Fintype.card A : ℝ) * ‖finiteMatrixTraceCLM (σ := A × ι)‖) * ‖Y‖ := by
  calc
    finiteL1CbNorm Y ≤ (Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖ :=
      finiteL1CbNorm_uniform_bound Y
    _ ≤ (Fintype.card A : ℝ) * (‖finiteMatrixTraceCLM (σ := A × ι)‖ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left
        (traceDensityFunctional_norm_le (finiteMatrixTraceCLM (σ := A × ι)) Y)
        (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem exists_operatorNorm_le_finiteL1CbNorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Matrix (A × ι) (A × ι) ℂ,
      ‖Y‖ ≤ C * finiteL1CbNorm Y := by
  let L := finiteL1AmplificationDensityLinear (A := A) (ι := ι) (κ := Fin 1)
  have hL : Function.Injective L := finiteL1Amplification_finOne_injective
  obtain ⟨K, _, hK⟩ := (LinearMap.injective_iff_antilipschitz
    (𝕜 := ℂ) (E := Matrix (A × ι) (A × ι) ℂ)
    (F := Matrix (A × Fin 1) (A × Fin 1) ℂ →L[ℂ]
      Matrix (ι × Fin 1) (ι × Fin 1) ℂ) L).mp hL
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro Y
  exact (ZeroHomClass.bound_of_antilipschitz L hK Y).trans
    (mul_le_mul_of_nonneg_left (finiteL1Amplification_le_cbNorm Y 1) K.coe_nonneg)

def finiteL1CbNormData : EquivalentFunctionNorm (Matrix (A × ι) (A × ι) ℂ) where
  value := finiteL1CbNorm
  nonneg := finiteL1CbNorm_nonneg
  add_le := finiteL1CbNorm_add_le
  smul_eq := finiteL1CbNorm_smul
  eq_zero_iff := finiteL1CbNorm_eq_zero_iff
  bound_to := Classical.choose (exists_operatorNorm_le_finiteL1CbNorm (A := A) (ι := ι))
  bound_from := (Fintype.card A : ℝ) * ‖finiteMatrixTraceCLM (σ := A × ι)‖
  norm_le := (Classical.choose_spec
    (exists_operatorNorm_le_finiteL1CbNorm (A := A) (ι := ι))).2
  le_norm := finiteL1CbNorm_le_operatorNorm

end Parcet.Recovery
