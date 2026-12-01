import Parcet.Recovery.FiniteL1ScalarBound

/-! # The independent finite predual matrix norm

The matrix norm is the supremum of the operator norms of the actual
amplifications of the trace-density map. The base index A is fixed;
only the external matrix index is amplified.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators Matrix.L2OpNorm

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

def finiteL1AmplificationDensityLinear {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Matrix (A × ι) (A × ι) ℂ →ₗ[ℂ]
      (Matrix (A × κ) (A × κ) ℂ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ) where
  toFun := finiteL1Amplification
  map_add' Y Z := by
    ext X u v
    simp only [finiteL1Amplification_apply, finiteL1EntryAmplification_apply,
      ContinuousLinearMap.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c Y := by
    ext X u v
    simp only [finiteL1Amplification_apply, finiteL1EntryAmplification_apply,
      ContinuousLinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem finiteL1Amplification_finOne_injective :
    Function.Injective (finiteL1Amplification (A := A) (ι := ι) (κ := Fin 1)) := by
  intro Y Z h
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  have he := congrArg
    (fun f : Matrix (A × Fin 1) (A × Fin 1) ℂ →L[ℂ]
        Matrix (ι × Fin 1) (ι × Fin 1) ℂ =>
      f (Matrix.stdBasisMatrix (b, 0) (a, 0) 1) (j, 0) (i, 0)) h
  simpa [finiteL1Amplification_apply, finiteL1EntryAmplification_apply,
    Matrix.stdBasisMatrix, Prod.mk.injEq, ite_and, eq_comm] using he

def finiteL1CbNorm (Y : Matrix (A × ι) (A × ι) ℂ) : ℝ :=
  sSup (Set.range (fun k : ℕ => ‖finiteL1Amplification (κ := Fin k) Y‖))

theorem finiteL1Amplifications_bddAbove (Y : Matrix (A × ι) (A × ι) ℂ) :
    BddAbove (Set.range (fun k : ℕ => ‖finiteL1Amplification (κ := Fin k) Y‖)) := by
  refine ⟨(Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖, ?_⟩
  rintro r ⟨k, rfl⟩
  exact finiteL1Amplification_uniform_bound Y

theorem finiteL1Amplification_le_cbNorm (Y : Matrix (A × ι) (A × ι) ℂ) (k : ℕ) :
    ‖finiteL1Amplification (κ := Fin k) Y‖ ≤ finiteL1CbNorm Y :=
  le_csSup (finiteL1Amplifications_bddAbove Y) (Set.mem_range_self k)

theorem finiteL1CbNorm_nonneg (Y : Matrix (A × ι) (A × ι) ℂ) :
    0 ≤ finiteL1CbNorm Y :=
  (norm_nonneg (finiteL1Amplification (κ := Fin 0) Y)).trans
    (finiteL1Amplification_le_cbNorm Y 0)

theorem finiteL1CbNorm_le_iff (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) :
    finiteL1CbNorm Y ≤ K ↔ ∀ k : ℕ, ‖finiteL1Amplification (κ := Fin k) Y‖ ≤ K := by
  constructor
  · intro h k
    exact (finiteL1Amplification_le_cbNorm Y k).trans h
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro r ⟨k, rfl⟩
    exact h k

theorem finiteL1CbNorm_uniform_bound (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbNorm Y ≤ (Fintype.card A : ℝ) * ‖finiteTraceDensityFunctional Y‖ := by
  apply (finiteL1CbNorm_le_iff Y _).mpr
  intro k
  exact finiteL1Amplification_uniform_bound Y

theorem finiteL1CbNorm_zero : finiteL1CbNorm (0 : Matrix (A × ι) (A × ι) ℂ) = 0 := by
  apply le_antisymm _ (finiteL1CbNorm_nonneg _)
  apply (finiteL1CbNorm_le_iff _ _).mpr
  intro k
  change ‖finiteL1AmplificationDensityLinear (A := A) (ι := ι) (κ := Fin k) 0‖ ≤ 0
  rw [map_zero]
  exact ContinuousLinearMap.opNorm_zero.le

theorem finiteL1CbNorm_eq_zero_iff (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbNorm Y = 0 ↔ Y = 0 := by
  constructor
  · intro h
    have hz : finiteL1Amplification (κ := Fin 1) Y = 0 := by
      apply (ContinuousLinearMap.opNorm_zero_iff (finiteL1Amplification (κ := Fin 1) Y)).mp
      exact le_antisymm ((finiteL1Amplification_le_cbNorm Y 1).trans h.le)
        (norm_nonneg (finiteL1Amplification (κ := Fin 1) Y))
    apply finiteL1Amplification_finOne_injective
    exact hz.trans (finiteL1AmplificationDensityLinear (A := A) (ι := ι) (κ := Fin 1)).map_zero.symm
  · rintro rfl
    exact finiteL1CbNorm_zero

theorem finiteL1CbNorm_add_le (Y Z : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbNorm (Y + Z) ≤ finiteL1CbNorm Y + finiteL1CbNorm Z := by
  apply (finiteL1CbNorm_le_iff _ _).mpr
  intro k
  change ‖finiteL1AmplificationDensityLinear (κ := Fin k) (Y + Z)‖ ≤ _
  rw [map_add]
  exact (ContinuousLinearMap.opNorm_add_le
    (finiteL1Amplification (κ := Fin k) Y) (finiteL1Amplification (κ := Fin k) Z)).trans
    (add_le_add (finiteL1Amplification_le_cbNorm Y k) (finiteL1Amplification_le_cbNorm Z k))

theorem finiteL1CbNorm_smul_le (c : ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbNorm (c • Y) ≤ ‖c‖ * finiteL1CbNorm Y := by
  apply (finiteL1CbNorm_le_iff _ _).mpr
  intro k
  change ‖finiteL1AmplificationDensityLinear (κ := Fin k) (c • Y)‖ ≤ _
  rw [map_smul]
  exact ((finiteL1Amplification (κ := Fin k) Y).opNorm_smul_le c).trans
    (mul_le_mul_of_nonneg_left (finiteL1Amplification_le_cbNorm Y k) (norm_nonneg c))

theorem finiteL1CbNorm_smul (c : ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteL1CbNorm (c • Y) = ‖c‖ * finiteL1CbNorm Y := by
  apply le_antisymm (finiteL1CbNorm_smul_le c Y)
  by_cases hc : c = 0
  · subst c
    simpa only [norm_zero, zero_mul] using finiteL1CbNorm_nonneg ((0 : ℂ) • Y)
  · have hb := finiteL1CbNorm_smul_le c⁻¹ (c • Y)
    rw [inv_smul_smul₀ hc, norm_inv] at hb
    calc
      ‖c‖ * finiteL1CbNorm Y ≤ ‖c‖ * (‖c‖⁻¹ * finiteL1CbNorm (c • Y)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg c)
      _ = finiteL1CbNorm (c • Y) := by
        rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

end Parcet.Recovery
