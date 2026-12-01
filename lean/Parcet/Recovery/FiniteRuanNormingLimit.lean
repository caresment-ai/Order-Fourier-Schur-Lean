import Parcet.Recovery.FiniteRuanNormalization

/-!
# Removing the regularization cost in finite matrix dual norming

The state weights produce a genuinely contractive matrix of full scalar
functionals. Its reconstruction cost is 1 + epsilon times the matrix
size, which tends to one. This step uses only the concrete domination
and independently proved amplification norm formulas.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace Filter Topology
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

local instance ruanLimitOrder : PartialOrder (Matrix ι ι ℂ) := CStarAlgebra.spectralOrder _
local instance ruanLimitStarOrder : StarOrderedRing (Matrix ι ι ℂ) := CStarAlgebra.spectralOrderedRing _

theorem finiteRuan_dualTest_bound_of_stateDomination
    (F : NormedSpace.Dual ℂ (SchattenFourSandwichSpace A ι))
    (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (htrP : (Matrix.trace P).re = 1) (htrQ : (Matrix.trace Q).re = 1)
    (hdom : ∀ (a b : Matrix ι ι ℂ) (Z : Matrix (A × ι) (A × ι) ℂ),
      ‖F (schattenFourSandwichSpaceLinearEquiv.symm (scalarBlockSandwich a b Z))‖ ≤
        Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
          schattenFourSandwichNorm Z * Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re)
    (X : Matrix (A × ι) (A × ι) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (htest : ∀ Y : Matrix (A × ι) (A × ι) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤ C * finiteFourThirdSandwichNorm Y) :
    ‖F (schattenFourSandwichSpaceLinearEquiv.symm X)‖ ≤ C := by
  obtain ⟨Z, hZ⟩ := finiteSandwichFunctional_trace_representation F
  have hZdom : ∀ (a b : Matrix ι ι ℂ) (W : Matrix (A × ι) (A × ι) ℂ),
      ‖Matrix.trace (Z * scalarBlockSandwich a b W)‖ ≤
        Real.sqrt (Matrix.trace (P * (a * a.conjTranspose))).re *
          schattenFourSandwichNorm W * Real.sqrt (Matrix.trace (Q * (b.conjTranspose * b))).re := by
    intro a b W
    rw [← hZ]
    exact hdom a b W
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ‖F (schattenFourSandwichSpaceLinearEquiv.symm X)‖ ≤ C * (1 + ε * (Fintype.card ι : ℝ)) := by
    obtain ⟨H, hH, hHH, hPH⟩ := finiteRuan_exists_regularized_root P hP ε hε
    obtain ⟨K, hK, hKK, hQK⟩ := finiteRuan_exists_regularized_root Q hQ ε hε
    let Y := scalarBlockSandwich K⁻¹ H⁻¹ Z
    have hY : finiteFourThirdSandwichNorm Y ≤ 1 :=
      finiteRuan_normalized_fourThirdSandwichNorm_le_one Z P Q H K hH hK hPH hQK hZdom
    have hM : ‖finiteL1EntryAmplification Y X‖ ≤ C :=
      (htest Y).trans ((mul_le_mul_of_nonneg_left hY hC).trans_eq (mul_one C))
    have hcostH := finiteRuan_regularized_root_frobenius P H hH htrP ε hHH
    have hcostK := finiteRuan_regularized_root_frobenius Q K hK htrQ ε hKK
    have ht : 0 ≤ 1 + ε * (Fintype.card ι : ℝ) :=
      add_nonneg zero_le_one (mul_nonneg hε.le (Nat.cast_nonneg _))
    calc
      _ = ‖Matrix.trace (Z * X)‖ := congrArg norm (hZ X)
      _ = ‖Matrix.trace (scalarBlockSandwich K H Y * X)‖ := by
        rw [finiteRuan_normalized_reconstruction Z H K hH hK]
      _ ≤ ‖finiteL1EntryAmplification Y X‖ * Real.sqrt (frobeniusSq K) * Real.sqrt (frobeniusSq H) :=
        finiteL1TraceSandwich_le_amplification Y X K H
      _ ≤ C * Real.sqrt (frobeniusSq K) * Real.sqrt (frobeniusSq H) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = C * (1 + ε * (Fintype.card ι : ℝ)) := by
        rw [hcostK, hcostH, mul_assoc, Real.mul_self_sqrt ht]
  have hc : Continuous (fun ε : ℝ => C * (1 + ε * (Fintype.card ι : ℝ))) :=
    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
  have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_mul, add_zero, mul_one] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound ε hε

end Parcet.Recovery
