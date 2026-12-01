import Parcet.Recovery.SchattenFourMarginalFactorization
import Parcet.Recovery.LocalSchurSandwichNorm

/-!
# Equality of finite Schur norms on S4 and the sandwich space

The converse norm inequality follows from the proved marginal
factorization and scalar naturality. The equality holds at each finite
level, and hence for the actual suprema over finite levels. These are
identifications of the concrete spaces and maps already constructed.
-/

noncomputable section

namespace Parcet.Recovery

open Filter Topology

theorem schattenFour_naturalMap_bound_of_sandwich
    {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    (T : Matrix (A × ι) (A × ι) ℂ → Matrix (B × ι) (B × ι) ℂ)
    (D : ℝ) (hD : 0 ≤ D)
    (hnatural : ∀ (L R : Matrix ι ι ℂ) (X : Matrix (A × ι) (A × ι) ℂ),
      T (scalarBlockSandwich L R X) = scalarBlockSandwich L R (T X))
    (hbound : ∀ X, schattenFourSandwichNorm (T X) ≤ D * schattenFourSandwichNorm X)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFour (T X) ≤ D * schattenFour X := by
  classical
  have ht := ((partialTraceEighthWeight_normProduct_tendsto X).const_mul D).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let a := partialTraceLeftEighthWeight X δ
  let b := partialTraceRightEighthWeight X δ
  let U := partialTraceNormalizedFourth X δ
  have hU : schattenFourSandwichNorm (T U) ≤ D := by
    exact (hbound U).trans ((mul_le_mul_of_nonneg_left
      (partialTraceNormalizedFourth_sandwichNorm_le X hδ) hD).trans_eq (mul_one D))
  have hTX : T X = scalarBlockSandwich a b (T U) := by
    calc
      _ = T (scalarBlockSandwich a b U) :=
        congrArg T (partialTraceNormalizedFourth_reconstruction X hδ).symm
      _ = _ := hnatural a b U
  calc
    schattenFour (T X) = schattenFour (scalarBlockSandwich a b (T U)) := by rw [hTX]
    _ ≤ schattenFourSandwichNorm (T U) * schattenEight a * schattenEight b :=
      schattenFourSandwichNorm_bound (T U) a b
    _ ≤ D * schattenEight a * schattenEight b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU (schattenEight_nonneg a)) (schattenEight_nonneg b)
    _ = D * (schattenEight (partialTraceLeftEighthWeight X δ) *
        schattenEight (partialTraceRightEighthWeight X δ)) := by ring

variable {G A : Type*} [Group G] [Fintype A]

theorem finiteSectionSchurSandwichContinuous_opNorm_eq_schattenFour
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖finiteSectionSchurSandwichContinuous w a ι‖ = ‖localSchurAmplification w a ι‖ := by
  apply le_antisymm (finiteSectionSchurSandwichContinuous_opNorm_le_schattenFour w a ι)
  apply (finiteSectionSchurContinuous_opNorm_le_iff _ _ (norm_nonneg _)).mpr
  apply schattenFour_naturalMap_bound_of_sandwich
    (finiteSectionSchur (fun u : A × ι => w u.1) a)
    ‖finiteSectionSchurSandwichContinuous w a ι‖ (norm_nonneg _)
  · intro L R X
    exact finiteSectionSchur_scalarBlockSandwich w a L R X
  · exact (finiteSectionSchurSandwichContinuous_opNorm_le_iff w a ι
      (norm_nonneg _)).mp le_rfl

theorem localSchurSandwichAmplification_opNorm_eq_schattenFour
    (w : A → G) (a : G → ℂ) (ι : Type*) [Fintype ι] :
    ‖localSchurSandwichAmplification w a ι‖ = ‖localSchurAmplification w a ι‖ :=
  finiteSectionSchurSandwichContinuous_opNorm_eq_schattenFour w a ι

theorem localSchurSandwichAmplifiedNorm_eq_schattenFour (w : A → G) (a : G → ℂ) :
    localSchurSandwichAmplifiedNorm w a = localSchurAmplifiedNorm w a := by
  unfold localSchurSandwichAmplifiedNorm localSchurAmplifiedNorm
    localSchurSandwichNormValues localSchurNormValues
  simp_rw [localSchurSandwichAmplification_opNorm_eq_schattenFour]

theorem freeBallSchurSandwichAmplifiedNorm_eq_schattenFour
    {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) (a : FreeGroup α → ℂ) :
    freeBallSchurSandwichAmplifiedNorm N a = freeBallSchurAmplifiedNorm N a :=
  localSchurSandwichAmplifiedNorm_eq_schattenFour _ a

end Parcet.Recovery
