import Parcet.Recovery.FiniteFullDualMatrixSpace
import Parcet.Recovery.SchurFourThirdNorm
import Parcet.Analysis.IsometricConjugation

/-!
# Literal Schur actions on the full canonical matrix dual

The density action is scalar entry multiplication. The functional action
is entrywise precomposition by the inverse-symbol scalar Schur map. The
proved onto identification intertwines them, so their operator norms and
cb suprema agree. The comparison with ordinary amplified S4/3 norms is
proved only in its justified direction here.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis
variable {G A : Type*} [Group G] [Fintype A] [DecidableEq A] {n : ℕ}

def finiteSectionSchurFourThirdSandwichLinear (w : A → G) (a : G → ℂ) (n : ℕ) :
    FiniteFourThirdSandwichSpace A n →ₗ[ℂ] FiniteFourThirdSandwichSpace A n where
  toFun Y := finiteFourThirdSandwichSpaceLinearEquiv.symm
    (finiteSectionSchur (fun u : A × Fin n => w u.1) a (finiteFourThirdSandwichSpaceLinearEquiv Y))
  map_add' Y Z := by
    apply finiteFourThirdSandwichSpaceLinearEquiv.injective
    ext i j
    simp [finiteSectionSchur, mul_add]
  map_smul' c Y := by
    apply finiteFourThirdSandwichSpaceLinearEquiv.injective
    ext i j
    simp [finiteSectionSchur, mul_left_comm]

def finiteSectionSchurFourThirdSandwich (w : A → G) (a : G → ℂ) (n : ℕ) :
    FiniteFourThirdSandwichSpace A n →L[ℂ] FiniteFourThirdSandwichSpace A n :=
  (finiteSectionSchurFourThirdSandwichLinear w a n).toContinuousLinearMap

@[simp] theorem finiteSectionSchurFourThirdSandwich_matrix (w : A → G) (a : G → ℂ)
    (Y : FiniteFourThirdSandwichSpace A n) :
    finiteFourThirdSandwichSpaceLinearEquiv (finiteSectionSchurFourThirdSandwich w a n Y) =
      finiteSectionSchur (fun u : A × Fin n => w u.1) a (finiteFourThirdSandwichSpaceLinearEquiv Y) := rfl

theorem finiteSectionSchur_fourThirdSandwich_bound (w : A → G) (a : G → ℂ)
    (Y : Matrix (A × Fin n) (A × Fin n) ℂ) :
    finiteFourThirdSandwichNorm (finiteSectionSchur (fun u : A × Fin n => w u.1) a Y) ≤
      ‖localSchurFourThirdAmplification w a (Fin n)‖ * finiteFourThirdSandwichNorm Y := by
  apply finiteFourThirdSandwichNorm_le _ _
    (mul_nonneg (norm_nonneg _) (finiteFourThirdSandwichNorm_nonneg Y))
  intro L R
  rw [← finiteSectionSchur_scalarBlockSandwich]
  have h := (localSchurFourThirdAmplification w a (Fin n)).le_opNorm
    (schattenFourThirdSpaceLinearEquiv.symm (scalarBlockSandwich L R Y))
  rw [schattenFourThirdSpace_norm_formula, schattenFourThirdSpace_norm_formula] at h
  change schattenFourThird (finiteSectionSchur (fun u : A × Fin n => w u.1) a
    (scalarBlockSandwich L R Y)) ≤ _ at h
  calc
    _ ≤ ‖localSchurFourThirdAmplification w a (Fin n)‖ *
        schattenFourThird (scalarBlockSandwich L R Y) := h
    _ ≤ ‖localSchurFourThirdAmplification w a (Fin n)‖ *
        (finiteFourThirdSandwichNorm Y * schattenEightThird L * schattenEightThird R) :=
      mul_le_mul_of_nonneg_left (finiteFourThirdSandwichNorm_bound Y L R) (norm_nonneg _)
    _ = _ := by ring

theorem finiteSectionSchurFourThirdSandwich_opNorm_le (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteSectionSchurFourThirdSandwich w a n‖ ≤ ‖localSchurFourThirdAmplification w a (Fin n)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro Y
  exact finiteSectionSchur_fourThirdSandwich_bound w a (finiteFourThirdSandwichSpaceLinearEquiv Y)

omit [DecidableEq A] in
theorem finiteSchattenFourBilinearFunctional_schur (w : A → G) (a : G → ℂ)
    (Y : Matrix A A ℂ) :
    finiteSchattenFourBilinearFunctional (finiteSectionSchur w a Y) =
      banachTranspose (finiteSectionSchurContinuous w (fun g => a g⁻¹))
        (finiteSchattenFourBilinearFunctional Y) := by
  ext X
  simp only [banachTranspose_apply, finiteSchattenFourBilinearFunctional_apply,
    finiteSectionSchurContinuous_matrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    finiteSectionSchur, mul_inv_rev, inv_inv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The scalar full-dual action is the actual Banach transpose, with its inverse symbol. -/
def finiteFullDualSchur (w : A → G) (a : G → ℂ) :
    NormedSpace.Dual ℂ (SchattenFourSpace A A) →L[ℂ] NormedSpace.Dual ℂ (SchattenFourSpace A A) :=
  banachTranspose (finiteSectionSchurContinuous w (fun g => a g⁻¹))

omit [DecidableEq A] in
theorem finiteFullDualSchur_coordinates (w : A → G) (a : G → ℂ)
    (Y : Matrix (A × Fin n) (A × Fin n) ℂ) (i j : Fin n) :
    finiteSchattenFourFullDualCoordinates
        (finiteSectionSchur (fun u : A × Fin n => w u.1) a Y) i j =
      finiteFullDualSchur w a (finiteSchattenFourFullDualCoordinates Y i j) := by
  change finiteSchattenFourBilinearFunctional (finiteSectionSchur w a (finiteBaseBlocks Y i j)) = _
  exact finiteSchattenFourBilinearFunctional_schur w a (finiteBaseBlocks Y i j)

/-- The Schur map on the entire matrix of scalar duals with its independently defined cb norm. -/
def finiteFullDualMatrixSchur (w : A → G) (a : G → ℂ) (n : ℕ) :
    FiniteFullDualMatrixSpace A n →L[ℂ] FiniteFullDualMatrixSpace A n :=
  isometricConjugate (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n))
    (finiteSectionSchurFourThirdSandwich w a n)

@[simp] theorem finiteFullDualMatrixSchur_equiv (w : A → G) (a : G → ℂ)
    (Y : FiniteFourThirdSandwichSpace A n) :
    finiteFullDualMatrixSchur w a n (finiteFourThirdFullDualMatrixEquiv Y) =
      finiteFourThirdFullDualMatrixEquiv (finiteSectionSchurFourThirdSandwich w a n Y) :=
  isometricConjugate_apply_image _ _ _

/-- The definition acts literally entrywise on arbitrary full-dual matrices. -/
theorem finiteFullDualMatrixSchur_entry (w : A → G) (a : G → ℂ)
    (Y : FiniteFullDualMatrixSpace A n) (i j : Fin n) :
    finiteFullDualMatrixSpaceLinearEquiv (finiteFullDualMatrixSchur w a n Y) i j =
      finiteFullDualSchur w a (finiteFullDualMatrixSpaceLinearEquiv Y i j) := by
  obtain ⟨Z, rfl⟩ := (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).surjective Y
  rw [finiteFullDualMatrixSchur_equiv]
  simp only [finiteFourThirdFullDualMatrixEquiv_coordinates,
    finiteSectionSchurFourThirdSandwich_matrix, Matrix.transpose_apply]
  exact finiteFullDualSchur_coordinates w a _ j i

theorem finiteFullDualMatrixSchur_opNorm (w : A → G) (a : G → ℂ) (n : ℕ) :
    ‖finiteFullDualMatrixSchur w a n‖ = ‖finiteSectionSchurFourThirdSandwich w a n‖ :=
  isometricConjugate_norm _ _

/-- The actual cb norm of the Schur action on the canonical dual matrix family. -/
def finiteFullDualSchurCbNorm (w : A → G) (a : G → ℂ) : ℝ :=
  sSup (Set.range (fun n : ℕ => ‖finiteFullDualMatrixSchur w a n‖))

def finiteFourThirdSchurCbNorm (w : A → G) (a : G → ℂ) : ℝ :=
  sSup (Set.range (fun n : ℕ => ‖finiteSectionSchurFourThirdSandwich w a n‖))

theorem finiteFullDualSchurCbNorm_eq (w : A → G) (a : G → ℂ) :
    finiteFullDualSchurCbNorm w a = finiteFourThirdSchurCbNorm w a := by
  unfold finiteFullDualSchurCbNorm finiteFourThirdSchurCbNorm
  simp only [finiteFullDualMatrixSchur_opNorm]

theorem finiteFourThirdSchurCbValues_bddAbove (w : A → G) (a : G → ℂ) :
    BddAbove (Set.range (fun n : ℕ => ‖finiteSectionSchurFourThirdSandwich w a n‖)) := by
  refine ⟨localSchurAmplifiedNorm w a, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (finiteSectionSchurFourThirdSandwich_opNorm_le w a n).trans
    ((localSchurFourThirdAmplification_opNorm_eq w a (Fin n)).trans_le
      (localSchurAmplification_opNorm_le w a n))

theorem finiteFourThirdSchurCbNorm_le_tracial (w : A → G) (a : G → ℂ) :
    finiteFourThirdSchurCbNorm w a ≤ localSchurFourThirdAmplifiedNorm w a := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  rw [localSchurFourThirdAmplifiedNorm_eq]
  exact (finiteSectionSchurFourThirdSandwich_opNorm_le w a n).trans
    ((localSchurFourThirdAmplification_opNorm_eq w a (Fin n)).trans_le
      (localSchurAmplification_opNorm_le w a n))

end Parcet.Recovery
