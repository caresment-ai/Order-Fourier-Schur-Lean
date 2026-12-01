import Parcet.Recovery.FiniteFullDualMatrixNorm

/-!
# Complete finite spaces carrying the canonical matrix dual norm

Both carriers use separately proved norms. The density carrier has the
literal S8/3-weighted S4/3 supremum, whereas the functional carrier has
the cb supremum on the independent quarter Calderón quotients. Their
surjective isometry identifies every matrix of full scalar functionals.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis
variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

def finiteFourThirdSandwichNormData : EquivalentFunctionNorm (SchattenFourThirdSpace (A × Fin n)) where
  value Y := finiteFourThirdSandwichNorm (schattenFourThirdSpaceLinearEquiv Y)
  nonneg Y := finiteFourThirdSandwichNorm_nonneg _
  add_le Y Z := finiteFourThirdSandwichNorm_add_le _ _
  smul_eq c Y := finiteFourThirdSandwichNorm_smul c _
  eq_zero_iff Y := by
    rw [finiteFourThirdSandwichNorm_eq_zero_iff]
    exact (schattenFourThirdSpaceLinearEquiv (A := A × Fin n)).map_eq_zero_iff
  bound_to := schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) ^ 2
  bound_from := 1
  norm_le Y := by
    rw [schattenFourThirdSpace_norm_formula]
    simpa only [mul_comm] using
      schattenFourThird_le_finiteFourThirdSandwichNorm (schattenFourThirdSpaceLinearEquiv Y)
  le_norm Y := by
    rw [one_mul, schattenFourThirdSpace_norm_formula]
    exact finiteFourThirdSandwichNorm_le_schattenFourThird _

abbrev FiniteFourThirdSandwichSpace (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) :=
  FunctionNormSpace (finiteFourThirdSandwichNormData (A := A) (n := n))

def finiteFourThirdSandwichSpaceEquiv :
    FiniteFourThirdSandwichSpace A n ≃L[ℂ] SchattenFourThirdSpace (A × Fin n) :=
  functionNormSpaceEquiv (finiteFourThirdSandwichNormData (A := A) (n := n))

def finiteFourThirdSandwichSpaceLinearEquiv :
    FiniteFourThirdSandwichSpace A n ≃ₗ[ℂ] Matrix (A × Fin n) (A × Fin n) ℂ :=
  (finiteFourThirdSandwichSpaceEquiv (A := A) (n := n)).toLinearEquiv.trans
    schattenFourThirdSpaceLinearEquiv

@[simp] theorem finiteFourThirdSandwichSpace_norm (Y : FiniteFourThirdSandwichSpace A n) :
    ‖Y‖ = finiteFourThirdSandwichNorm (finiteFourThirdSandwichSpaceLinearEquiv Y) := rfl

instance finiteFourThirdSandwichSpaceComplete : CompleteSpace (FiniteFourThirdSandwichSpace A n) := by
  letI := schattenFourThirdSpace_complete (A := A × Fin n)
  exact functionNormSpaceCompleteSpace _

instance finiteFourThirdSandwichSpaceFiniteDimensional :
    FiniteDimensional ℂ (FiniteFourThirdSandwichSpace A n) :=
  FiniteDimensional.of_injective (finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n)).toLinearMap
    (finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n)).injective

/-- All matrices of full scalar S4 functionals with their independently defined cb norm. -/
abbrev FiniteFullDualMatrixSpace (A : Type*) [Fintype A] (n : ℕ) :=
  WithLp 0 (Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A)))

instance finiteFullDualMatrixSpaceNorm : Norm (FiniteFullDualMatrixSpace A n) where
  norm Y := finiteFullDualMatrixNorm
    ((WithLp.equiv 0 (Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A)))) Y)

private def finiteFullDualMatrixSpaceCore : NormedSpace.Core ℂ (FiniteFullDualMatrixSpace A n) where
  norm_nonneg _Y := finiteFullDualMatrixNorm_nonneg _
  norm_smul c _Y := finiteFullDualMatrixNorm_smul c _
  norm_triangle _Y _Z := finiteFullDualMatrixNorm_add_le _ _
  norm_eq_zero_iff _Y := finiteFullDualMatrixNorm_eq_zero_iff _

instance finiteFullDualMatrixSpaceNormedAddCommGroup :
    NormedAddCommGroup (FiniteFullDualMatrixSpace A n) :=
  NormedAddCommGroup.ofCore (finiteFullDualMatrixSpaceCore (A := A) (n := n))

instance finiteFullDualMatrixSpaceNormedSpace : NormedSpace ℂ (FiniteFullDualMatrixSpace A n) :=
  NormedSpace.ofCore (finiteFullDualMatrixSpaceCore (A := A) (n := n))

def finiteFullDualMatrixSpaceLinearEquiv :
    FiniteFullDualMatrixSpace A n ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) (NormedSpace.Dual ℂ (SchattenFourSpace A A)) :=
  WithLp.linearEquiv 0 ℂ _

@[simp] theorem finiteFullDualMatrixSpace_norm (Y : FiniteFullDualMatrixSpace A n) :
    ‖Y‖ = finiteFullDualMatrixNorm (finiteFullDualMatrixSpaceLinearEquiv Y) := rfl

/-- The onto isometry retains the explicit transposition of density coordinates. -/
def finiteFourThirdFullDualMatrixEquiv :
    FiniteFourThirdSandwichSpace A n ≃ₗᵢ[ℂ] FiniteFullDualMatrixSpace A n where
  toLinearEquiv :=
    (((finiteFourThirdSandwichSpaceLinearEquiv (A := A) (n := n)).trans
      finiteSchattenFourFullDualCoordinates).trans
        (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ _)).trans
          (finiteFullDualMatrixSpaceLinearEquiv (A := A) (n := n)).symm
  norm_map' Y := finiteFullDualMatrixNorm_transposed_coordinates
    (finiteFourThirdSandwichSpaceLinearEquiv Y)

@[simp] theorem finiteFourThirdFullDualMatrixEquiv_coordinates (Y : FiniteFourThirdSandwichSpace A n) :
    finiteFullDualMatrixSpaceLinearEquiv (finiteFourThirdFullDualMatrixEquiv Y) =
      (finiteSchattenFourFullDualCoordinates (finiteFourThirdSandwichSpaceLinearEquiv Y)).transpose := rfl

instance finiteFullDualMatrixSpaceComplete : CompleteSpace (FiniteFullDualMatrixSpace A n) :=
  (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).toIsometryEquiv.completeSpace_iff.mp inferInstance

instance finiteFullDualMatrixSpaceFiniteDimensional :
    FiniteDimensional ℂ (FiniteFullDualMatrixSpace A n) :=
  FiniteDimensional.of_injective (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).symm.toLinearMap
    (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).symm.injective

end Parcet.Recovery
