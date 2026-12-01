import Parcet.Recovery.SchurConjugation
import Parcet.Analysis.BanachTranspose

/-!
# Finite trace-dual Schatten-four-thirds spaces

The carrier is an ordinary complex matrix space, equipped with the exact
norm of its sesquilinear trace functional on the concrete S4 space.
Every S4 functional has a matrix representative. The Schur action on
this matrix carrier is therefore isometrically the conjugate-symbol
Banach transpose. Its fractional-moment identification is developed in
the companion formula module.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators
open Parcet.Analysis

variable {A : Type*} [Fintype A]

def schattenFourTraceFunctionalLinear (Y : Matrix A A ℂ) :
    SchattenFourSpace A A →ₗ[ℂ] ℂ where
  toFun X := Matrix.trace (schattenFourSpaceLinearEquiv X * Y.conjTranspose)
  map_add' X Z := by simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by simp [Matrix.smul_mul, Matrix.trace_smul]

/-- The actual sesquilinear trace functional on finite S4. -/
def schattenFourTraceFunctional (Y : Matrix A A ℂ) :
    NormedSpace.Dual ℂ (SchattenFourSpace A A) :=
  LinearMap.toContinuousLinearMap (schattenFourTraceFunctionalLinear Y)

theorem schattenFourTraceFunctional_apply (Y : Matrix A A ℂ)
    (X : SchattenFourSpace A A) :
    schattenFourTraceFunctional Y X =
      Matrix.trace (schattenFourSpaceLinearEquiv X * Y.conjTranspose) := rfl

theorem schattenFourTraceFunctional_sum (Y : Matrix A A ℂ)
    (X : SchattenFourSpace A A) :
    schattenFourTraceFunctional Y X =
      ∑ i, ∑ j, schattenFourSpaceLinearEquiv X i j * star (Y i j) := by
  simp only [schattenFourTraceFunctional_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem schattenFourTraceFunctional_zero :
    schattenFourTraceFunctional (0 : Matrix A A ℂ) = 0 := by
  ext X
  simp [schattenFourTraceFunctional_apply]

theorem schattenFourTraceFunctional_add (Y Z : Matrix A A ℂ) :
    schattenFourTraceFunctional (Y + Z) =
      schattenFourTraceFunctional Y + schattenFourTraceFunctional Z := by
  ext X
  simp [schattenFourTraceFunctional_apply, Matrix.mul_add, Matrix.trace_add]

theorem schattenFourTraceFunctional_smul (c : ℂ) (Y : Matrix A A ℂ) :
    schattenFourTraceFunctional (c • Y) = star c • schattenFourTraceFunctional Y := by
  ext X
  simp [schattenFourTraceFunctional_apply, Matrix.mul_smul, Matrix.trace_smul]

theorem schattenFourTraceFunctional_sub (Y Z : Matrix A A ℂ) :
    schattenFourTraceFunctional (Y - Z) =
      schattenFourTraceFunctional Y - schattenFourTraceFunctional Z := by
  ext X
  simp [schattenFourTraceFunctional_apply, Matrix.mul_sub, Matrix.trace_sub]

theorem schattenFourTraceFunctional_injective :
    Function.Injective (schattenFourTraceFunctional (A := A)) := by
  intro Y Z h
  have hz : schattenFourTraceFunctional (Y - Z) = 0 := by
    rw [schattenFourTraceFunctional_sub, h, sub_self]
  have ht := congrArg
    (fun f : NormedSpace.Dual ℂ (SchattenFourSpace A A) =>
      (f ((schattenFourSpaceLinearEquiv (ι := A) (κ := A)).symm (Y - Z))).re) hz
  have hf : frobeniusSq (Y - Z) = 0 := by
    rw [frobeniusSq_eq_trace]
    exact ht
  exact sub_eq_zero.mp ((frobeniusSq_eq_zero_iff _).mp hf)

theorem schattenFourTraceFunctional_surjective :
    Function.Surjective (schattenFourTraceFunctional (A := A)) := by
  classical
  intro f
  let E := schattenFourSpaceLinearEquiv (ι := A) (κ := A)
  let Y : Matrix A A ℂ := fun i j => star (f (E.symm (Matrix.stdBasisMatrix i j 1)))
  refine ⟨Y, ?_⟩
  ext X
  rw [schattenFourTraceFunctional_sum]
  have hX : X = ∑ i, ∑ j, (E X i j) • E.symm (Matrix.stdBasisMatrix i j 1) := by
    apply E.injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    simpa only [Matrix.smul_stdBasisMatrix, smul_eq_mul, mul_one] using
      (Matrix.matrix_eq_sum_stdBasisMatrix (E X))
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Y, star_star, smul_eq_mul]
  rfl

/-- A separate matrix carrier; its norm is the trace-functional norm above. -/
abbrev SchattenFourThirdSpace (A : Type*) := WithLp (4 / 3) (Matrix A A ℂ)

noncomputable instance schattenFourThirdSpaceNorm : Norm (SchattenFourThirdSpace A) where
  norm X := ‖schattenFourTraceFunctional ((WithLp.equiv (4 / 3) (Matrix A A ℂ)) X)‖

private def schattenFourThirdSpaceNormCore : NormedSpace.Core ℂ (SchattenFourThirdSpace A) where
  norm_nonneg X := norm_nonneg
    (schattenFourTraceFunctional ((WithLp.equiv (4 / 3) (Matrix A A ℂ)) X))
  norm_smul c X := by
    change ‖schattenFourTraceFunctional (c • (WithLp.equiv (4 / 3) (Matrix A A ℂ)) X)‖ =
      ‖c‖ * ‖schattenFourTraceFunctional ((WithLp.equiv (4 / 3) (Matrix A A ℂ)) X)‖
    rw [schattenFourTraceFunctional_smul]
    exact (norm_smul (star c)
      (schattenFourTraceFunctional ((WithLp.equiv (4 / 3) (Matrix A A ℂ)) X))).trans
        (by rw [norm_star])
  norm_triangle X Y := by
    change ‖schattenFourTraceFunctional
      ((WithLp.equiv (4 / 3) (Matrix A A ℂ)) X +
        (WithLp.equiv (4 / 3) (Matrix A A ℂ)) Y)‖ ≤ _
    rw [schattenFourTraceFunctional_add]
    exact norm_add_le _ _
  norm_eq_zero_iff X := by
    change ‖schattenFourTraceFunctional ((WithLp.equiv (4 / 3) (Matrix A A ℂ)) X)‖ = 0 ↔
      (WithLp.equiv (4 / 3) (Matrix A A ℂ)) X = 0
    rw [norm_eq_zero]
    constructor
    · intro h
      apply schattenFourTraceFunctional_injective
      rw [h, schattenFourTraceFunctional_zero]
    · intro h
      rw [h, schattenFourTraceFunctional_zero]

noncomputable instance schattenFourThirdSpaceNormedAddCommGroup :
    NormedAddCommGroup (SchattenFourThirdSpace A) :=
  NormedAddCommGroup.ofCore (schattenFourThirdSpaceNormCore (A := A))

noncomputable instance schattenFourThirdSpaceNormedSpace :
    NormedSpace ℂ (SchattenFourThirdSpace A) :=
  NormedSpace.ofCore (schattenFourThirdSpaceNormCore (A := A))

def schattenFourThirdSpaceLinearEquiv : SchattenFourThirdSpace A ≃ₗ[ℂ] Matrix A A ℂ where
  toEquiv := WithLp.equiv (4 / 3) (Matrix A A ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem schattenFourThirdSpace_norm (X : SchattenFourThirdSpace A) :
    ‖X‖ = ‖schattenFourTraceFunctional (schattenFourThirdSpaceLinearEquiv X)‖ := rfl

theorem schattenFourThirdSpace_ofMatrix_norm (Y : Matrix A A ℂ) :
    ‖(schattenFourThirdSpaceLinearEquiv (A := A)).symm Y‖ =
      ‖schattenFourTraceFunctional Y‖ := rfl

noncomputable instance schattenFourThirdSpaceFiniteDimensional :
    FiniteDimensional ℂ (SchattenFourThirdSpace A) :=
  FiniteDimensional.of_injective (schattenFourThirdSpaceLinearEquiv (A := A)).toLinearMap
    (schattenFourThirdSpaceLinearEquiv (A := A)).injective

theorem schattenFourThirdSpace_complete : CompleteSpace (SchattenFourThirdSpace A) :=
  FiniteDimensional.complete ℂ (SchattenFourThirdSpace A)

end Parcet.Recovery
