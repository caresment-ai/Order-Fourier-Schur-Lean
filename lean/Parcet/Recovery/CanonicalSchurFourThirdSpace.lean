import Parcet.Recovery.CanonicalSchurSpace
import Parcet.Recovery.FiniteFullDualMatrixSpace
import Parcet.Recovery.FiniteFullDualMatrixCorners
import Parcet.Recovery.OperatorSchattenFourThirdSpace

/-!
# The global q matrix space on actual Schatten operators

Every finite corner carries its independently defined matrix-dual norm,
whose amplification domains are the whole quarter Calderon quotients.
The global norm is the supremum of these finite corner norms. Its carrier
contains every actual S4/3 operator. The proved comparison constants depend
only on the matrix level and yield a complete normed space.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] Classical.propDecidable

variable {I : Type*}

section OperatorCorners
variable {A : Type*} [Fintype A]

/-- The actual finite Hilbert matrix of a genuine global S4/3 operator. -/
def operatorSchattenFourThirdFiniteMatrix (e : A ↪ I) :
    OperatorSchattenFourThird I →ₗ[ℂ] Matrix A A ℂ where
  toFun T i j := kernelOperatorCoefficient (e i) (e j)
    (operatorSchattenFourThirdCarrierEquiv T).val
  map_add' T U := by
    ext i j
    exact map_add (kernelOperatorCoefficient (e i) (e j)) _ _
  map_smul' c T := by
    ext i j
    exact map_smul (kernelOperatorCoefficient (e i) (e j)) c _

theorem operatorSchattenFourThirdFiniteMatrix_norm_le [DecidableEq A] (e : A ↪ I)
    (T : OperatorSchattenFourThird I) :
    schattenFourThird (operatorSchattenFourThirdFiniteMatrix e T) ≤ ‖T‖ := by
  let s := finiteKernelMatrixRange e
  have hm : operatorSchattenFourThirdFiniteMatrix e T =
      (kernelOperatorMatrix s (operatorSchattenFourThirdCarrierEquiv T).val).submatrix
        (finiteKernelMatrixRangeEquiv e) (finiteKernelMatrixRangeEquiv e) := rfl
  rw [hm]
  have h := schattenFourThird_kernelOperatorMatrix_le
    (operatorSchattenFourThirdCarrierEquiv T).property s
  rw [schattenFourThirdSpace_norm_formula, LinearEquiv.apply_symm_apply] at h
  exact (schattenFourThird_submatrix_le (finiteKernelMatrixRangeEquiv e).toEmbedding _).trans h

end OperatorCorners

/-- The finite corner is a matrix of full scalar duals, with transposed trace-density coordinates. -/
def canonicalSchurFourThirdDualCorner (n : ℕ) (s : Finset I) :
    OperatorSchattenFourThird (I × Fin n) →ₗ[ℂ] FiniteFullDualMatrixSpace s n :=
  (finiteFullDualMatrixSpaceLinearEquiv (A := s) (n := n)).symm.toLinearMap.comp
    ((Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ _).toLinearMap.comp
      ((finiteSchattenFourFullDualCoordinates (A := s) (ι := Fin n)).toLinearMap.comp
        (operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n))))

theorem canonicalSchurFourThirdDualCorner_norm (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFourThird (I × Fin n)) :
    ‖canonicalSchurFourThirdDualCorner n s T‖ =
      finiteFourThirdSandwichNorm
        (operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n) T) :=
  finiteFullDualMatrixNorm_transposed_coordinates _

theorem canonicalSchurFourThirdDualCorner_norm_le (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFourThird (I × Fin n)) :
    ‖canonicalSchurFourThirdDualCorner n s T‖ ≤ ‖T‖ := by
  rw [canonicalSchurFourThirdDualCorner_norm]
  exact (finiteFourThirdSandwichNorm_le_schattenFourThird _).trans
    (operatorSchattenFourThirdFiniteMatrix_norm_le _ T)

/-- Supremum of genuine full-dual matrix norms of finite Hilbert-matrix corners. -/
def canonicalSchurFourThirdMatrixNorm (n : ℕ) (T : OperatorSchattenFourThird (I × Fin n)) : ℝ :=
  sSup (Set.range (fun s : Finset I => ‖canonicalSchurFourThirdDualCorner n s T‖))

theorem canonicalSchurFourThirdMatrixNorm_eq_cornerSup (n : ℕ)
    (T : OperatorSchattenFourThird (I × Fin n)) :
    canonicalSchurFourThirdMatrixNorm n T =
      linearCornerSupNorm (canonicalSchurFourThirdDualCorner (I := I) n) T := rfl

theorem canonicalSchurFourThirdDualCorner_le (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFourThird (I × Fin n)) :
    ‖canonicalSchurFourThirdDualCorner n s T‖ ≤ canonicalSchurFourThirdMatrixNorm n T := by
  rw [canonicalSchurFourThirdMatrixNorm_eq_cornerSup]
  exact norm_corner_le_linearCornerSupNorm (canonicalSchurFourThirdDualCorner (I := I) n)
    (canonicalSchurFourThirdDualCorner_norm_le (I := I) n) s T

theorem canonicalSchurFourThirdMatrixNorm_le (n : ℕ) (T : OperatorSchattenFourThird (I × Fin n))
    (C : ℝ) (hC : ∀ s : Finset I, ‖canonicalSchurFourThirdDualCorner n s T‖ ≤ C) :
    canonicalSchurFourThirdMatrixNorm n T ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s, rfl⟩
  exact hC s

theorem canonicalSchurFourThirdMatrixNorm_nonneg (n : ℕ) (T : OperatorSchattenFourThird (I × Fin n)) :
    0 ≤ canonicalSchurFourThirdMatrixNorm n T := by
  rw [canonicalSchurFourThirdMatrixNorm_eq_cornerSup]
  exact linearCornerSupNorm_nonneg (canonicalSchurFourThirdDualCorner (I := I) n)
    (canonicalSchurFourThirdDualCorner_norm_le (I := I) n) T

theorem canonicalSchurFourThirdMatrixNorm_le_norm (n : ℕ) (T : OperatorSchattenFourThird (I × Fin n)) :
    canonicalSchurFourThirdMatrixNorm n T ≤ ‖T‖ :=
  canonicalSchurFourThirdMatrixNorm_le n T ‖T‖ (fun s => canonicalSchurFourThirdDualCorner_norm_le n s T)

/-- This lower comparison uses only scalar identity weights at the fixed level. -/
theorem norm_le_canonicalSchurFourThirdMatrixNorm (n : ℕ) (T : OperatorSchattenFourThird (I × Fin n)) :
    ‖T‖ ≤ (schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2 *
      canonicalSchurFourThirdMatrixNorm n T := by
  classical
  apply operatorSchattenFourThirdNorm_le
  intro t
  let s : Finset I := t.image Prod.fst
  let e : t ↪ s × Fin n :=
    { toFun := fun u => (⟨u.val.1, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩, u.val.2)
      inj' := by
        intro u v h
        apply Subtype.ext
        exact Prod.ext (congrArg (fun z : s × Fin n => z.1.val) h)
          (congrArg (fun z : s × Fin n => z.2) h) }
  have hc : kernelOperatorMatrix t (operatorSchattenFourThirdCarrierEquiv T).val =
      (operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n) T).submatrix e e := rfl
  rw [schattenFourThirdSpace_norm_formula, LinearEquiv.apply_symm_apply, hc]
  calc
    _ ≤ schattenFourThird (operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n) T) :=
      schattenFourThird_submatrix_le e _
    _ ≤ finiteFourThirdSandwichNorm
        (operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n) T) *
        schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) *
        schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) :=
      (by simpa only [pow_two, mul_assoc] using
        schattenFourThird_le_finiteFourThirdSandwichNorm _)
    _ = ‖canonicalSchurFourThirdDualCorner n s T‖ *
        schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) *
        schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) := by rw [canonicalSchurFourThirdDualCorner_norm]
    _ ≤ canonicalSchurFourThirdMatrixNorm n T *
        schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) *
        schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (canonicalSchurFourThirdDualCorner_le n s T)
          (schattenEightThird_nonneg _)) (schattenEightThird_nonneg _)
    _ = _ := by ring

def canonicalSchurFourThirdNormData (I : Type*) (n : ℕ) :
    EquivalentFunctionNorm (OperatorSchattenFourThird (I × Fin n)) where
  value := canonicalSchurFourThirdMatrixNorm n
  nonneg := canonicalSchurFourThirdMatrixNorm_nonneg n
  add_le T U := by
    simp only [canonicalSchurFourThirdMatrixNorm_eq_cornerSup]
    exact linearCornerSupNorm_add_le (canonicalSchurFourThirdDualCorner (I := I) n)
      (canonicalSchurFourThirdDualCorner_norm_le (I := I) n) T U
  smul_eq c T := by
    simp only [canonicalSchurFourThirdMatrixNorm_eq_cornerSup]
    exact linearCornerSupNorm_smul (canonicalSchurFourThirdDualCorner (I := I) n) c T
  eq_zero_iff T := by
    rw [canonicalSchurFourThirdMatrixNorm_eq_cornerSup]
    exact linearCornerSupNorm_eq_zero_iff (canonicalSchurFourThirdDualCorner (I := I) n)
      (canonicalSchurFourThirdDualCorner_norm_le (I := I) n)
      ((schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2)
      (fun U => by simpa only [canonicalSchurFourThirdMatrixNorm_eq_cornerSup] using
        norm_le_canonicalSchurFourThirdMatrixNorm n U) T
  bound_to := (schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2
  bound_from := 1
  norm_le := norm_le_canonicalSchurFourThirdMatrixNorm n
  le_norm T := by simpa only [one_mul] using canonicalSchurFourThirdMatrixNorm_le_norm n T

/-- A type copy of all actual Schatten operators, carrying the corner quotient norm. -/
def CanonicalSchurFourThirdMatrixSpace (I : Type*) (n : ℕ) :=
  WithLp 0 (OperatorSchattenFourThird (I × Fin n))

instance canonicalSchurFourThirdMatrixSpaceAddCommGroup (n : ℕ) :
    AddCommGroup (CanonicalSchurFourThirdMatrixSpace I n) :=
  inferInstanceAs (AddCommGroup (WithLp 0 (OperatorSchattenFourThird (I × Fin n))))

instance canonicalSchurFourThirdMatrixSpaceModule (n : ℕ) : Module ℂ (CanonicalSchurFourThirdMatrixSpace I n) :=
  inferInstanceAs (Module ℂ (WithLp 0 (OperatorSchattenFourThird (I × Fin n))))

def canonicalSchurFourThirdMatrixSpaceLinearEquiv (n : ℕ) :
    CanonicalSchurFourThirdMatrixSpace I n ≃ₗ[ℂ] OperatorSchattenFourThird (I × Fin n) :=
  WithLp.linearEquiv 0 ℂ _

instance canonicalSchurFourThirdMatrixSpaceNorm (n : ℕ) : Norm (CanonicalSchurFourThirdMatrixSpace I n) where
  norm T := canonicalSchurFourThirdMatrixNorm n (canonicalSchurFourThirdMatrixSpaceLinearEquiv n T)

private def canonicalSchurFourThirdMatrixSpaceCore (n : ℕ) :
    NormedSpace.Core ℂ (CanonicalSchurFourThirdMatrixSpace I n) where
  norm_nonneg T := (canonicalSchurFourThirdNormData I n).nonneg (canonicalSchurFourThirdMatrixSpaceLinearEquiv n T)
  norm_triangle T U := (canonicalSchurFourThirdNormData I n).add_le
    (canonicalSchurFourThirdMatrixSpaceLinearEquiv n T) (canonicalSchurFourThirdMatrixSpaceLinearEquiv n U)
  norm_smul c T := (canonicalSchurFourThirdNormData I n).smul_eq c
    (canonicalSchurFourThirdMatrixSpaceLinearEquiv n T)
  norm_eq_zero_iff T := ((canonicalSchurFourThirdNormData I n).eq_zero_iff
    (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T)).trans
      (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).map_eq_zero_iff

instance canonicalSchurFourThirdMatrixSpaceNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (CanonicalSchurFourThirdMatrixSpace I n) :=
  NormedAddCommGroup.ofCore (canonicalSchurFourThirdMatrixSpaceCore (I := I) n)

instance canonicalSchurFourThirdMatrixSpaceNormedSpace (n : ℕ) :
    NormedSpace ℂ (CanonicalSchurFourThirdMatrixSpace I n) :=
  NormedSpace.ofCore (canonicalSchurFourThirdMatrixSpaceCore (I := I) n)

theorem canonicalSchurFourThirdMatrixSpace_norm (n : ℕ) (T : CanonicalSchurFourThirdMatrixSpace I n) :
    ‖T‖ = canonicalSchurFourThirdMatrixNorm n (canonicalSchurFourThirdMatrixSpaceLinearEquiv n T) := rfl

/-- The comparison is topological; it does not assert equality of the two norms. -/
def canonicalSchurFourThirdMatrixSpaceEquiv (n : ℕ) :
    CanonicalSchurFourThirdMatrixSpace I n ≃L[ℂ] OperatorSchattenFourThird (I × Fin n) :=
  (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).toContinuousLinearEquivOfBounds
    ((schattenEightThird (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) 1
    (fun T => norm_le_canonicalSchurFourThirdMatrixNorm n
      (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T))
    (fun T => by
      change canonicalSchurFourThirdMatrixNorm n T ≤ 1 * ‖T‖
      simpa only [one_mul] using canonicalSchurFourThirdMatrixNorm_le_norm n T)

instance canonicalSchurFourThirdMatrixSpaceCompleteSpace (n : ℕ) :
    CompleteSpace (CanonicalSchurFourThirdMatrixSpace I n) := by
  let e := canonicalSchurFourThirdMatrixSpaceEquiv (I := I) n
  let u : CanonicalSchurFourThirdMatrixSpace I n ≃ᵤ OperatorSchattenFourThird (I × Fin n) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

end Parcet.Recovery
