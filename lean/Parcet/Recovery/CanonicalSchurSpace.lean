import Parcet.Recovery.CanonicalSchurFiniteCorners
import Parcet.Recovery.CanonicalSchurSupNorm

/-!
# The global canonical matrix space on actual Schatten operators

The norm is defined by the independent finite Calderón quotients of actual
coordinate compressions.  The carrier contains every actual S4 operator,
and the proved comparison bounds make this space complete.  In particular,
neither the carrier nor the norm is defined by a Schur multiplier norm.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] Classical.propDecidable

variable {I : Type*}

/-- The literal full amplification of a finite base coordinate corner. -/
def canonicalSchurCornerEmbedding (s : Finset I) (n : ℕ) :
    (s × Fin n) ↪ (I × Fin n) :=
  (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I).prodMap (Function.Embedding.refl (Fin n))

/-- The finite corner is an element of the whole independent Calderón quotient. -/
def canonicalSchurCalderonCorner (n : ℕ) (s : Finset I) :
    OperatorSchattenFour (I × Fin n) →ₗ[ℂ] finiteSchattenFourCalderonSpace s n :=
  (calderonCoreLinear (finiteL1CbInclusion s (Fin n)) (1 / 4 : ℂ)).comp
    (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n))

theorem canonicalSchurCalderonCorner_norm (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFour (I × Fin n)) :
    ‖canonicalSchurCalderonCorner n s T‖ =
      schattenFourSandwichNorm
        (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T) :=
  finiteCalderon_core_norm_eq_sandwich n _

theorem canonicalSchurCalderonCorner_norm_le (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFour (I × Fin n)) :
    ‖canonicalSchurCalderonCorner n s T‖ ≤ ‖T‖ := by
  rw [canonicalSchurCalderonCorner_norm]
  exact (schattenFourSandwichNorm_le_schattenFour _).trans
    (operatorSchattenFourFiniteMatrix_norm_le _ T)

def canonicalSchurSandwichCorner (n : ℕ) (s : Finset I) :
    OperatorSchattenFour (I × Fin n) →ₗ[ℂ] SchattenFourSandwichSpace s (Fin n) :=
  (schattenFourSandwichSpaceLinearEquiv (A := s) (ι := Fin n)).symm.toLinearMap.comp
    (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n))

theorem canonicalSchurSandwichCorner_norm_le (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFour (I × Fin n)) :
    ‖canonicalSchurSandwichCorner n s T‖ ≤ ‖T‖ :=
  (schattenFourSandwichNorm_le_schattenFour _).trans
    (operatorSchattenFourFiniteMatrix_norm_le _ T)

/-- Supremum of genuine quotient norms of finite Hilbert-matrix corners. -/
def canonicalSchurMatrixNorm (n : ℕ) (T : OperatorSchattenFour (I × Fin n)) : ℝ :=
  sSup (Set.range (fun s : Finset I => ‖canonicalSchurCalderonCorner n s T‖))

theorem canonicalSchurMatrixNorm_eq_cornerSup (n : ℕ)
    (T : OperatorSchattenFour (I × Fin n)) :
    canonicalSchurMatrixNorm n T =
      linearCornerSupNorm (canonicalSchurSandwichCorner (I := I) n) T := by
  unfold canonicalSchurMatrixNorm linearCornerSupNorm
  simp only [canonicalSchurCalderonCorner_norm]
  rfl

theorem canonicalSchurCalderonCorner_le (n : ℕ) (s : Finset I)
    (T : OperatorSchattenFour (I × Fin n)) :
    ‖canonicalSchurCalderonCorner n s T‖ ≤ canonicalSchurMatrixNorm n T := by
  rw [canonicalSchurCalderonCorner_norm, canonicalSchurMatrixNorm_eq_cornerSup]
  exact norm_corner_le_linearCornerSupNorm (canonicalSchurSandwichCorner (I := I) n)
    (canonicalSchurSandwichCorner_norm_le (I := I) n) s T

theorem canonicalSchurMatrixNorm_le (n : ℕ) (T : OperatorSchattenFour (I × Fin n))
    (C : ℝ) (hC : ∀ s : Finset I, ‖canonicalSchurCalderonCorner n s T‖ ≤ C) :
    canonicalSchurMatrixNorm n T ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s, rfl⟩
  exact hC s

theorem canonicalSchurMatrixNorm_nonneg (n : ℕ) (T : OperatorSchattenFour (I × Fin n)) :
    0 ≤ canonicalSchurMatrixNorm n T := by
  rw [canonicalSchurMatrixNorm_eq_cornerSup]
  exact linearCornerSupNorm_nonneg (canonicalSchurSandwichCorner (I := I) n)
    (canonicalSchurSandwichCorner_norm_le (I := I) n) T

theorem canonicalSchurMatrixNorm_le_norm (n : ℕ) (T : OperatorSchattenFour (I × Fin n)) :
    canonicalSchurMatrixNorm n T ≤ ‖T‖ :=
  canonicalSchurMatrixNorm_le n T ‖T‖ (fun s => canonicalSchurCalderonCorner_norm_le n s T)

/-- This lower comparison uses only scalar identity weights at the fixed level. -/
theorem norm_le_canonicalSchurMatrixNorm (n : ℕ) (T : OperatorSchattenFour (I × Fin n)) :
    ‖T‖ ≤ (schattenEight (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2 *
      canonicalSchurMatrixNorm n T := by
  classical
  apply operatorSchattenFourNorm_le
  intro t
  let s : Finset I := t.image Prod.fst
  let e : t ↪ s × Fin n :=
    { toFun := fun u => (⟨u.val.1, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩, u.val.2)
      inj' := by
        intro u v h
        apply Subtype.ext
        exact Prod.ext (congrArg (fun z : s × Fin n => z.1.val) h)
          (congrArg (fun z : s × Fin n => z.2) h) }
  have hc : kernelOperatorMatrix t (operatorSchattenFourCarrierEquiv T).val =
      (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T).submatrix e e := rfl
  rw [hc]
  calc
    _ ≤ schattenFour (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T) :=
      schattenFour_submatrix_le e e _
    _ ≤ schattenFourSandwichNorm
        (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T) *
        schattenEight (1 : Matrix (Fin n) (Fin n) ℂ) *
        schattenEight (1 : Matrix (Fin n) (Fin n) ℂ) :=
      schattenFour_le_sandwich_identity_weights _
    _ = ‖canonicalSchurCalderonCorner n s T‖ *
        schattenEight (1 : Matrix (Fin n) (Fin n) ℂ) *
        schattenEight (1 : Matrix (Fin n) (Fin n) ℂ) := by rw [canonicalSchurCalderonCorner_norm]
    _ ≤ canonicalSchurMatrixNorm n T *
        schattenEight (1 : Matrix (Fin n) (Fin n) ℂ) *
        schattenEight (1 : Matrix (Fin n) (Fin n) ℂ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (canonicalSchurCalderonCorner_le n s T)
          (schattenEight_nonneg _)) (schattenEight_nonneg _)
    _ = _ := by ring

def canonicalSchurNormData (I : Type*) (n : ℕ) :
    EquivalentFunctionNorm (OperatorSchattenFour (I × Fin n)) where
  value := canonicalSchurMatrixNorm n
  nonneg := canonicalSchurMatrixNorm_nonneg n
  add_le T U := by
    simp only [canonicalSchurMatrixNorm_eq_cornerSup]
    exact linearCornerSupNorm_add_le (canonicalSchurSandwichCorner (I := I) n)
      (canonicalSchurSandwichCorner_norm_le (I := I) n) T U
  smul_eq c T := by
    simp only [canonicalSchurMatrixNorm_eq_cornerSup]
    exact linearCornerSupNorm_smul (canonicalSchurSandwichCorner (I := I) n) c T
  eq_zero_iff T := by
    rw [canonicalSchurMatrixNorm_eq_cornerSup]
    exact linearCornerSupNorm_eq_zero_iff (canonicalSchurSandwichCorner (I := I) n)
      (canonicalSchurSandwichCorner_norm_le (I := I) n)
      ((schattenEight (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2)
      (fun U => by simpa only [canonicalSchurMatrixNorm_eq_cornerSup] using
        norm_le_canonicalSchurMatrixNorm n U) T
  bound_to := (schattenEight (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2
  bound_from := 1
  norm_le := norm_le_canonicalSchurMatrixNorm n
  le_norm T := by simpa only [one_mul] using canonicalSchurMatrixNorm_le_norm n T

/-- A type copy of all actual Schatten operators, carrying the corner quotient norm. -/
def CanonicalSchurMatrixSpace (I : Type*) (n : ℕ) :=
  WithLp 0 (OperatorSchattenFour (I × Fin n))

instance canonicalSchurMatrixSpaceAddCommGroup (n : ℕ) :
    AddCommGroup (CanonicalSchurMatrixSpace I n) :=
  inferInstanceAs (AddCommGroup (WithLp 0 (OperatorSchattenFour (I × Fin n))))

instance canonicalSchurMatrixSpaceModule (n : ℕ) : Module ℂ (CanonicalSchurMatrixSpace I n) :=
  inferInstanceAs (Module ℂ (WithLp 0 (OperatorSchattenFour (I × Fin n))))

def canonicalSchurMatrixSpaceLinearEquiv (n : ℕ) :
    CanonicalSchurMatrixSpace I n ≃ₗ[ℂ] OperatorSchattenFour (I × Fin n) :=
  WithLp.linearEquiv 0 ℂ _

instance canonicalSchurMatrixSpaceNorm (n : ℕ) : Norm (CanonicalSchurMatrixSpace I n) where
  norm T := canonicalSchurMatrixNorm n (canonicalSchurMatrixSpaceLinearEquiv n T)

private def canonicalSchurMatrixSpaceCore (n : ℕ) :
    NormedSpace.Core ℂ (CanonicalSchurMatrixSpace I n) where
  norm_nonneg T := (canonicalSchurNormData I n).nonneg (canonicalSchurMatrixSpaceLinearEquiv n T)
  norm_triangle T U := (canonicalSchurNormData I n).add_le
    (canonicalSchurMatrixSpaceLinearEquiv n T) (canonicalSchurMatrixSpaceLinearEquiv n U)
  norm_smul c T := (canonicalSchurNormData I n).smul_eq c
    (canonicalSchurMatrixSpaceLinearEquiv n T)
  norm_eq_zero_iff T := ((canonicalSchurNormData I n).eq_zero_iff
    (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T)).trans
      (canonicalSchurMatrixSpaceLinearEquiv (I := I) n).map_eq_zero_iff

instance canonicalSchurMatrixSpaceNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (CanonicalSchurMatrixSpace I n) :=
  NormedAddCommGroup.ofCore (canonicalSchurMatrixSpaceCore (I := I) n)

instance canonicalSchurMatrixSpaceNormedSpace (n : ℕ) :
    NormedSpace ℂ (CanonicalSchurMatrixSpace I n) :=
  NormedSpace.ofCore (canonicalSchurMatrixSpaceCore (I := I) n)

theorem canonicalSchurMatrixSpace_norm (n : ℕ) (T : CanonicalSchurMatrixSpace I n) :
    ‖T‖ = canonicalSchurMatrixNorm n (canonicalSchurMatrixSpaceLinearEquiv n T) := rfl

/-- The comparison is topological; it does not assert equality of the two norms. -/
def canonicalSchurMatrixSpaceEquiv (n : ℕ) :
    CanonicalSchurMatrixSpace I n ≃L[ℂ] OperatorSchattenFour (I × Fin n) :=
  (canonicalSchurMatrixSpaceLinearEquiv (I := I) n).toContinuousLinearEquivOfBounds
    ((schattenEight (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) 1
    (fun T => norm_le_canonicalSchurMatrixNorm n
      (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T))
    (fun T => by
      change canonicalSchurMatrixNorm n T ≤ 1 * ‖T‖
      simpa only [one_mul] using canonicalSchurMatrixNorm_le_norm n T)

instance canonicalSchurMatrixSpaceCompleteSpace (n : ℕ) :
    CompleteSpace (CanonicalSchurMatrixSpace I n) := by
  let e := canonicalSchurMatrixSpaceEquiv (I := I) n
  let u : CanonicalSchurMatrixSpace I n ≃ᵤ OperatorSchattenFour (I × Fin n) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

end Parcet.Recovery
