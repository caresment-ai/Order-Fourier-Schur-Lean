import Parcet.Recovery.SchattenEight
import Parcet.Recovery.SchattenFourCompression

/-!
# The finite S8--S4 sandwich norm

The bilinear operator norm of scalar sandwiching defines a genuine norm
on each finite block-matrix space. The scalar weights carry the proved
Schatten-eight norm and the output carries the proved Schatten-four norm.
Finite Schur bounds transfer to this norm by actual sandwich naturality.

The construction does not assert the Ruan axioms or the converse
factorization identity identifying this family with a canonical
operator-space structure. Those are distinct further theorems.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

variable {A ι : Type*} [Fintype A] [Fintype ι]

local instance schattenSandwichEightNormedAddCommGroup : NormedAddCommGroup (SchattenEightSpace ι ι) :=
  schattenEightSpaceNormedAddCommGroup
local instance schattenSandwichEightNormedSpace : NormedSpace ℂ (SchattenEightSpace ι ι) :=
  schattenEightSpaceNormedSpace
local instance schattenSandwichFourNormedAddCommGroup : NormedAddCommGroup (SchattenFourSpace (A × ι) (A × ι)) :=
  schattenFourSpaceNormedAddCommGroup
local instance schattenSandwichFourNormedSpace : NormedSpace ℂ (SchattenFourSpace (A × ι) (A × ι)) :=
  schattenFourSpaceNormedSpace
local instance schattenSandwichInnerNormedAddCommGroup : NormedAddCommGroup
    (SchattenEightSpace ι ι →L[ℂ] SchattenFourSpace (A × ι) (A × ι)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance schattenSandwichInnerNormedSpace : NormedSpace ℂ
    (SchattenEightSpace ι ι →L[ℂ] SchattenFourSpace (A × ι) (A × ι)) :=
  ContinuousLinearMap.toNormedSpace
local instance schattenSandwichOuterNormedAddCommGroup : NormedAddCommGroup
    (SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance schattenSandwichOuterNormedSpace : NormedSpace ℂ
    (SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι)) :=
  ContinuousLinearMap.toNormedSpace

private def schattenSandwichBilinearLinear (X : Matrix (A × ι) (A × ι) ℂ) :
    SchattenEightSpace ι ι →ₗ[ℂ] SchattenEightSpace ι ι →ₗ[ℂ]
      SchattenFourSpace (A × ι) (A × ι) :=
  LinearMap.mk₂ ℂ
    (fun L R => schattenFourSpaceLinearEquiv.symm
      (scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) X))
    (fun L₁ L₂ R => by
      apply schattenFourSpaceLinearEquiv.injective
      change scalarBlockSandwich (schattenEightSpaceLinearEquiv L₁ +
          schattenEightSpaceLinearEquiv L₂) (schattenEightSpaceLinearEquiv R) X =
        scalarBlockSandwich (schattenEightSpaceLinearEquiv L₁) (schattenEightSpaceLinearEquiv R) X +
          scalarBlockSandwich (schattenEightSpaceLinearEquiv L₂) (schattenEightSpaceLinearEquiv R) X
      ext u v
      simp [scalarBlockSandwich, add_mul, Finset.sum_add_distrib])
    (fun c L R => by
      apply schattenFourSpaceLinearEquiv.injective
      change scalarBlockSandwich (c • schattenEightSpaceLinearEquiv L)
          (schattenEightSpaceLinearEquiv R) X =
        c • scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) X
      ext u v
      simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)
    (fun L R₁ R₂ => by
      apply schattenFourSpaceLinearEquiv.injective
      change scalarBlockSandwich (schattenEightSpaceLinearEquiv L)
          (schattenEightSpaceLinearEquiv R₁ + schattenEightSpaceLinearEquiv R₂) X =
        scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R₁) X +
          scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R₂) X
      ext u v
      simp [scalarBlockSandwich, mul_add, Finset.sum_add_distrib])
    (fun c L R => by
      apply schattenFourSpaceLinearEquiv.injective
      change scalarBlockSandwich (schattenEightSpaceLinearEquiv L)
          (c • schattenEightSpaceLinearEquiv R) X =
        c • scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) X
      ext u v
      simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

/-- Scalar sandwiching as a continuous bilinear map on actual S8 weights. -/
def schattenSandwichBilinear (X : Matrix (A × ι) (A × ι) ℂ) :
    SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι) :=
  ({ toFun := fun L => (schattenSandwichBilinearLinear X L).toContinuousLinearMap
     map_add' := fun L₁ L₂ => by
       apply ContinuousLinearMap.ext
       intro R
       exact congrArg (fun f => f R) ((schattenSandwichBilinearLinear X).map_add L₁ L₂)
     map_smul' := fun c L => by
       apply ContinuousLinearMap.ext
       intro R
       exact congrArg (fun f => f R) ((schattenSandwichBilinearLinear X).map_smul c L) } :
    SchattenEightSpace ι ι →ₗ[ℂ] SchattenEightSpace ι ι →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι)).toContinuousLinearMap

@[simp] theorem schattenSandwichBilinear_apply (X : Matrix (A × ι) (A × ι) ℂ)
    (L R : SchattenEightSpace ι ι) :
    schattenFourSpaceLinearEquiv (schattenSandwichBilinear X L R) =
      scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) X := rfl

/-- The sandwich operator depends complex-linearly on the block matrix. -/
def schattenSandwichRepresentation :
    Matrix (A × ι) (A × ι) ℂ →ₗ[ℂ]
      SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
        SchattenFourSpace (A × ι) (A × ι) where
  toFun := schattenSandwichBilinear
  map_add' X Y := by
    apply ContinuousLinearMap.ext
    intro L
    apply ContinuousLinearMap.ext
    intro R
    apply schattenFourSpaceLinearEquiv.injective
    change scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R)
        (X + Y) =
      scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) X +
        scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) Y
    ext u v
    simp [scalarBlockSandwich, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    apply ContinuousLinearMap.ext
    intro L
    apply ContinuousLinearMap.ext
    intro R
    apply schattenFourSpaceLinearEquiv.injective
    change scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R)
        (c • X) =
      c • scalarBlockSandwich (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R) X
    ext u v
    simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [Fintype A] in
theorem scalarBlockSandwich_one [DecidableEq ι] (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) X = X := by
  ext u v
  simp [scalarBlockSandwich, Matrix.one_apply]

theorem schattenSandwichRepresentation_injective :
    Function.Injective (schattenSandwichRepresentation (A := A) (ι := ι)) := by
  classical
  intro X Y h
  let I : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm 1
  have hI := congrArg (fun f => schattenFourSpaceLinearEquiv (f I I)) h
  simpa only [schattenSandwichRepresentation, LinearMap.coe_mk, AddHom.coe_mk,
    schattenSandwichBilinear_apply, I, LinearEquiv.apply_symm_apply, scalarBlockSandwich_one] using hI

/-- A finite sandwich norm, with genuine S8 scalar weights and S4 output. -/
def schattenFourSandwichNorm (X : Matrix (A × ι) (A × ι) ℂ) : ℝ :=
  ‖schattenSandwichRepresentation X‖

theorem schattenFourSandwichNorm_nonneg (X : Matrix (A × ι) (A × ι) ℂ) :
    0 ≤ schattenFourSandwichNorm X := norm_nonneg (schattenSandwichRepresentation X)

@[simp] theorem schattenFourSandwichNorm_zero :
    schattenFourSandwichNorm (0 : Matrix (A × ι) (A × ι) ℂ) = 0 := by
  simp only [schattenFourSandwichNorm, map_zero, norm_zero]

@[simp] theorem schattenFourSandwichNorm_eq_zero_iff (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm X = 0 ↔ X = 0 := by
  rw [schattenFourSandwichNorm, norm_eq_zero, ← map_zero schattenSandwichRepresentation]
  exact schattenSandwichRepresentation_injective.eq_iff

theorem schattenFourSandwichNorm_add_le (X Y : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm (X + Y) ≤ schattenFourSandwichNorm X + schattenFourSandwichNorm Y := by
  simpa only [schattenFourSandwichNorm, map_add] using
    norm_add_le (schattenSandwichRepresentation X) (schattenSandwichRepresentation Y)

@[simp] theorem schattenFourSandwichNorm_smul (c : ℂ) (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm (c • X) = ‖c‖ * schattenFourSandwichNorm X := by
  letI : Module ℂ (SchattenEightSpace ι ι →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι)) := ContinuousLinearMap.module
  letI : Module ℂ (SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      SchattenFourSpace (A × ι) (A × ι)) := ContinuousLinearMap.module
  change ‖schattenSandwichRepresentation (c • X)‖ = ‖c‖ * ‖schattenSandwichRepresentation X‖
  rw [map_smul]
  exact norm_smul c (schattenSandwichRepresentation X)

/-- Every scalar test is controlled by the concrete sandwich norm. -/
theorem schattenFourSandwichNorm_bound (X : Matrix (A × ι) (A × ι) ℂ)
    (L R : Matrix ι ι ℂ) :
    schattenFour (scalarBlockSandwich L R X) ≤
      schattenFourSandwichNorm X * schattenEight L * schattenEight R := by
  exact (schattenSandwichRepresentation X).le_opNorm₂
    (schattenEightSpaceLinearEquiv.symm L) (schattenEightSpaceLinearEquiv.symm R)

theorem schattenFourSandwichNorm_le (X : Matrix (A × ι) (A × ι) ℂ)
    (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ L R : Matrix ι ι ℂ, schattenFour (scalarBlockSandwich L R X) ≤
      D * schattenEight L * schattenEight R) :
    schattenFourSandwichNorm X ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ hD
  intro L R
  exact hbound (schattenEightSpaceLinearEquiv L) (schattenEightSpaceLinearEquiv R)

/-- A distinct carrier for the finite sandwich norm. The `0` is only a
type-copy tag; it does not describe an L0 norm. -/
abbrev SchattenFourSandwichSpace (A : Type*) (ι : Type*) :=
  WithLp 0 (Matrix (A × ι) (A × ι) ℂ)

instance schattenFourSandwichSpaceNorm : Norm (SchattenFourSandwichSpace A ι) where
  norm X := schattenFourSandwichNorm ((WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)) X)

private def schattenFourSandwichSpaceCore : NormedSpace.Core ℂ (SchattenFourSandwichSpace A ι) where
  norm_nonneg X := schattenFourSandwichNorm_nonneg _
  norm_smul c X := by
    change schattenFourSandwichNorm
      (c • ((WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)) X)) = _
    exact schattenFourSandwichNorm_smul c _
  norm_triangle X Y := by
    change schattenFourSandwichNorm
      (((WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)) X) +
        ((WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)) Y)) ≤ _
    exact schattenFourSandwichNorm_add_le _ _
  norm_eq_zero_iff X := by
    change schattenFourSandwichNorm ((WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)) X) = 0 ↔
      ((WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)) X) = 0
    exact schattenFourSandwichNorm_eq_zero_iff _

instance schattenFourSandwichSpaceNormedAddCommGroup :
    NormedAddCommGroup (SchattenFourSandwichSpace A ι) :=
  NormedAddCommGroup.ofCore (schattenFourSandwichSpaceCore (A := A) (ι := ι))

instance schattenFourSandwichSpaceNormedSpace : NormedSpace ℂ (SchattenFourSandwichSpace A ι) :=
  NormedSpace.ofCore (schattenFourSandwichSpaceCore (A := A) (ι := ι))

def schattenFourSandwichSpaceLinearEquiv :
    SchattenFourSandwichSpace A ι ≃ₗ[ℂ] Matrix (A × ι) (A × ι) ℂ where
  toEquiv := WithLp.equiv 0 (Matrix (A × ι) (A × ι) ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem schattenFourSandwichSpace_ofMatrix_norm (X : Matrix (A × ι) (A × ι) ℂ) :
    ‖(schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).symm X‖ =
      schattenFourSandwichNorm X := rfl

instance schattenFourSandwichSpaceFiniteDimensional :
    FiniteDimensional ℂ (SchattenFourSandwichSpace A ι) :=
  FiniteDimensional.of_injective
    (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).toLinearMap
    (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := ι)).injective

theorem schattenFourSandwichSpace_complete : CompleteSpace (SchattenFourSandwichSpace A ι) :=
  FiniteDimensional.complete ℂ (SchattenFourSandwichSpace A ι)

section SchurBound

variable {G : Type*} [Group G]

/-- A bound on the actual S4 amplification transfers to its finite S8--S4
sandwich norm with the same constant. -/
theorem finiteSectionSchur_sandwich_bound (w : A → G) (a : G → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ Z : Matrix (A × ι) (A × ι) ℂ,
      schattenFour (finiteSectionSchur (fun u : A × ι => w u.1) a Z) ≤ D * schattenFour Z)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    schattenFourSandwichNorm (finiteSectionSchur (fun u : A × ι => w u.1) a X) ≤
      D * schattenFourSandwichNorm X := by
  apply schattenFourSandwichNorm_le _ _ (mul_nonneg hD (schattenFourSandwichNorm_nonneg X))
  intro L R
  rw [← finiteSectionSchur_scalarBlockSandwich]
  calc
    schattenFour (finiteSectionSchur (fun u : A × ι => w u.1) a (scalarBlockSandwich L R X)) ≤
        D * schattenFour (scalarBlockSandwich L R X) := hbound _
    _ ≤ D * (schattenFourSandwichNorm X * schattenEight L * schattenEight R) :=
      mul_le_mul_of_nonneg_left (schattenFourSandwichNorm_bound X L R) hD
    _ = (D * schattenFourSandwichNorm X) * schattenEight L * schattenEight R := by ring

end SchurBound

end Parcet.Recovery
