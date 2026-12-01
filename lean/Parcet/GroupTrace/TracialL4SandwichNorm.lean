import Parcet.GroupTrace.TracialL4ScalarSandwich
import Parcet.Recovery.SchattenEight

/-!
# A concrete S8 sandwich norm on each completed tracial L4 matrix level

The scalar weights have the proved finite Schatten-eight norm. The output
uses the actual completed tracial fourth norm and the scalar action is the
continuous extension of the represented block product. Its bilinear norm
is a genuine norm; Fourier naturality transfers the uniform multiplier
estimate to this norm without changing its constant.

Ruan's direct-sum axiom and the converse factorization theorem identifying
this norm family with a separately defined canonical operator space are
not assumed or asserted by this construction.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

universe uG uι uκ

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} {κ : Type uκ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance tracialSandwichCompletionModule :
    Module ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialL4Core G ι)).toModule
local instance tracialSandwichCompletionMulAction :
    MulAction ℂ (representedTracialL4Completion (G := G) (ι := ι)) :=
  (tracialSandwichCompletionModule (G := G) (ι := ι)).toDistribMulAction.toMulAction
local instance tracialSandwichCompletionSMulCommClass :
    SMulCommClass ℂ ℂ (representedTracialL4Completion (G := G) (ι := ι)) where
  smul_comm c d x := by
    rw [smul_smul, smul_smul, mul_comm c d]

omit [DecidableEq G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem scalarMatrixLift_add (A B : Matrix ι κ ℂ) :
    scalarMatrixLift (G := G) (A + B) = scalarMatrixLift (G := G) A + scalarMatrixLift B := by
  apply Matrix.ext
  intro i j
  simp only [scalarMatrixLift, Matrix.add_apply, add_smul]

omit [DecidableEq G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem scalarMatrixLift_smul (c : ℂ) (A : Matrix ι κ ℂ) :
    scalarMatrixLift (G := G) (c • A) = c • scalarMatrixLift (G := G) A := by
  apply Matrix.ext
  intro i j
  simp only [scalarMatrixLift, Matrix.smul_apply, smul_eq_mul, smul_smul]

omit [DecidableEq G] [Fintype ι] in
theorem scalarMatrixLift_one :
    scalarMatrixLift (G := G) (1 : Matrix ι ι ℂ) = (1 : Matrix ι ι (groupVonNeumann G)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [scalarMatrixLift]
  · simp [scalarMatrixLift, Matrix.one_apply, h]

omit [DecidableEq G] in
theorem representedScalarSandwich_add_left
    (A₁ A₂ : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich (G := G) (A₁ + A₂) B T =
      representedScalarSandwich (G := G) A₁ B T + representedScalarSandwich (G := G) A₂ B T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_add,
    scalarMatrixLift_add, Matrix.add_mul]

omit [DecidableEq G] in
theorem representedScalarSandwich_smul_left
    (c : ℂ) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich (G := G) (c • A) B T =
      c • representedScalarSandwich (G := G) A B T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_smul,
    scalarMatrixLift_smul, Matrix.smul_mul]

omit [DecidableEq G] in
theorem representedScalarSandwich_add_right
    (A : Matrix κ ι ℂ) (B₁ B₂ : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich (G := G) A (B₁ + B₂) T =
      representedScalarSandwich (G := G) A B₁ T + representedScalarSandwich (G := G) A B₂ T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_add,
    scalarMatrixLift_add, Matrix.mul_add]

omit [DecidableEq G] in
theorem representedScalarSandwich_smul_right
    (c : ℂ) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich (G := G) A (c • B) T =
      c • representedScalarSandwich (G := G) A B T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, representedMatrix_smul,
    scalarMatrixLift_smul, Matrix.mul_smul]

omit [DecidableEq G] in
theorem representedScalarSandwich_one
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarSandwich (G := G) (1 : Matrix ι ι ℂ) 1 T = T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, scalarMatrixLift_one, Matrix.one_mul, Matrix.mul_one]

/-- The dense bounded inclusion is algebraically linear. -/
def representedTracialL4InclusionLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toLinearMap.comp
    (WithLp.linearEquiv 4 ℂ (matrixActionRange (G := G) (ι := ι))).symm.toLinearMap

theorem representedTracialL4Inclusion_add
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Inclusion (T + U) =
      representedTracialL4Inclusion T + representedTracialL4Inclusion U :=
  (representedTracialL4InclusionLinear (G := G) (ι := ι)).map_add T U

theorem representedTracialL4Inclusion_smul
    (c : ℂ) (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Inclusion (c • T) = c • representedTracialL4Inclusion T :=
  (representedTracialL4InclusionLinear (G := G) (ι := ι)).map_smul c T

theorem representedTracialL4ScalarSandwich_add_left
    (A₁ A₂ : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialL4ScalarSandwich (G := G) (A₁ + A₂) B =
      representedTracialL4ScalarSandwich (G := G) A₁ B +
        representedTracialL4ScalarSandwich (G := G) A₂ B := by
  apply representedTracialL4_continuousLinearMap_ext
  intro T
  simp only [ContinuousLinearMap.add_apply, representedTracialL4ScalarSandwich_inclusion,
    representedScalarSandwich_add_left, representedTracialL4Inclusion_add]

theorem representedTracialL4ScalarSandwich_smul_left
    (c : ℂ) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4ScalarSandwich (G := G) (c • A) B x =
      c • representedTracialL4ScalarSandwich (G := G) A B x := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (representedTracialL4ScalarSandwich (G := G) (c • A) B).continuous
      ((representedTracialL4ScalarSandwich (G := G) A B).continuous.const_smul c)) ?_ x
  intro X
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X
  change representedTracialL4ScalarSandwich (G := G) (c • A) B (representedTracialL4Inclusion T) =
    c • representedTracialL4ScalarSandwich (G := G) A B (representedTracialL4Inclusion T)
  simp only [representedTracialL4ScalarSandwich_inclusion,
    representedScalarSandwich_smul_left, representedTracialL4Inclusion_smul]

theorem representedTracialL4ScalarSandwich_add_right
    (A : Matrix κ ι ℂ) (B₁ B₂ : Matrix ι κ ℂ) :
    representedTracialL4ScalarSandwich (G := G) A (B₁ + B₂) =
      representedTracialL4ScalarSandwich (G := G) A B₁ +
        representedTracialL4ScalarSandwich (G := G) A B₂ := by
  apply representedTracialL4_continuousLinearMap_ext
  intro T
  simp only [ContinuousLinearMap.add_apply, representedTracialL4ScalarSandwich_inclusion,
    representedScalarSandwich_add_right, representedTracialL4Inclusion_add]

theorem representedTracialL4ScalarSandwich_smul_right
    (c : ℂ) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4ScalarSandwich (G := G) A (c • B) x =
      c • representedTracialL4ScalarSandwich (G := G) A B x := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_eq (representedTracialL4ScalarSandwich (G := G) A (c • B)).continuous
      ((representedTracialL4ScalarSandwich (G := G) A B).continuous.const_smul c)) ?_ x
  intro X
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X
  change representedTracialL4ScalarSandwich (G := G) A (c • B) (representedTracialL4Inclusion T) =
    c • representedTracialL4ScalarSandwich (G := G) A B (representedTracialL4Inclusion T)
  simp only [representedTracialL4ScalarSandwich_inclusion,
    representedScalarSandwich_smul_right, representedTracialL4Inclusion_smul]

theorem representedTracialL4ScalarSandwich_one :
    representedTracialL4ScalarSandwich (G := G) (1 : Matrix ι ι ℂ) 1 =
      ContinuousLinearMap.id ℂ (representedTracialL4Completion (G := G) (ι := ι)) := by
  apply representedTracialL4_continuousLinearMap_ext
  intro T
  simp only [representedTracialL4ScalarSandwich_inclusion, representedScalarSandwich_one,
    ContinuousLinearMap.id_apply]

section SandwichNorm

local instance tracialSandwichEightNormedAddCommGroup :
    NormedAddCommGroup (SchattenEightSpace ι ι) := schattenEightSpaceNormedAddCommGroup
local instance tracialSandwichEightNormedSpace :
    NormedSpace ℂ (SchattenEightSpace ι ι) := schattenEightSpaceNormedSpace
local instance tracialSandwichRightNormedAddCommGroup :
    NormedAddCommGroup (SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)) := ContinuousLinearMap.toNormedAddCommGroup
local instance tracialSandwichRightNormedSpace :
    NormedSpace ℂ (SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)) := ContinuousLinearMap.toNormedSpace
local instance tracialSandwichBilinearNormedAddCommGroup :
    NormedAddCommGroup (SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)) := ContinuousLinearMap.toNormedAddCommGroup
local instance tracialSandwichBilinearNormedSpace :
    NormedSpace ℂ (SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)) := ContinuousLinearMap.toNormedSpace

private def representedTracialL4SandwichBilinearLinear
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    SchattenEightSpace ι ι →ₗ[ℂ] SchattenEightSpace ι ι →ₗ[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  LinearMap.mk₂ ℂ
    (fun A B => representedTracialL4ScalarSandwich (G := G)
      (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B) x)
    (fun A₁ A₂ B => by
      simpa only [map_add, ContinuousLinearMap.add_apply] using
        congrArg (fun f => f x) (representedTracialL4ScalarSandwich_add_left (G := G)
          (schattenEightSpaceLinearEquiv A₁) (schattenEightSpaceLinearEquiv A₂)
          (schattenEightSpaceLinearEquiv B)))
    (fun c A B => by
      simpa only [map_smul, RingHom.id_apply] using
        representedTracialL4ScalarSandwich_smul_left (G := G)
          c (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B) x)
    (fun A B₁ B₂ => by
      simpa only [map_add, ContinuousLinearMap.add_apply] using
        congrArg (fun f => f x) (representedTracialL4ScalarSandwich_add_right (G := G)
          (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B₁)
          (schattenEightSpaceLinearEquiv B₂)))
    (fun c A B => by
      simpa only [map_smul, RingHom.id_apply] using
        representedTracialL4ScalarSandwich_smul_right (G := G)
          c (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B) x)

/-- The actual completed scalar action as a continuous bilinear map on S8 weights. -/
def representedTracialL4SandwichBilinear
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  ({ toFun := fun A => (representedTracialL4SandwichBilinearLinear (G := G) (ι := ι) x A).toContinuousLinearMap
     map_add' := fun A₁ A₂ => by
       apply ContinuousLinearMap.ext
       intro B
       exact congrArg (fun f => f B)
         ((representedTracialL4SandwichBilinearLinear (G := G) (ι := ι) x).map_add A₁ A₂)
     map_smul' := fun c A => by
       apply ContinuousLinearMap.ext
       intro B
       exact congrArg (fun f => f B)
         ((representedTracialL4SandwichBilinearLinear (G := G) (ι := ι) x).map_smul c A) } :
    SchattenEightSpace ι ι →ₗ[ℂ] SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)).toContinuousLinearMap

@[simp] theorem representedTracialL4SandwichBilinear_apply
    (x : representedTracialL4Completion (G := G) (ι := ι))
    (A B : SchattenEightSpace ι ι) :
    representedTracialL4SandwichBilinear (G := G) (ι := ι) x A B =
      representedTracialL4ScalarSandwich (G := G)
        (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B) x := rfl

/-- The concrete sandwich representation is linear in the completed L4 element. -/
def representedTracialL4SandwichRepresentation :
    representedTracialL4Completion (G := G) (ι := ι) →ₗ[ℂ]
      SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
        representedTracialL4Completion (G := G) (ι := ι) where
  toFun := representedTracialL4SandwichBilinear (G := G) (ι := ι)
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.ext
    intro B
    exact (representedTracialL4ScalarSandwich (G := G)
      (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B)).map_add x y
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.ext
    intro B
    exact (representedTracialL4ScalarSandwich (G := G)
      (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B)).map_smul c x

theorem representedTracialL4SandwichRepresentation_injective :
    Function.Injective (representedTracialL4SandwichRepresentation (G := G) (ι := ι)) := by
  intro x y h
  let I : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm 1
  have hI := congrArg (fun f => f I I) h
  change representedTracialL4SandwichBilinear (G := G) (ι := ι) x I I =
    representedTracialL4SandwichBilinear (G := G) (ι := ι) y I I at hI
  simpa only [representedTracialL4SandwichBilinear_apply, I, LinearEquiv.apply_symm_apply,
    representedTracialL4ScalarSandwich_one, ContinuousLinearMap.id_apply] using hI

/-- The concrete S8 sandwich norm, with the unnormalized completed trace norm inside. -/
def representedTracialL4SandwichNorm
    (x : representedTracialL4Completion (G := G) (ι := ι)) : ℝ :=
  ‖representedTracialL4SandwichRepresentation (G := G) (ι := ι) x‖

theorem representedTracialL4SandwichNorm_nonneg
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    0 ≤ representedTracialL4SandwichNorm (G := G) (ι := ι) x := norm_nonneg _

@[simp] theorem representedTracialL4SandwichNorm_zero :
    representedTracialL4SandwichNorm (G := G) (ι := ι)
      (0 : representedTracialL4Completion (G := G) (ι := ι)) = 0 := by
  simp only [representedTracialL4SandwichNorm, map_zero, norm_zero]

@[simp] theorem representedTracialL4SandwichNorm_eq_zero_iff
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) x = 0 ↔ x = 0 := by
  rw [representedTracialL4SandwichNorm, norm_eq_zero,
    ← map_zero (representedTracialL4SandwichRepresentation (G := G) (ι := ι))]
  exact (representedTracialL4SandwichRepresentation_injective (G := G) (ι := ι)).eq_iff

theorem representedTracialL4SandwichNorm_add_le
    (x y : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) (x + y) ≤
      representedTracialL4SandwichNorm (G := G) (ι := ι) x + representedTracialL4SandwichNorm (G := G) (ι := ι) y := by
  simpa only [representedTracialL4SandwichNorm, map_add] using
    norm_add_le (representedTracialL4SandwichRepresentation (G := G) (ι := ι) x)
      (representedTracialL4SandwichRepresentation (G := G) (ι := ι) y)

@[simp] theorem representedTracialL4SandwichNorm_smul
    (c : ℂ) (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) (c • x) =
      ‖c‖ * representedTracialL4SandwichNorm (G := G) (ι := ι) x := by
  letI : Module ℂ (SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)) := ContinuousLinearMap.module
  letI : Module ℂ (SchattenEightSpace ι ι →L[ℂ] SchattenEightSpace ι ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι)) := ContinuousLinearMap.module
  change ‖representedTracialL4SandwichRepresentation (G := G) (ι := ι) (c • x)‖ =
    ‖c‖ * ‖representedTracialL4SandwichRepresentation (G := G) (ι := ι) x‖
  exact (congrArg norm
    ((representedTracialL4SandwichRepresentation (G := G) (ι := ι)).map_smul' c x)).trans
      (norm_smul c (representedTracialL4SandwichRepresentation (G := G) (ι := ι) x))

/-- Each literal scalar test is bounded by the sandwich norm. -/
theorem representedTracialL4SandwichNorm_bound
    (x : representedTracialL4Completion (G := G) (ι := ι)) (A B : Matrix ι ι ℂ) :
    ‖representedTracialL4ScalarSandwich (G := G) A B x‖ ≤
      representedTracialL4SandwichNorm (G := G) (ι := ι) x * schattenEight A * schattenEight B :=
  (representedTracialL4SandwichRepresentation (G := G) (ι := ι) x).le_opNorm₂
    (schattenEightSpaceLinearEquiv.symm A) (schattenEightSpaceLinearEquiv.symm B)

/-- A uniform bound on all S8 scalar tests bounds the actual bilinear norm. -/
theorem representedTracialL4SandwichNorm_le
    (x : representedTracialL4Completion (G := G) (ι := ι)) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ A B : Matrix ι ι ℂ,
      ‖representedTracialL4ScalarSandwich (G := G) A B x‖ ≤
        D * schattenEight A * schattenEight B) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) x ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ hD
  intro A B
  exact hbound (schattenEightSpaceLinearEquiv A) (schattenEightSpaceLinearEquiv B)

end SandwichNorm

end Parcet.GroupTrace
