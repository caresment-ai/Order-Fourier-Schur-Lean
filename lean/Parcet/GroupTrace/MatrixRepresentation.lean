import Parcet.GroupTrace.Regular
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ConjTranspose

/-!
# Finite block representation on the Hilbert direct sum

Matrices over the concrete group algebra act on a finite Hilbert sum of the
regular Hilbert space. The Hilbert sum uses the L2 norm, including empty index
types. The representation is faithful and preserves multiplication and adjoints.
No norm on the type of matrices is introduced or identified with a cb norm.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uΩ uG uι

open scoped BigOperators

/-- A finite Hilbert sum of regular coefficient spaces; Ω needs no group structure. -/
abbrev MatrixHilbert (Ω : Type uΩ) (ι : Type uι) [Fintype ι] :=
  PiLp 2 (fun _ : ι => GroupHilbert Ω)

/-- Completeness follows from the product uniformity used by finite PiLp. -/
instance matrixHilbert_completeSpace (Ω : Type uΩ) (ι : Type uι) [Fintype ι] :
    CompleteSpace (MatrixHilbert Ω ι) := by
  change CompleteSpace (ι → GroupHilbert Ω)
  infer_instance

/-- Bounded operators on the finite Hilbert sum. -/
abbrev MatrixOperator (Ω : Type uΩ) (ι : Type uι) [Fintype ι] :=
  MatrixHilbert Ω ι →L[ℂ] MatrixHilbert Ω ι

section HilbertCoordinates

variable {Ω : Type uΩ} {ι : Type uι} [Fintype ι]

/-- One coefficient vector placed in one summand of the finite Hilbert sum. -/
def matrixHilbertSingle (i : ι) (ξ : GroupHilbert Ω) : MatrixHilbert Ω ι := by
  classical
  exact (WithLp.equiv 2 (ι → GroupHilbert Ω)).symm (Pi.single i ξ)

@[simp] theorem matrixHilbertSingle_apply_same (i : ι) (ξ : GroupHilbert Ω) :
    matrixHilbertSingle i ξ i = ξ := by
  classical
  simp [matrixHilbertSingle]

@[simp] theorem matrixHilbertSingle_apply_ne (i j : ι) (ξ : GroupHilbert Ω)
    (h : j ≠ i) : matrixHilbertSingle i ξ j = 0 := by
  classical
  simp [matrixHilbertSingle, h]

@[simp] theorem norm_matrixHilbertSingle (i : ι) (ξ : GroupHilbert Ω) :
    ‖matrixHilbertSingle i ξ‖ = ‖ξ‖ := by
  classical
  exact PiLp.norm_equiv_symm_single 2 (fun _ : ι => GroupHilbert Ω) i ξ

@[simp] theorem matrixHilbertSingle_inner_left (i : ι) (ξ : GroupHilbert Ω)
    (η : MatrixHilbert Ω ι) :
    @inner ℂ _ _ (matrixHilbertSingle i ξ) η = @inner ℂ _ _ ξ (η i) := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [matrixHilbertSingle_apply_same]
  · intro j _ hji
    rw [matrixHilbertSingle_apply_ne i j ξ hji, inner_zero_left]
  · simp

@[simp] theorem matrixHilbertSingle_inner_right (i : ι) (ξ : GroupHilbert Ω)
    (η : MatrixHilbert Ω ι) :
    @inner ℂ _ _ η (matrixHilbertSingle i ξ) = @inner ℂ _ _ (η i) ξ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [matrixHilbertSingle_apply_same]
  · intro j _ hji
    rw [matrixHilbertSingle_apply_ne i j ξ hji, inner_zero_right]
  · simp

end HilbertCoordinates

section Representation

variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι]

/-- The actual bounded block operator. The continuous equivalence is used only
for the construction; all operator norms belong to the Hilbert sum. -/
def matrixAction (X : Matrix ι ι (groupVonNeumann G)) : MatrixOperator G ι :=
  (PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ)
      (β := fun _ : ι => GroupHilbert G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      ∑ j, (X i j : GroupOperator G).comp
        (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : ι => GroupHilbert G) j)))

@[simp] theorem matrixAction_apply (X : Matrix ι ι (groupVonNeumann G))
    (ξ : MatrixHilbert G ι) (i : ι) :
    matrixAction X ξ i = ∑ j, (X i j : GroupOperator G) (ξ j) := by
  change (∑ j, (X i j : GroupOperator G).comp
    (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : ι => GroupHilbert G) j)) ξ = _
  exact ContinuousLinearMap.sum_apply _ _ _

/-- Reading one output block after feeding one input block recovers that matrix entry. -/
@[simp] theorem matrixAction_single_apply (X : Matrix ι ι (groupVonNeumann G))
    (j : ι) (ξ : GroupHilbert G) (i : ι) :
    matrixAction X (matrixHilbertSingle j ξ) i = (X i j : GroupOperator G) ξ := by
  classical
  rw [matrixAction_apply, Finset.sum_eq_single j]
  · rw [matrixHilbertSingle_apply_same]
  · intro k _ hkj
    rw [matrixHilbertSingle_apply_ne j k ξ hkj]
    exact map_zero _
  · simp

@[simp] theorem matrixAction_zero :
    matrixAction (0 : Matrix ι ι (groupVonNeumann G)) = 0 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp [matrixAction_apply]

@[simp] theorem matrixAction_add (X Y : Matrix ι ι (groupVonNeumann G)) :
    matrixAction (X + Y) = matrixAction X + matrixAction Y := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp [matrixAction_apply, Finset.sum_add_distrib]

@[simp] theorem matrixAction_smul (c : ℂ) (X : Matrix ι ι (groupVonNeumann G)) :
    matrixAction (c • X) = c • matrixAction X := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp [matrixAction_apply, Finset.smul_sum]

@[simp] theorem matrixAction_one [DecidableEq ι] :
    matrixAction (1 : Matrix ι ι (groupVonNeumann G)) = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  rw [matrixAction_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply, Ne.symm hji]
  · simp

private theorem groupVN_coe_sum {α : Type*} (s : Finset α)
    (f : α → groupVonNeumann G) :
    ((∑ a ∈ s, f a : groupVonNeumann G) : GroupOperator G) =
      ∑ a ∈ s, (f a : GroupOperator G) :=
  map_sum (groupVonNeumann G).subtype f s

@[simp] theorem matrixAction_mul (X Y : Matrix ι ι (groupVonNeumann G)) :
    matrixAction (X * Y) = matrixAction X * matrixAction Y := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp only [matrixAction_apply, Matrix.mul_apply, groupVN_coe_sum,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, map_sum]
  change (∑ j, ∑ k, (X i k : GroupOperator G) ((Y k j : GroupOperator G) (ξ j))) =
    ∑ k, ∑ j, (X i k : GroupOperator G) ((Y k j : GroupOperator G) (ξ j))
  exact Finset.sum_comm

/-- Conjugate transpose becomes the Hilbert adjoint of the block operator. -/
theorem matrixAction_conjTranspose (X : Matrix ι ι (groupVonNeumann G)) :
    matrixAction X.conjTranspose = ContinuousLinearMap.adjoint (matrixAction X) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  simp only [PiLp.inner_apply, matrixAction_apply, Matrix.conjTranspose_apply,
    sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact ContinuousLinearMap.adjoint_inner_left (X i j : GroupOperator G) (η j) (ξ i)

@[simp] theorem matrixAction_star (X : Matrix ι ι (groupVonNeumann G)) :
    matrixAction (star X) = star (matrixAction X) :=
  matrixAction_conjTranspose X

/-- Faithfulness is proved by probing one input block at a time. -/
theorem matrixAction_injective :
    Function.Injective (matrixAction (G := G) (ι := ι)) := by
  intro X Y h
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro ξ
  have he := congrArg (fun T : MatrixOperator G ι => T (matrixHilbertSingle j ξ) i) h
  simpa only [matrixAction_single_apply] using he

@[simp] theorem matrixAction_eq_zero_iff (X : Matrix ι ι (groupVonNeumann G)) :
    matrixAction X = 0 ↔ X = 0 := by
  rw [← matrixAction_zero]
  exact matrixAction_injective.eq_iff

/-- The concrete finite matrix representation, without installing a norm on Matrix. -/
def matrixActionStarAlgHom [DecidableEq ι] :
    Matrix ι ι (groupVonNeumann G) →⋆ₐ[ℂ] MatrixOperator G ι where
  toFun := matrixAction
  map_zero' := matrixAction_zero
  map_one' := matrixAction_one
  map_add' := matrixAction_add
  map_mul' := matrixAction_mul
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, matrixAction_smul, matrixAction_one]
  map_star' := matrixAction_star

@[simp] theorem matrixActionStarAlgHom_apply [DecidableEq ι]
    (X : Matrix ι ι (groupVonNeumann G)) : matrixActionStarAlgHom X = matrixAction X := rfl

end Representation

end Parcet.GroupTrace
