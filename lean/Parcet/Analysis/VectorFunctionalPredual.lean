import Parcet.Analysis.VectorFunctionalSpace
import Parcet.Analysis.DualIsometryEquiv

/-!
# A genuine predual of a concrete bicommutant algebra

The Banach space is the norm-closed span of vector functionals in the
ordinary operator dual. A functional on that space determines a bounded
sesquilinear form. Riesz representation produces an operator, and the
commutant identities force it into the original bicommutant algebra.
Thus evaluation identifies the algebra isometrically with the full dual
of this independently constructed Banach space.
-/

noncomputable section

namespace Parcet.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] vectorFunctionalAlgebraGroup vectorFunctionalAlgebraSpace
  vectorFunctionalDualGroup vectorFunctionalDualSpace vectorFunctionalClosedGroup
  vectorFunctionalClosedSeminormedGroup vectorFunctionalClosedSpace

local notation "⟪" x ", " y "⟫" => @inner ℂ H _ x y

/-- Apply a functional on the vector-functional closure to its defining
bounded sesquilinear family. -/
def vectorFunctionalDualForm (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ H (VectorFunctionalSpace S) ℂ F).comp
    (vectorFunctionalSesq S)

@[simp] theorem vectorFunctionalDualForm_apply (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ) (ξ η : H) :
    vectorFunctionalDualForm S F ξ η = F (vectorFunctionalElement S ξ η) := rfl

/-- The actual operator reconstructed by Hilbert-space Riesz representation. -/
def vectorFunctionalDualOperator (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ) : H →L[ℂ] H :=
  star (InnerProductSpace.continuousLinearMapOfBilin (vectorFunctionalDualForm S F))

theorem vectorFunctionalDualOperator_inner (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ) (ξ η : H) :
    ⟪ξ, vectorFunctionalDualOperator S F η⟫ = F (vectorFunctionalElement S ξ η) := by
  rw [vectorFunctionalDualOperator, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem vectorFunctionalDualOperator_apply_norm_le (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ) (η : H) :
    ‖vectorFunctionalDualOperator S F η‖ ≤ ‖F‖ * ‖η‖ := by
  let ξ := vectorFunctionalDualOperator S F η
  have hinner : ‖⟪ξ, ξ⟫‖ = ‖ξ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  have hb : ‖ξ‖ ^ 2 ≤ ‖F‖ * (‖ξ‖ * ‖η‖) := by
    rw [← hinner]
    change ‖⟪ξ, vectorFunctionalDualOperator S F η⟫‖ ≤ _
    rw [vectorFunctionalDualOperator_inner]
    exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (vectorFunctionalElement_norm_le S ξ η) (norm_nonneg F))
  change ‖ξ‖ ≤ ‖F‖ * ‖η‖
  nlinarith [norm_nonneg ξ, mul_nonneg (norm_nonneg F) (norm_nonneg η)]

theorem vectorFunctionalDualOperator_norm_le (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ) :
    ‖vectorFunctionalDualOperator S F‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
    (vectorFunctionalDualOperator_apply_norm_le S F)

/-- The commutant gives literal equalities between the generating functionals. -/
theorem vectorFunctionalElement_commutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (R : H →L[ℂ] H) (hR : R ∈ Set.centralizer (S : Set (H →L[ℂ] H)))
    (ξ η : H) :
    vectorFunctionalElement S (star R ξ) η = vectorFunctionalElement S ξ (R η) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro A
  change ⟪star R ξ, (A : H →L[ℂ] H) η⟫ = ⟪ξ, (A : H →L[ℂ] H) (R η)⟫
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun z : H => ⟪ξ, z⟫)
    (congrArg (fun T : H →L[ℂ] H => T η) (hR A A.property).symm)

theorem vectorFunctionalDualOperator_commutes (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : VectorFunctionalSpace S →L[ℂ] ℂ)
    (R : H →L[ℂ] H) (hR : R ∈ Set.centralizer (S : Set (H →L[ℂ] H))) :
    R * vectorFunctionalDualOperator S F = vectorFunctionalDualOperator S F * R := by
  apply ContinuousLinearMap.ext
  intro η
  apply ext_inner_left ℂ
  intro ξ
  change ⟪ξ, R (vectorFunctionalDualOperator S F η)⟫ =
    ⟪ξ, vectorFunctionalDualOperator S F (R η)⟫
  calc
    _ = ⟪star R ξ, vectorFunctionalDualOperator S F η⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = F (vectorFunctionalElement S (star R ξ) η) :=
      vectorFunctionalDualOperator_inner S F _ _
    _ = F (vectorFunctionalElement S ξ (R η)) := by
      rw [vectorFunctionalElement_commutant S R hR]
    _ = _ := (vectorFunctionalDualOperator_inner S F _ _).symm

/-- Bicommutant closure, rather than an assumed predual, puts the Riesz
operator back into the original represented algebra. -/
theorem vectorFunctionalDualOperator_mem (M : VonNeumannAlgebra H)
    (F : VectorFunctionalSpace M.toStarSubalgebra →L[ℂ] ℂ) :
    vectorFunctionalDualOperator M.toStarSubalgebra F ∈ M.toStarSubalgebra := by
  change vectorFunctionalDualOperator M.toStarSubalgebra F ∈ (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer]
  intro R hR
  exact vectorFunctionalDualOperator_commutes M.toStarSubalgebra F R hR

theorem vectorFunctionalDualOperator_evaluation
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (A : S) :
    vectorFunctionalDualOperator S (vectorFunctionalEvaluation S A) =
      (A : H →L[ℂ] H) := by
  apply ContinuousLinearMap.ext
  intro η
  apply ext_inner_left ℂ
  intro ξ
  rw [vectorFunctionalDualOperator_inner]
  rfl

/-- Evaluation preserves exactly the original operator norm. -/
theorem vectorFunctionalEvaluation_norm (S : StarSubalgebra ℂ (H →L[ℂ] H)) (A : S) :
    ‖vectorFunctionalEvaluation S A‖ = ‖A‖ := by
  apply le_antisymm (vectorFunctionalEvaluation_norm_le S A)
  have h := vectorFunctionalDualOperator_norm_le S (vectorFunctionalEvaluation S A)
  rw [vectorFunctionalDualOperator_evaluation] at h
  exact h

/-- Evaluation is algebraically complex linear in the operator. -/
def vectorFunctionalEvaluationLinear (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    S →ₗ[ℂ] (VectorFunctionalSpace S →L[ℂ] ℂ) where
  toFun := vectorFunctionalEvaluation S
  map_add' A B := by
    ext φ
    exact (φ : S →L[ℂ] ℂ).map_add A B
  map_smul' c A := by
    ext φ
    exact (φ : S →L[ℂ] ℂ).map_smul c A

def vectorFunctionalEvaluationIsometry (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    S →ₗᵢ[ℂ] (VectorFunctionalSpace S →L[ℂ] ℂ) where
  toLinearMap := vectorFunctionalEvaluationLinear S
  norm_map' := vectorFunctionalEvaluation_norm S

/-- Every functional on the constructed complete space comes from an actual
operator of the bicommutant algebra. -/
theorem vectorFunctionalEvaluation_surjective (M : VonNeumannAlgebra H) :
    Function.Surjective (vectorFunctionalEvaluation M.toStarSubalgebra) := by
  intro F
  let A : M.toStarSubalgebra :=
    ⟨vectorFunctionalDualOperator M.toStarSubalgebra F, vectorFunctionalDualOperator_mem M F⟩
  refine ⟨A, ?_⟩
  apply vectorFunctionalSpace_dual_ext M.toStarSubalgebra
  intro ξ η
  exact vectorFunctionalDualOperator_inner M.toStarSubalgebra F ξ η

/-- A genuine independent Banach predual of every concrete bicommutant algebra. -/
def vectorFunctionalPredualEquiv (M : VonNeumannAlgebra H) :
    M.toStarSubalgebra ≃ₗᵢ[ℂ]
      (VectorFunctionalSpace M.toStarSubalgebra →L[ℂ] ℂ) :=
  LinearIsometryEquiv.ofSurjective (vectorFunctionalEvaluationIsometry M.toStarSubalgebra)
    (vectorFunctionalEvaluation_surjective M)

@[simp] theorem vectorFunctionalPredualEquiv_apply (M : VonNeumannAlgebra H)
    (A : M.toStarSubalgebra) (φ : VectorFunctionalSpace M.toStarSubalgebra) :
    vectorFunctionalPredualEquiv M A φ = (φ : M.toStarSubalgebra →L[ℂ] ℂ) A := rfl

/-- Transport to an independently described subspace of the same ordinary
dual, once equality with the vector-functional closure has been proved. -/
def vectorFunctionalPredualOfSubmodule (M : VonNeumannAlgebra H)
    (P : Submodule ℂ (M.toStarSubalgebra →L[ℂ] ℂ))
    (hP : P = vectorFunctionalClosedSubmodule M.toStarSubalgebra) :
    M.toStarSubalgebra ≃ₗᵢ[ℂ] (P →L[ℂ] ℂ) :=
  (vectorFunctionalPredualEquiv M).trans
    (dualPullbackIsometryEquiv (LinearIsometryEquiv.ofEq _ _ hP))

@[simp] theorem vectorFunctionalPredualOfSubmodule_apply (M : VonNeumannAlgebra H)
    (P : Submodule ℂ (M.toStarSubalgebra →L[ℂ] ℂ))
    (hP : P = vectorFunctionalClosedSubmodule M.toStarSubalgebra)
    (A : M.toStarSubalgebra) (φ : P) :
    vectorFunctionalPredualOfSubmodule M P hP A φ =
      (φ : M.toStarSubalgebra →L[ℂ] ℂ) A := rfl

end Parcet.Analysis
