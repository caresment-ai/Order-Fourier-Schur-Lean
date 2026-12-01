import Parcet.Analysis.VectorFunctionalPredual
import Parcet.Analysis.TraceDensitySpace
import Parcet.Analysis.DualIsometryEquiv

/-!
# Comparing cyclic trace densities with vector functionals

For a concrete algebra with a cyclic tracial vector, the closure of the
bounded trace-density functionals equals the independently constructed
closed span of vector functionals. The proof uses continuity of vector
functionals and actual cyclic density, not a predual identification as a
hypothesis.
-/

noncomputable section

namespace Parcet.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] vectorFunctionalAlgebraGroup vectorFunctionalAlgebraSpace
  vectorFunctionalDualGroup vectorFunctionalDualSpace vectorFunctionalClosedGroup
  vectorFunctionalClosedSeminormedGroup vectorFunctionalClosedSpace

local notation "⟪" x ", " y "⟫" => @inner ℂ H _ x y

theorem continuous_concreteVectorFunctional_left
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (η : H) :
    Continuous (fun ξ : H => concreteVectorFunctional S ξ η) :=
  continuous_subtype_val.comp (((vectorFunctionalSesq S).flip η).continuous)

theorem continuous_concreteVectorFunctional_right
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    Continuous (fun η : H => concreteVectorFunctional S ξ η) :=
  continuous_subtype_val.comp ((vectorFunctionalSesq S ξ).continuous)

variable (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))]

local instance vectorTraceDensityCStar : CStarAlgebra S :=
  StarSubalgebra.cstarAlgebra (A := H →L[ℂ] H) S

theorem traceDensityFunctional_eq_vector (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫) (Y : S) :
    traceDensityFunctional τ Y = concreteVectorFunctional S ((star Y : H →L[ℂ] H) Ω) Ω := by
  apply ContinuousLinearMap.ext
  intro X
  rw [traceDensityFunctional_apply, hτ, concreteVectorFunctional_apply]
  change ⟪Ω, (Y : H →L[ℂ] H) ((X : H →L[ℂ] H) Ω)⟫ =
    ⟪star (Y : H →L[ℂ] H) Ω, (X : H →L[ℂ] H) Ω⟫
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem concreteVectorFunctional_cyclic_eq_density (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫)
    (htr : ∀ A B : S, τ (A * B) = τ (B * A)) (A B : S) :
    concreteVectorFunctional S ((A : H →L[ℂ] H) Ω) ((B : H →L[ℂ] H) Ω) =
      traceDensityFunctional τ (B * star A) := by
  apply ContinuousLinearMap.ext
  intro X
  rw [concreteVectorFunctional_apply, traceDensityFunctional_apply]
  calc
    _ = τ (star A * X * B) := by
      rw [hτ]
      change ⟪(A : H →L[ℂ] H) Ω, (X : H →L[ℂ] H) ((B : H →L[ℂ] H) Ω)⟫ =
        ⟪Ω, star (A : H →L[ℂ] H) ((X : H →L[ℂ] H) ((B : H →L[ℂ] H) Ω))⟫
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by rw [htr (star A * X) B, mul_assoc]

theorem traceDensityClosedSubmodule_le_vector (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫) :
    traceDensityClosedSubmodule τ ≤ vectorFunctionalClosedSubmodule S := by
  apply Submodule.topologicalClosure_minimal
  · rintro _ ⟨Y, rfl⟩
    rw [traceDensityLinearMap_apply, traceDensityFunctional_eq_vector S τ Ω hτ Y]
    exact (vectorFunctionalElement S ((star Y : H →L[ℂ] H) Ω) Ω).property
  · exact Submodule.isClosed_topologicalClosure (vectorFunctionalSpan S)

theorem concreteVectorFunctional_mem_traceClosure_of_cyclic (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫)
    (htr : ∀ A B : S, τ (A * B) = τ (B * A))
    (hcyclic : DenseRange (fun A : S => (A : H →L[ℂ] H) Ω))
    (ξ η : H) : concreteVectorFunctional S ξ η ∈ traceDensityClosedSubmodule τ := by
  have hclosed : IsClosed (traceDensityClosedSubmodule τ : Set (S →L[ℂ] ℂ)) :=
    (isClosed_closure : IsClosed (closure (Set.range (fun Y : S => traceDensityFunctional τ Y))))
  have hab (A B : S) : concreteVectorFunctional S
      ((A : H →L[ℂ] H) Ω) ((B : H →L[ℂ] H) Ω) ∈ traceDensityClosedSubmodule τ := by
    rw [concreteVectorFunctional_cyclic_eq_density S τ Ω hτ htr A B]
    exact Submodule.le_topologicalClosure _ ⟨B * star A, rfl⟩
  have hleft (B : S) (ξ : H) : concreteVectorFunctional S ξ
      ((B : H →L[ℂ] H) Ω) ∈ traceDensityClosedSubmodule τ :=
    isClosed_property hcyclic
      (hclosed.preimage (continuous_concreteVectorFunctional_left S _)) (fun A => hab A B) ξ
  exact isClosed_property hcyclic
    (hclosed.preimage (continuous_concreteVectorFunctional_right S ξ)) (fun B => hleft B ξ) η

/-- The trace-density completion equals the independently constructed
vector-functional predual whenever the trace vector is cyclic. -/
theorem traceDensityClosedSubmodule_eq_vector_of_cyclic (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫)
    (htr : ∀ A B : S, τ (A * B) = τ (B * A))
    (hcyclic : DenseRange (fun A : S => (A : H →L[ℂ] H) Ω)) :
    traceDensityClosedSubmodule τ = vectorFunctionalClosedSubmodule S := by
  apply le_antisymm (traceDensityClosedSubmodule_le_vector S τ Ω hτ)
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    exact concreteVectorFunctional_mem_traceClosure_of_cyclic S τ Ω hτ htr hcyclic ξ η
  · exact (isClosed_closure :
      IsClosed (closure (Set.range (fun Y : S => traceDensityFunctional τ Y))))

/-- The identity on the ambient operator dual transports the two independently
constructed closed spaces once cyclicity has been proved. -/
def cyclicTraceDensityVectorEquiv (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫)
    (htr : ∀ A B : S, τ (A * B) = τ (B * A))
    (hcyclic : DenseRange (fun A : S => (A : H →L[ℂ] H) Ω)) :
    TraceDensitySpace τ ≃ₗᵢ[ℂ] VectorFunctionalSpace S :=
  LinearIsometryEquiv.ofEq _ _
    (traceDensityClosedSubmodule_eq_vector_of_cyclic S τ Ω hτ htr hcyclic)

@[simp] theorem cyclicTraceDensityVectorEquiv_coe (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫)
    (htr : ∀ A B : S, τ (A * B) = τ (B * A))
    (hcyclic : DenseRange (fun A : S => (A : H →L[ℂ] H) Ω))
    (φ : TraceDensitySpace τ) :
    (cyclicTraceDensityVectorEquiv S τ Ω hτ htr hcyclic φ : S →L[ℂ] ℂ) = φ := rfl

theorem vectorTrace_star_mul_inner (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫) (X Y : S) :
    τ (star X * Y) = ⟪(X : H →L[ℂ] H) Ω, (Y : H →L[ℂ] H) Ω⟫ := by
  rw [hτ]
  change ⟪Ω, star (X : H →L[ℂ] H) ((Y : H →L[ℂ] H) Ω)⟫ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem vectorTrace_positive (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫) (Y : S) :
    0 ≤ (τ (star Y * Y)).re := by
  rw [vectorTrace_star_mul_inner S τ Ω hτ]
  exact inner_self_nonneg (𝕜 := ℂ) (x := (Y : H →L[ℂ] H) Ω)

theorem vectorTrace_secondRoot (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫) (Y : S) :
    Real.sqrt (τ (star Y * Y)).re = ‖(Y : H →L[ℂ] H) Ω‖ := by
  have he : (τ (star Y * Y)).re = ‖(Y : H →L[ℂ] H) Ω‖ ^ 2 :=
    (congrArg Complex.re (vectorTrace_star_mul_inner S τ Ω hτ Y Y)).trans
      (norm_sq_eq_re_inner (𝕜 := ℂ) ((Y : H →L[ℂ] H) Ω)).symm
  rw [he, Real.sqrt_sq (norm_nonneg _)]

theorem vectorTrace_cauchy_schwarz (τ : S →L[ℂ] ℂ) (Ω : H)
    (hτ : ∀ A : S, τ A = ⟪Ω, (A : H →L[ℂ] H) Ω⟫)
    (htr : ∀ A B : S, τ (A * B) = τ (B * A)) (X Y : S) :
    ‖τ (X * Y)‖ ≤ Real.sqrt (τ (star X * X)).re * Real.sqrt (τ (star Y * Y)).re := by
  have hi := vectorTrace_star_mul_inner S τ Ω hτ (star X) Y
  rw [star_star] at hi
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (((star X : S) : H →L[ℂ] H) Ω) ((Y : H →L[ℂ] H) Ω)
  rw [← hi, ← vectorTrace_secondRoot S τ Ω hτ (star X),
    ← vectorTrace_secondRoot S τ Ω hτ Y, star_star, htr X (star X)] at h
  exact h

end Parcet.Analysis
