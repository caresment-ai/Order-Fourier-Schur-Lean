import Parcet.Analysis.CalderonSpaceInstances
import Parcet.Analysis.CalderonCore

/-!
# Continuous tests on the literal Calderón quotient

These maps use the coherent existing quotient structures. Packaging
composition before specializing the endpoints keeps its algebraic parents
identical to those used by completed realizations.
-/

noncomputable section
namespace Parcet.Analysis

attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] calderonQuotientNormedGroup calderonQuotientSeminormedGroup
  calderonQuotientAddCommGroup calderonQuotientAddCommMonoid calderonQuotientNorm
  calderonQuotientNormedSpace calderonQuotientModule

variable {E₀ E₁ F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous endpoint test, evaluated on the actual interior value. -/
noncomputable def calderonQuotientTest (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (φ : E₁ →L[ℂ] F) : CalderonInterpolation j z →L[ℂ] F :=
  φ.comp (calderonValue j z)

/-- Continuous tests retain their literal value on the original core. -/
theorem calderonQuotientTest_core (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (φ : E₁ →L[ℂ] F) (x : E₀) :
    calderonQuotientTest j z φ (calderonCoreLinear j z x) = φ (j x) :=
  congrArg φ (calderonValue_core j z x)

/-- Continuous tests evaluate every genuine representative, without a core hypothesis. -/
theorem calderonQuotientTest_class (j : E₀ →L[ℂ] E₁) (z : ℂ)
    (φ : E₁ →L[ℂ] F) (f : CalderonFamily j) :
    calderonQuotientTest j z φ (calderonClass j z f) =
      φ (calderonEvaluation j z f) := rfl

/-- Injective endpoint evaluations separate the entire interpolation quotient. -/
theorem calderonQuotient_eq_of_tests {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    (j : E₀ →L[ℂ] E₁) (z : ℂ) (B : E₁ →L[ℂ] A →L[ℂ] ℂ)
    (hB : Function.Injective B) (u v : CalderonInterpolation j z)
    (h : ∀ a : A,
      calderonQuotientTest j z (B.flip a) u =
        calderonQuotientTest j z (B.flip a) v) : u = v := by
  apply calderonValue_injective j z
  apply hB
  ext a
  exact h a

end Parcet.Analysis
