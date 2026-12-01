import Parcet.Analysis.CalderonInterpolation

/-!
# Coherent structures on the literal Calderón quotient

These are the existing quotient structures, packaged before specializing
the endpoint types. All algebraic fields come from the same normed group
and normed space. No new norm or carrier is introduced.
-/

noncomputable section
namespace Parcet.Analysis

attribute [local instance] calderonRawFamilyGroup calderonRawFamilySeminormedGroup
  calderonRawFamilySpace calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]

noncomputable def calderonQuotientNormedGroup (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    NormedAddCommGroup (CalderonInterpolation j z) := inferInstance

attribute [local instance] calderonQuotientNormedGroup

noncomputable abbrev calderonQuotientSeminormedGroup (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    SeminormedAddCommGroup (CalderonInterpolation j z) :=
  (calderonQuotientNormedGroup j z).toSeminormedAddCommGroup

noncomputable abbrev calderonQuotientAddCommGroup (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    AddCommGroup (CalderonInterpolation j z) :=
  (calderonQuotientNormedGroup j z).toAddCommGroup

noncomputable abbrev calderonQuotientAddCommMonoid (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    AddCommMonoid (CalderonInterpolation j z) :=
  (calderonQuotientNormedGroup j z).toAddCommMonoid

noncomputable abbrev calderonQuotientNorm (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    Norm (CalderonInterpolation j z) :=
  (calderonQuotientNormedGroup j z).toNorm

attribute [local instance] calderonQuotientSeminormedGroup calderonQuotientAddCommGroup
  calderonQuotientAddCommMonoid calderonQuotientNorm

noncomputable def calderonQuotientNormedSpace (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    @NormedSpace ℂ (CalderonInterpolation j z) inferInstance
      (calderonQuotientNormedGroup j z).toSeminormedAddCommGroup := inferInstance

attribute [local instance] calderonQuotientNormedSpace

noncomputable abbrev calderonQuotientModule (j : E₀ →L[ℂ] E₁) (z : ℂ) :
    Module ℂ (CalderonInterpolation j z) := (calderonQuotientNormedSpace j z).toModule

attribute [local instance] calderonQuotientModule

theorem calderonQuotientComplete (j : E₀ →L[ℂ] E₁) (z : ℂ)
    [CompleteSpace E₀] [CompleteSpace E₁] : CompleteSpace (CalderonInterpolation j z) :=
  calderonInterpolationComplete j z

end Parcet.Analysis
