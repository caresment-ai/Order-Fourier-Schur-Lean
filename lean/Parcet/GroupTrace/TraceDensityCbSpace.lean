import Parcet.GroupTrace.TraceDensityCbCarrier

/-! # Inclusion and evaluation for the independent complete cb L1 endpoint -/

noncomputable section
namespace Parcet.GroupTrace
open Parcet.Analysis
universe uG uι
variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]
attribute [local instance] representedL1CbDensityNormedGroup representedL1CbDensitySeminormedGroup
  representedL1CbDensityAddCommGroup representedL1CbDensityAddCommMonoid
  representedL1CbDensityNormedSpace representedL1CbDensityModule

/-- The literal projection from the cb-normed density copy. -/
noncomputable def representedL1CbToDensityLinear :
    representedL1CbSpace G ι →ₗ[ℂ] ↥(representedTraceDensitySpace (G := G) (ι := ι)) where
  toFun x := x.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The literal constructor of the cb-normed density copy. -/
noncomputable def representedL1CbFromDensityLinear :
    ↥(representedTraceDensitySpace (G := G) (ι := ι)) →ₗ[ℂ] representedL1CbSpace G ι where
  toFun x := ULift.up x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def representedL1CbToDensity :
    representedL1CbSpace G ι →L[ℂ] ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
  (representedL1CbToDensityLinear (G := G) (ι := ι)).mkContinuous
    ((Fintype.card ι : ℝ) ^ 2)
    (fun x => representedTraceDensity_norm_le_cbNorm (G := G) (ι := ι) x.down)

noncomputable def representedL1CbFromDensity :
    ↥(representedTraceDensitySpace (G := G) (ι := ι)) →L[ℂ] representedL1CbSpace G ι :=
  (representedL1CbFromDensityLinear (G := G) (ι := ι)).mkContinuous 1
    (fun x => (representedL1DensityCbNorm_le_density (G := G) (ι := ι) x).trans_eq
      (one_mul ‖x‖).symm)

noncomputable def representedL1CbSpaceLinearEquiv :
    representedL1CbSpace G ι ≃ₗ[ℂ] ↥(representedTraceDensitySpace (G := G) (ι := ι)) where
  toLinearMap := representedL1CbToDensityLinear (G := G) (ι := ι)
  invFun x := ULift.up x
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Both continuous directions use the two actual proved endpoint norm comparisons. -/
noncomputable def representedL1CbSpaceEquiv :
    representedL1CbSpace G ι ≃L[ℂ] ↥(representedTraceDensitySpace (G := G) (ι := ι)) where
  toLinearEquiv := representedL1CbSpaceLinearEquiv (G := G) (ι := ι)
  continuous_toFun := (representedL1CbToDensity (G := G) (ι := ι)).continuous
  continuous_invFun := (representedL1CbFromDensity (G := G) (ι := ι)).continuous

theorem representedL1CbSpace_norm (x : representedL1CbSpace G ι) :
    ‖x‖ = representedL1DensityCbNorm (G := G) (ι := ι)
      (representedL1CbSpaceEquiv (G := G) (ι := ι) x) := rfl

/-- Completeness follows from the proved equivalence of endpoint norms. -/
instance representedL1CbSpace_completeSpace : CompleteSpace (representedL1CbSpace G ι) := by
  let e := representedL1CbSpaceEquiv (G := G) (ι := ι)
  let u : representedL1CbSpace G ι ≃ᵤ ↥(representedTraceDensitySpace (G := G) (ι := ι)) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

/-- The bounded-algebra inclusion into the independently constructed L1 matrix endpoint. -/
noncomputable def representedL1CbInclusion :
    matrixActionRange (G := G) (ι := ι) →L[ℂ] representedL1CbSpace G ι :=
  (representedL1CbSpaceEquiv (G := G) (ι := ι)).symm.toContinuousLinearMap.comp
    (representedTraceDensityInclusion (G := G) (ι := ι))

@[simp] theorem representedL1CbSpaceEquiv_inclusion
    (X : matrixActionRange (G := G) (ι := ι)) :
    representedL1CbSpaceEquiv (G := G) (ι := ι) (representedL1CbInclusion (G := G) (ι := ι) X) =
      representedTraceDensityInclusion (G := G) (ι := ι) X :=
  (representedL1CbSpaceEquiv (G := G) (ι := ι)).apply_symm_apply _

theorem representedL1CbInclusion_norm
    (X : matrixActionRange (G := G) (ι := ι)) :
    ‖representedL1CbInclusion (G := G) (ι := ι) X‖ =
      representedL1DensityCbNorm (G := G) (ι := ι)
        (representedTraceDensityInclusion (G := G) (ι := ι) X) :=
  (representedL1CbSpace_norm (representedL1CbInclusion (G := G) (ι := ι) X)).trans
    (congrArg (representedL1DensityCbNorm (G := G) (ι := ι))
      (representedL1CbSpaceEquiv_inclusion (G := G) (ι := ι) X))

theorem representedL1CbInclusion_injective :
    Function.Injective (representedL1CbInclusion (G := G) (ι := ι)) :=
  (representedL1CbSpaceEquiv (G := G) (ι := ι)).symm.injective.comp
    (representedTraceDensityInclusion_injective (G := G) (ι := ι))

theorem representedL1CbInclusion_dense :
    DenseRange (representedL1CbInclusion (G := G) (ι := ι)) :=
  (representedL1CbSpaceEquiv (G := G) (ι := ι)).symm.surjective.denseRange.comp
    (representedTraceDensityInclusion_dense (G := G) (ι := ι))
    (representedL1CbSpaceEquiv (G := G) (ι := ι)).symm.continuous

/-- Actual evaluation of an endpoint density against a bounded represented operator. -/
noncomputable def representedL1CbEvaluation :
    representedL1CbSpace G ι →L[ℂ] (matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) :=
  (representedTraceDensitySpace (G := G) (ι := ι)).subtypeL.comp
    (representedL1CbSpaceEquiv (G := G) (ι := ι)).toContinuousLinearMap

@[simp] theorem representedL1CbEvaluation_apply
    (x : representedL1CbSpace G ι) (Y : matrixActionRange (G := G) (ι := ι)) :
    representedL1CbEvaluation (G := G) (ι := ι) x Y =
      (representedL1CbSpaceEquiv (G := G) (ι := ι) x :
        matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) Y := rfl

@[simp] theorem representedL1CbEvaluation_inclusion
    (X Y : matrixActionRange (G := G) (ι := ι)) :
    representedL1CbEvaluation (G := G) (ι := ι)
        (representedL1CbInclusion (G := G) (ι := ι) X) Y =
      representedTrace (G := G) (ι := ι) (X * Y) := by
  rw [representedL1CbEvaluation_apply, representedL1CbSpaceEquiv_inclusion,
    representedTraceDensityInclusion_apply]

/-- Bounded represented operators separate the actual endpoint densities. -/
theorem representedL1CbEvaluation_injective :
    Function.Injective (representedL1CbEvaluation (G := G) (ι := ι)) := by
  intro x y h
  apply (representedL1CbSpaceEquiv (G := G) (ι := ι)).injective
  apply Subtype.ext
  exact h

end Parcet.GroupTrace
