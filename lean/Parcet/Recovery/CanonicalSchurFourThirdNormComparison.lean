import Parcet.Recovery.CanonicalSchurFourThirdMultiplier

/-! # Finite canonical dual actions and actual global q operator corners -/

noncomputable section
namespace Parcet.Recovery

attribute [local instance] Classical.propDecidable

variable {I A G : Type*} [Group G] [Fintype A] [DecidableEq A]

theorem finiteSectionSchurFourThirdSandwich_opNorm_le_canonical (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    ‖finiteSectionSchurFourThirdSandwich (fun i => w (e i)) a n‖ ≤
      ‖canonicalSchurFourThirdAmplification w a hne n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro X
  rw [finiteFourThirdSandwichSpace_norm, finiteFourThirdSandwichSpace_norm,
    finiteSectionSchurFourThirdSandwich_matrix]
  exact finiteSectionSchur_fourThirdSandwich_bound_by_canonical e w a hne n
    (finiteFourThirdSandwichSpaceLinearEquiv X)

theorem finiteFullDualMatrixSchur_opNorm_le_canonical (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    ‖finiteFullDualMatrixSchur (fun i => w (e i)) a n‖ ≤
      ‖canonicalSchurFourThirdAmplification w a hne n‖ := by
  rw [finiteFullDualMatrixSchur_opNorm]
  exact finiteSectionSchurFourThirdSandwich_opNorm_le_canonical e w a hne n

omit [Group G] [Fintype A] [DecidableEq A] in
/-- Full finite base corners norm every actual Schatten four-thirds operator. -/
theorem operatorSchattenFourThird_norm_le_of_base_corners (n : ℕ)
    (T : OperatorSchattenFourThird (I × Fin n)) (D : ℝ)
    (hD : ∀ s : Finset I,
      schattenFourThird (operatorSchattenFourThirdFiniteMatrix
        (canonicalSchurCornerEmbedding s n) T) ≤ D) :
    ‖T‖ ≤ D := by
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
  exact (schattenFourThird_submatrix_le e _).trans (hD s)

end Parcet.Recovery
