import Parcet.Recovery.CanonicalSchurFourThirdFiniteEmbedding
import Parcet.Recovery.CanonicalSchurDensity

/-!
# Density and the scalar level of the full global q matrix family

Finite matrices of all scalar functionals embed isometrically and their
union is dense in the entire carrier of actual Schatten four-thirds
operators. The first matrix level recovers exactly the ordinary norm.
-/

noncomputable section
namespace Parcet.Recovery

attribute [local instance] Classical.propDecidable

variable {I A : Type*} [Fintype A]

omit [Fintype A] in
theorem canonicalSchurFourThirdFiniteKernel_mem_corner (n : ℕ) (K : FiniteKernel (I × Fin n)) :
    ∃ s : Finset I, ∃ X : FiniteFourThirdSandwichSpace s n,
      canonicalSchurFourThirdFiniteEmbedding (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) n X =
        (canonicalSchurFourThirdMatrixSpaceEquiv (I := I) n).symm
          (kernelSchattenFourThirdOperatorLinearIsometryEquiv (kernelSchattenFourThirdInclusion K)) := by
  obtain ⟨s, X, hX⟩ := finiteKernel_exists_base_corner n K
  refine ⟨s, (finiteFourThirdSandwichSpaceLinearEquiv (A := s) (n := n)).symm X, ?_⟩
  apply (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).injective
  change kernelSchattenFourThirdOperatorLinearIsometryEquiv
      (kernelSchattenFourThirdInclusion
        (finiteKernelFromMatrix (canonicalSchurCornerEmbedding s n) X)) =
    kernelSchattenFourThirdOperatorLinearIsometryEquiv (kernelSchattenFourThirdInclusion K)
  rw [hX]

theorem canonicalSchurFourThirdFullDualEmbedding_image [DecidableEq A]
    (e : A ↪ I) (n : ℕ) (X : FiniteFourThirdSandwichSpace A n) :
    canonicalSchurFourThirdFullDualEmbedding e n (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n) X) =
      canonicalSchurFourThirdFiniteEmbedding e n X := by
  change canonicalSchurFourThirdFiniteEmbedding e n
      ((finiteFourThirdFullDualMatrixEquiv (A := A) (n := n)).symm
        (finiteFourThirdFullDualMatrixEquiv (A := A) (n := n) X)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

omit [Fintype A] in
/-- The union of literal finite full-dual corners, not a definition of the global carrier. -/
def canonicalSchurFourThirdFiniteCornerSet (I : Type*) (n : ℕ) : Set (CanonicalSchurFourThirdMatrixSpace I n) :=
  {T | ∃ s : Finset I, ∃ X : FiniteFullDualMatrixSpace s n,
    canonicalSchurFourThirdFullDualEmbedding (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) n X = T}

omit [Fintype A] in
theorem canonicalSchurFourThirdFiniteCorners_dense (n : ℕ) :
    Dense (canonicalSchurFourThirdFiniteCornerSet I n) := by
  let f : KernelSchattenFourThirdCompletion (I × Fin n) →L[ℂ] CanonicalSchurFourThirdMatrixSpace I n :=
    (canonicalSchurFourThirdMatrixSpaceEquiv (I := I) n).symm.toContinuousLinearMap.comp
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I × Fin n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hsur : Function.Surjective f :=
    (canonicalSchurFourThirdMatrixSpaceEquiv (I := I) n).symm.surjective.comp
      (kernelSchattenFourThirdOperatorLinearIsometryEquiv (I := I × Fin n)).surjective
  have hd : DenseRange (f ∘ kernelSchattenFourThirdCoreToCompletion (I := I × Fin n)) :=
    hsur.denseRange.comp kernelSchattenFourThirdCoreToCompletion_dense f.continuous
  apply hd.mono
  rintro T ⟨Y, rfl⟩
  obtain ⟨s, X, hX⟩ := canonicalSchurFourThirdFiniteKernel_mem_corner n
    (finiteKernelSchattenFourThirdLinearEquiv Y)
  refine ⟨s, finiteFourThirdFullDualMatrixEquiv (A := s) (n := n) X, ?_⟩
  rw [canonicalSchurFourThirdFullDualEmbedding_image]
  exact hX

omit [Fintype A] in
theorem canonicalSchurFourThirdMatrixNorm_finOne (T : OperatorSchattenFourThird (I × Fin 1)) :
    canonicalSchurFourThirdMatrixNorm 1 T = ‖T‖ := by
  apply le_antisymm (canonicalSchurFourThirdMatrixNorm_le_norm 1 T)
  simpa only [schattenEightThird_one_finOne, one_pow, one_mul] using
    norm_le_canonicalSchurFourThirdMatrixNorm 1 T

omit [Fintype A] in
/-- The scalar level has exactly the genuine S4/3 norm. -/
def canonicalSchurFourThirdScalarLevelEquiv :
    CanonicalSchurFourThirdMatrixSpace I 1 ≃ₗᵢ[ℂ] OperatorSchattenFourThird (I × Fin 1) where
  toLinearEquiv := canonicalSchurFourThirdMatrixSpaceLinearEquiv 1
  norm_map' T := (canonicalSchurFourThirdMatrixNorm_finOne
    (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) 1 T)).symm

end Parcet.Recovery
