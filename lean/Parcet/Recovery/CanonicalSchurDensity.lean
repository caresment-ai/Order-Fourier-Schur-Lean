import Parcet.Recovery.CanonicalSchurFiniteEmbedding
import Parcet.Recovery.SchattenSandwichScalarLevel

/-!
# Density and the scalar level of the global canonical matrix space

Every finite kernel is contained in a full finite base corner.  The density
of finite kernels and the proved equivalence of norms therefore give density
of the actual finite Calderón corners in the entire global carrier.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace
attribute [local instance] Classical.propDecidable

variable {I A : Type*} [Fintype A]

theorem finiteKernelFromMatrix_of_supported_range (e : A ↪ I) (K : FiniteKernel I)
    (hK : ∀ i j, K (i, j) ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) :
    finiteKernelFromMatrix e (fun i j => K (e i, e j)) = K := by
  ext ⟨i, j⟩
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hj
      exact finiteKernelFromMatrix_apply e _ a b
    · have hzero : K (e a, j) = 0 := by
        by_contra h
        exact hj (hK (e a) j h).2
      rw [hzero]
      apply finiteKernelFromMatrix_zero_off
      rintro ⟨⟨b, c⟩, h⟩
      exact hj ⟨c, congrArg Prod.snd h⟩
  · have hzero : K (i, j) = 0 := by
      by_contra h
      exact hi (hK i j h).1
    rw [hzero]
    apply finiteKernelFromMatrix_zero_off
    rintro ⟨⟨a, b⟩, h⟩
    exact hi ⟨a, congrArg Prod.fst h⟩

omit [Fintype A] in
theorem finiteKernel_exists_base_corner (n : ℕ) (K : FiniteKernel (I × Fin n)) :
    ∃ s : Finset I, ∃ X : Matrix (s × Fin n) (s × Fin n) ℂ,
      finiteKernelFromMatrix (canonicalSchurCornerEmbedding s n) X = K := by
  let s : Finset I := (finiteKernelCoordinates K).image Prod.fst
  let e := canonicalSchurCornerEmbedding s n
  refine ⟨s, fun i j => K (e i, e j), finiteKernelFromMatrix_of_supported_range e K ?_⟩
  intro i j hij
  have hi := (finiteKernelSupported_coordinates K i j hij).1
  have hj := (finiteKernelSupported_coordinates K i j hij).2
  exact ⟨⟨(⟨i.1, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩, i.2), rfl⟩,
    ⟨(⟨j.1, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩, j.2), rfl⟩⟩

omit [Fintype A] in
theorem canonicalSchurFiniteKernel_mem_corner (n : ℕ) (K : FiniteKernel (I × Fin n)) :
    ∃ s : Finset I, ∃ X : SchattenFourSandwichSpace s (Fin n),
      canonicalSchurFiniteEmbedding (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) n X =
        (canonicalSchurMatrixSpaceEquiv (I := I) n).symm
          (kernelSchattenFourOperatorLinearIsometryEquiv (kernelSchattenFourInclusion K)) := by
  obtain ⟨s, X, hX⟩ := finiteKernel_exists_base_corner n K
  refine ⟨s, (schattenFourSandwichSpaceLinearEquiv (A := s) (ι := Fin n)).symm X, ?_⟩
  apply (canonicalSchurMatrixSpaceLinearEquiv (I := I) n).injective
  change kernelSchattenFourOperatorLinearIsometryEquiv
      (kernelSchattenFourInclusion
        (finiteKernelFromMatrix (canonicalSchurCornerEmbedding s n) X)) =
    kernelSchattenFourOperatorLinearIsometryEquiv (kernelSchattenFourInclusion K)
  rw [hX]

theorem canonicalSchurCalderonEmbedding_image [DecidableEq A]
    (e : A ↪ I) (n : ℕ) (X : SchattenFourSandwichSpace A (Fin n)) :
    canonicalSchurCalderonEmbedding e n (finiteSchattenFourCalderonEquiv (A := A) n X) =
      canonicalSchurFiniteEmbedding e n X := by
  change canonicalSchurFiniteEmbedding e n
      ((finiteSchattenFourCalderonEquiv (A := A) n).symm
        (finiteSchattenFourCalderonEquiv (A := A) n X)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

omit [Fintype A] in
/-- The union of literal finite Calderón corners, not a definition of the global carrier. -/
def canonicalSchurFiniteCornerSet (I : Type*) (n : ℕ) : Set (CanonicalSchurMatrixSpace I n) :=
  {T | ∃ s : Finset I, ∃ X : finiteSchattenFourCalderonSpace s n,
    canonicalSchurCalderonEmbedding (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) n X = T}

omit [Fintype A] in
theorem canonicalSchurFiniteCorners_dense (n : ℕ) :
    Dense (canonicalSchurFiniteCornerSet I n) := by
  let f : KernelSchattenFourCompletion (I × Fin n) →L[ℂ] CanonicalSchurMatrixSpace I n :=
    (canonicalSchurMatrixSpaceEquiv (I := I) n).symm.toContinuousLinearMap.comp
      (kernelSchattenFourOperatorLinearIsometryEquiv (I := I × Fin n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hsur : Function.Surjective f :=
    (canonicalSchurMatrixSpaceEquiv (I := I) n).symm.surjective.comp
      (kernelSchattenFourOperatorLinearIsometryEquiv (I := I × Fin n)).surjective
  have hd : DenseRange (f ∘ kernelSchattenFourCoreToCompletion (I := I × Fin n)) :=
    hsur.denseRange.comp kernelSchattenFourCoreToCompletion_dense f.continuous
  apply hd.mono
  rintro T ⟨Y, rfl⟩
  obtain ⟨s, X, hX⟩ := canonicalSchurFiniteKernel_mem_corner n
    (finiteKernelSchattenFourLinearEquiv Y)
  refine ⟨s, finiteSchattenFourCalderonEquiv (A := s) n X, ?_⟩
  rw [canonicalSchurCalderonEmbedding_image]
  exact hX

omit [Fintype A] in
theorem canonicalSchurMatrixNorm_finOne (T : OperatorSchattenFour (I × Fin 1)) :
    canonicalSchurMatrixNorm 1 T = ‖T‖ := by
  apply le_antisymm (canonicalSchurMatrixNorm_le_norm 1 T)
  simpa only [schattenEight_one_finOne, one_pow, one_mul] using
    norm_le_canonicalSchurMatrixNorm 1 T

omit [Fintype A] in
/-- The scalar level has exactly the genuine S4 norm. -/
def canonicalSchurScalarLevelEquiv :
    CanonicalSchurMatrixSpace I 1 ≃ₗᵢ[ℂ] OperatorSchattenFour (I × Fin 1) where
  toLinearEquiv := canonicalSchurMatrixSpaceLinearEquiv 1
  norm_map' T := (canonicalSchurMatrixNorm_finOne
    (canonicalSchurMatrixSpaceLinearEquiv (I := I) 1 T)).symm

end Parcet.Recovery
