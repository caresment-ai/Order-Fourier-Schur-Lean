import Parcet.Recovery.FiniteKernelBlockCoordinates
import Parcet.Recovery.FiniteKernelSchattenFourThird

/-! # Uniform block estimates on both finite-kernel cores -/

noncomputable section
namespace Parcet.Recovery
attribute [local instance] Classical.propDecidable
variable {I : Type*} {n : ℕ}

theorem finiteKernel_from_coordinates (K : FiniteKernel I) :
    finiteKernelFromMatrix
      (⟨Subtype.val, Subtype.val_injective⟩ : finiteKernelCoordinates K ↪ I)
      (finiteKernelMatrix (finiteKernelCoordinates K) K) = K := by
  apply finiteKernelFromMatrix_of_supported_range
  intro i j hij
  have h := finiteKernelSupported_coordinates K i j hij
  exact ⟨⟨⟨i, h.1⟩, rfl⟩, ⟨⟨j, h.2⟩, rfl⟩⟩

theorem finiteKernelBlockEntry_fourNorm_le (i j : Fin n)
    (K : FiniteKernel (I × Fin n)) :
    finiteKernelFourNorm (finiteKernelBlockEntry i j K) ≤ finiteKernelFourNorm K := by
  obtain ⟨s, X, hX⟩ := finiteKernel_exists_base_corner n K
  rw [← hX]
  change finiteKernelFourNorm (finiteKernelBlockEntry i j
    (finiteKernelFromMatrix ((⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I).prodMap
      (Function.Embedding.refl (Fin n))) X)) ≤ _
  rw [finiteKernelBlockEntry_fromMatrix, finiteKernelFromMatrix_fourNorm, finiteKernelFromMatrix_fourNorm]
  exact schattenFour_submatrix_le (kernelBlockIndex i) (kernelBlockIndex j) X

theorem finiteKernelBlockInsert_fourNorm (i j : Fin n) (K : FiniteKernel I) :
    finiteKernelFourNorm (finiteKernelBlockInsert i j K) = finiteKernelFourNorm K := by
  rw [← finiteKernel_from_coordinates K]
  rw [finiteKernelBlockInsert_fromMatrix, finiteKernelFromMatrix_fourNorm, finiteKernelFromMatrix_fourNorm]
  exact schattenFour_schattenZeroExtend (kernelBlockIndex i) (kernelBlockIndex j) _

theorem finiteKernelBlockEntry_fourThirdNorm_le (i j : Fin n)
    (K : FiniteKernel (I × Fin n)) :
    finiteKernelFourThirdNorm (finiteKernelBlockEntry i j K) ≤ finiteKernelFourThirdNorm K := by
  obtain ⟨s, X, hX⟩ := finiteKernel_exists_base_corner n K
  rw [← hX]
  change finiteKernelFourThirdNorm (finiteKernelBlockEntry i j
    (finiteKernelFromMatrix ((⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I).prodMap
      (Function.Embedding.refl (Fin n))) X)) ≤ _
  rw [finiteKernelBlockEntry_fromMatrix, finiteKernelFromMatrix_fourThirdNorm, finiteKernelFromMatrix_fourThirdNorm,
    schattenFourThirdSpace_norm_formula, schattenFourThirdSpace_norm_formula,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact schattenFourThird_submatrix_two_le (kernelBlockIndex i) (kernelBlockIndex j) X

theorem finiteKernelBlockInsert_fourThirdNorm (i j : Fin n) (K : FiniteKernel I) :
    finiteKernelFourThirdNorm (finiteKernelBlockInsert i j K) = finiteKernelFourThirdNorm K := by
  rw [← finiteKernel_from_coordinates K]
  rw [finiteKernelBlockInsert_fromMatrix, finiteKernelFromMatrix_fourThirdNorm, finiteKernelFromMatrix_fourThirdNorm,
    schattenFourThirdSpace_norm_formula, schattenFourThirdSpace_norm_formula,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact schattenFourThird_rectangularZeroExtend (kernelBlockIndex i) (kernelBlockIndex j) _

end Parcet.Recovery
