import Parcet.Recovery.SchattenFourClarkson
import Parcet.Recovery.KernelSchattenFourCompression

/-! # Clarkson's inequality on the concrete kernel completion -/

noncomputable section

namespace Parcet.Recovery

variable {I : Type*}

theorem FiniteKernelSupported.sub {X Y : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) (hY : FiniteKernelSupported Y s) :
    FiniteKernelSupported (X - Y) s := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hX.add (hY.smul (-1 : ℂ))

theorem finiteKernelFourNorm_clarkson (X Y : FiniteKernel I) :
    finiteKernelFourNorm (X + Y) ^ 4 + finiteKernelFourNorm (X - Y) ^ 4 ≤
      8 * (finiteKernelFourNorm X ^ 4 + finiteKernelFourNorm Y ^ 4) := by
  classical
  let s := finiteKernelCoordinates X ∪ finiteKernelCoordinates Y
  have hX : FiniteKernelSupported X s :=
    (finiteKernelSupported_coordinates X).mono Finset.subset_union_left
  have hY : FiniteKernelSupported Y s :=
    (finiteKernelSupported_coordinates Y).mono Finset.subset_union_right
  rw [finiteKernelFourNorm_eq _ s (hX.add hY),
    finiteKernelFourNorm_eq _ s (hX.sub hY),
    finiteKernelFourNorm_eq _ s hX, finiteKernelFourNorm_eq _ s hY]
  exact schattenFour_clarkson (finiteKernelMatrix s X) (finiteKernelMatrix s Y)

theorem kernelSchattenFour_clarkson (X Y : KernelSchattenFourCompletion I) :
    ‖X + Y‖ ^ 4 + ‖X - Y‖ ^ 4 ≤ 8 * (‖X‖ ^ 4 + ‖Y‖ ^ 4) := by
  apply isClosed_property2 (p := fun X Y : KernelSchattenFourCompletion I =>
    ‖X + Y‖ ^ 4 + ‖X - Y‖ ^ 4 ≤ 8 * (‖X‖ ^ 4 + ‖Y‖ ^ 4))
    (kernelSchattenFourCoreToCompletion_dense (I := I))
    (isClosed_le
      (((continuous_fst.add continuous_snd).norm.pow 4).add
        ((continuous_fst.sub continuous_snd).norm.pow 4))
      (continuous_const.mul ((continuous_fst.norm.pow 4).add
        (continuous_snd.norm.pow 4)))) _ X Y
  intro A B
  rw [← map_add, ← map_sub, kernelSchattenFourCoreToCompletion.norm_map,
    kernelSchattenFourCoreToCompletion.norm_map, kernelSchattenFourCoreToCompletion.norm_map,
    kernelSchattenFourCoreToCompletion.norm_map]
  exact finiteKernelFourNorm_clarkson (finiteKernelSchattenFourLinearEquiv A)
    (finiteKernelSchattenFourLinearEquiv B)

end Parcet.Recovery
