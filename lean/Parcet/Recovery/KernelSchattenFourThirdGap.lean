import Parcet.Recovery.SchattenFourSmoothness
import Parcet.Recovery.KernelSchattenFourClarkson
import Parcet.Recovery.KernelSchattenFourThirdCompression
import Parcet.Analysis.FiniteDualSmoothness

/-!
# A dimension-free dual midpoint gap for the genuine four-thirds norm

The finite q norm is its already identified actual trace-functional norm.
Quadratic smoothness of S4 gives the gap on that dual, then finite support
and density transfer it to the q kernel completion.
-/

noncomputable section

namespace Parcet.Recovery

variable {A I : Type*} [Fintype A]

theorem schattenFourThirdSpace_quadratic_gap (X Y : SchattenFourThirdSpace A)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖X + Y‖ + t * ‖X - Y‖ ≤ max ‖X‖ ‖Y‖ * (2 + 4 * t ^ 2) := by
  have h := Parcet.Analysis.finite_dual_quadratic_gap
    (schattenFourSpace_quadratic_smoothness (ι := A) (κ := A))
    (schattenFourTraceFunctional (schattenFourThirdSpaceLinearEquiv X))
    (schattenFourTraceFunctional (schattenFourThirdSpaceLinearEquiv Y))
    (max ‖X‖ ‖Y‖) (le_max_left _ _) (le_max_right _ _) t ht
  simpa only [schattenFourThirdSpace_norm, map_add, map_sub,
    schattenFourTraceFunctional_add, schattenFourTraceFunctional_sub] using h

theorem finiteKernelFourThirdNorm_quadratic_gap (X Y : FiniteKernel I)
    (t : ℝ) (ht : 0 ≤ t) :
    finiteKernelFourThirdNorm (X + Y) + t * finiteKernelFourThirdNorm (X - Y) ≤
      max (finiteKernelFourThirdNorm X) (finiteKernelFourThirdNorm Y) * (2 + 4 * t ^ 2) := by
  classical
  let s := finiteKernelCoordinates X ∪ finiteKernelCoordinates Y
  have hX : FiniteKernelSupported X s :=
    (finiteKernelSupported_coordinates X).mono Finset.subset_union_left
  have hY : FiniteKernelSupported Y s :=
    (finiteKernelSupported_coordinates Y).mono Finset.subset_union_right
  rw [finiteKernelFourThirdNorm_eq _ s (hX.add hY),
    finiteKernelFourThirdNorm_eq _ s (hX.sub hY),
    finiteKernelFourThirdNorm_eq _ s hX, finiteKernelFourThirdNorm_eq _ s hY]
  exact schattenFourThirdSpace_quadratic_gap
    (schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s X))
    (schattenFourThirdSpaceLinearEquiv.symm (finiteKernelMatrix s Y)) t ht

theorem kernelSchattenFourThird_quadratic_gap (X Y : KernelSchattenFourThirdCompletion I)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖X + Y‖ + t * ‖X - Y‖ ≤ max ‖X‖ ‖Y‖ * (2 + 4 * t ^ 2) := by
  apply isClosed_property2 (p := fun X Y : KernelSchattenFourThirdCompletion I =>
    ‖X + Y‖ + t * ‖X - Y‖ ≤ max ‖X‖ ‖Y‖ * (2 + 4 * t ^ 2))
    (kernelSchattenFourThirdCoreToCompletion_dense (I := I))
    (isClosed_le
      ((continuous_fst.add continuous_snd).norm.add
        (continuous_const.mul (continuous_fst.sub continuous_snd).norm))
      ((continuous_fst.norm.max continuous_snd.norm).mul continuous_const)) _ X Y
  intro U V
  rw [← map_add, ← map_sub, kernelSchattenFourThirdCoreToCompletion.norm_map,
    kernelSchattenFourThirdCoreToCompletion.norm_map, kernelSchattenFourThirdCoreToCompletion.norm_map,
    kernelSchattenFourThirdCoreToCompletion.norm_map]
  exact finiteKernelFourThirdNorm_quadratic_gap (finiteKernelSchattenFourThirdLinearEquiv U)
    (finiteKernelSchattenFourThirdLinearEquiv V) t ht

end Parcet.Recovery
