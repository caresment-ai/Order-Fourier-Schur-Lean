import Parcet.Analysis.NormingDualSurjectivityCubic
import Parcet.GroupTrace.TracialL4Smoothness
import Parcet.GroupTrace.TracialBilinearNorming

/-!
# The completed L4 space represents the entire L(4/3) Banach dual

Fourth-power Clarkson follows from the proved tracial smoothness polynomial.
Its dual has a cubic-scale smoothness modulus. The existing isometric trace
inclusion transports this modulus to L(4/3); its reverse norming inclusion
therefore fills the entire continuous dual. This proves the reverse
representation rather than assuming reflexivity.

The maps are the existing bilinear trace maps, at every finite tracial matrix
level. No canonical operator-space or interpolation identification is included.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- The fourth-power Clarkson inequality on the actual tracial completion. -/
theorem representedTracialL4Completion_clarkson
    (x y : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  have h := representedTracialL4Completion_smoothness_pow_four x y
  nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)]

/-- The genuine fractional completion inherits the full-dual smoothness
bound through the previously proved bilinear trace isometry. -/
theorem representedTracialFourThirdsCompletion_cubic_smoothness
    (x y : representedTracialFourThirdsCompletion (G := G) (ι := ι))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ‖x + (s ^ 3 : ℂ) • y‖ + ‖x - (s ^ 3 : ℂ) • y‖ ≤ 2 + 2 * s ^ 4 := by
  exact isometric_dual_cubic_scale_smoothness
    (representedTracialFourThirdsTraceEmbedding (G := G) (ι := ι))
    representedTracialL4Completion_clarkson x y hx hy s hs

/-- Every continuous functional on L(4/3) is represented by an actual
completed L4 element through the existing bilinear trace pairing. -/
theorem representedTracialL4BilinearTraceEmbedding_surjective :
    Function.Surjective (representedTracialL4BilinearTraceEmbedding (G := G) (ι := ι)) := by
  apply norming_isometry_surjective_of_cubic_smoothness
    (representedTracialL4BilinearTraceEmbedding (G := G) (ι := ι))
  · intro y
    exact representedTracialFourThirdsTraceMap_norm y
  · exact representedTracialFourThirdsCompletion_cubic_smoothness

theorem representedTracialL4BilinearTraceMap_surjective :
    Function.Surjective (representedTracialL4BilinearTraceMap (G := G) (ι := ι)) :=
  representedTracialL4BilinearTraceEmbedding_surjective

/-- The full ordinary L(4/3) dual, with its own functional norm, is
isometrically the actual tracial L4 completion. -/
def representedTracialL4FullDualEquiv :
    representedTracialL4Completion (G := G) (ι := ι) ≃ₗᵢ[ℂ]
      NormedSpace.Dual ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  LinearIsometryEquiv.ofSurjective
    (representedTracialL4BilinearTraceEmbedding (G := G) (ι := ι))
    representedTracialL4BilinearTraceEmbedding_surjective

@[simp] theorem representedTracialL4FullDualEquiv_apply
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4FullDualEquiv (G := G) (ι := ι) x =
      representedTracialL4BilinearTraceMap (G := G) (ι := ι) x := rfl

/-- The inverse representation has the literal completed trace evaluation. -/
theorem representedTracialL4FullDualEquiv_symm_pairing
    (f : NormedSpace.Dual ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)))
    (y : representedTracialFourThirdsCompletion (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := ι) y
        ((representedTracialL4FullDualEquiv (G := G) (ι := ι)).symm f) = f y := by
  change representedTracialL4FullDualEquiv (G := G) (ι := ι)
    ((representedTracialL4FullDualEquiv (G := G) (ι := ι)).symm f) y = f y
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem representedTracialL4FullDualEquiv_symm_norm
    (f : NormedSpace.Dual ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι))) :
    ‖(representedTracialL4FullDualEquiv (G := G) (ι := ι)).symm f‖ = ‖f‖ :=
  (representedTracialL4FullDualEquiv (G := G) (ι := ι)).symm.norm_map f

end Parcet.GroupTrace
