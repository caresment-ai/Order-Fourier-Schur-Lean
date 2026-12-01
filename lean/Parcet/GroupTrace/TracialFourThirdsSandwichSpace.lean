import Parcet.GroupTrace.TracialFourThirdsSandwichTopology
import Mathlib.Topology.UniformSpace.Equiv

/-!
# The complete carrier for the genuine S8/3 sandwich norm

The norm is the literal weighted supremum on the completed tracial q
space. The identity tests and the scalar ideal estimate prove equivalence
of its topology with the original completion, including empty levels.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance qSandwichSpaceCompletionModule :
    Module ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι)) :=
  (UniformSpace.Completion.instNormedSpace ℂ (representedTracialFourThirdsCore G ι)).toModule

/-- A separate carrier for the S8/3 sandwich norm at one completed matrix level. -/
abbrev representedTracialFourThirdsSandwichSpace
    (G : Type uG) [Group G] [DecidableEq G]
    (ι : Type uι) [Fintype ι] [DecidableEq ι] :=
  WithLp 0 (representedTracialFourThirdsCompletion (G := G) (ι := ι))

instance representedTracialFourThirdsSandwichSpaceNorm : Norm (representedTracialFourThirdsSandwichSpace G ι) where
  norm x := representedTracialFourThirdsSandwichNorm (G := G) (ι := ι)
    ((WithLp.equiv 0 (representedTracialFourThirdsCompletion (G := G) (ι := ι))) x)

private def representedTracialFourThirdsSandwichSpaceCore :
    NormedSpace.Core ℂ (representedTracialFourThirdsSandwichSpace G ι) where
  norm_nonneg x := representedTracialFourThirdsSandwichNorm_nonneg (G := G) (ι := ι) _
  norm_smul c x := by
    change representedTracialFourThirdsSandwichNorm (G := G) (ι := ι)
      (c • (WithLp.equiv 0 (representedTracialFourThirdsCompletion (G := G) (ι := ι))) x) =
      ‖c‖ * representedTracialFourThirdsSandwichNorm (G := G) (ι := ι)
        ((WithLp.equiv 0 (representedTracialFourThirdsCompletion (G := G) (ι := ι))) x)
    exact representedTracialFourThirdsSandwichNorm_smul (G := G) (ι := ι) c _
  norm_triangle x y := representedTracialFourThirdsSandwichNorm_add_le (G := G) (ι := ι) _ _
  norm_eq_zero_iff x := representedTracialFourThirdsSandwichNorm_eq_zero_iff (G := G) (ι := ι) _

instance representedTracialFourThirdsSandwichSpaceNormedAddCommGroup :
    NormedAddCommGroup (representedTracialFourThirdsSandwichSpace G ι) :=
  NormedAddCommGroup.ofCore (representedTracialFourThirdsSandwichSpaceCore (G := G) (ι := ι))

instance representedTracialFourThirdsSandwichSpaceNormedSpace :
    NormedSpace ℂ (representedTracialFourThirdsSandwichSpace G ι) :=
  NormedSpace.ofCore (representedTracialFourThirdsSandwichSpaceCore (G := G) (ι := ι))

def representedTracialFourThirdsSandwichSpaceLinearEquiv :
    representedTracialFourThirdsSandwichSpace G ι ≃ₗ[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  WithLp.linearEquiv 0 ℂ (representedTracialFourThirdsCompletion (G := G) (ι := ι))

theorem representedTracialFourThirdsSandwichSpace_norm (x : representedTracialFourThirdsSandwichSpace G ι) :
    ‖x‖ = representedTracialFourThirdsSandwichNorm (G := G) (ι := ι)
      (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := ι) x) := rfl


/-- The genuine S8/3 norm has the completed q topology at each finite level. -/
def representedTracialFourThirdsSandwichSpaceEquiv :
    representedTracialFourThirdsSandwichSpace G ι ≃L[ℂ]
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
  (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := ι)).toContinuousLinearEquivOfBounds
    (schattenEightThird (1 : Matrix ι ι ℂ) ^ 2) 1
    (fun x => by
      have h := representedTracialFourThirds_norm_le_sandwichNorm
        (representedTracialFourThirdsSandwichSpaceLinearEquiv (G := G) (ι := ι) x)
      simpa only [mul_comm] using h)
    (fun x => by
      change representedTracialFourThirdsSandwichNorm (G := G) (ι := ι) x ≤ 1 * ‖x‖
      rw [one_mul]
      exact representedTracialFourThirdsSandwichNorm_le_norm x)

/-- No completion or quotient is substituted for the actual q sandwich carrier. -/
instance representedTracialFourThirdsSandwichSpaceCompleteSpace :
    CompleteSpace (representedTracialFourThirdsSandwichSpace G ι) := by
  let e := representedTracialFourThirdsSandwichSpaceEquiv (G := G) (ι := ι)
  let u : representedTracialFourThirdsSandwichSpace G ι ≃ᵤ
      representedTracialFourThirdsCompletion (G := G) (ι := ι) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

end Parcet.GroupTrace
