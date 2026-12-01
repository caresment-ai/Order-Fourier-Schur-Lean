import Parcet.GroupTrace.TracialL4SandwichMultiplier
import Parcet.Recovery.SchattenOperatorComparison
import Mathlib.Topology.UniformSpace.Equiv

/-!
# The sandwich norm has the completed tracial L4 topology at each matrix level

The scalar operator norm is bounded by its actual S8 norm. Together with
the proved scalar ideal bound, this gives sandwich norm at most the L4
norm. Testing against two identity matrices proves the converse bound
with the explicit finite-level factor S8(I)^2. No division is used, so the
empty matrix level is included. The continuous linear equivalence yields
continuity of the sandwich norm on the original L4 space and completeness
of the distinct sandwich-norm carrier.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped Matrix.L2OpNorm

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

/-- The S8 scalar tests cannot increase the original tracial fourth norm. -/
theorem representedTracialL4SandwichNorm_le_norm
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    representedTracialL4SandwichNorm (G := G) (ι := ι) x ≤ ‖x‖ := by
  apply representedTracialL4SandwichNorm_le (G := G) (ι := ι) x ‖x‖ (norm_nonneg x)
  intro A B
  calc
    ‖representedTracialL4ScalarSandwich (G := G) A B x‖ ≤ (‖A‖ * ‖B‖) * ‖x‖ :=
      representedTracialL4ScalarSandwich_bound A B x
    _ ≤ (schattenEight A * schattenEight B) * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (matrix_opNorm_le_schattenEight A) (matrix_opNorm_le_schattenEight B)
          (norm_nonneg B) (schattenEight_nonneg A)) (norm_nonneg x)
    _ = ‖x‖ * schattenEight A * schattenEight B := by ring

/-- Identity scalar tests bound the L4 norm, including the zero-dimensional level. -/
theorem representedTracialL4_norm_le_sandwichNorm
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖x‖ ≤ schattenEight (1 : Matrix ι ι ℂ) ^ 2 *
      representedTracialL4SandwichNorm (G := G) (ι := ι) x := by
  have h := representedTracialL4SandwichNorm_bound (G := G) (ι := ι) x
    (1 : Matrix ι ι ℂ) 1
  rw [representedTracialL4ScalarSandwich_one, ContinuousLinearMap.id_apply] at h
  calc
    ‖x‖ ≤ representedTracialL4SandwichNorm (G := G) (ι := ι) x *
        schattenEight (1 : Matrix ι ι ℂ) * schattenEight (1 : Matrix ι ι ℂ) := h
    _ = schattenEight (1 : Matrix ι ι ℂ) ^ 2 *
        representedTracialL4SandwichNorm (G := G) (ι := ι) x := by ring

/-- The two actual finite-level norms define continuously equivalent carriers. -/
def representedTracialL4SandwichSpaceEquiv :
    representedTracialL4SandwichSpace G ι ≃L[ℂ]
      representedTracialL4Completion (G := G) (ι := ι) :=
  (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι)).toContinuousLinearEquivOfBounds
    (schattenEight (1 : Matrix ι ι ℂ) ^ 2) 1
    (fun x => representedTracialL4_norm_le_sandwichNorm
      (representedTracialL4SandwichSpaceLinearEquiv (G := G) (ι := ι) x))
    (fun x => by
      change representedTracialL4SandwichNorm (G := G) (ι := ι) x ≤ 1 * ‖x‖
      rw [one_mul]
      exact representedTracialL4SandwichNorm_le_norm x)

/-- The sandwich norm is continuous as a function on the original L4 completion. -/
theorem representedTracialL4SandwichNorm_continuous :
    Continuous (representedTracialL4SandwichNorm (G := G) (ι := ι)) := by
  change Continuous (fun x : representedTracialL4Completion (G := G) (ι := ι) =>
    ‖(representedTracialL4SandwichSpaceEquiv (G := G) (ι := ι)).symm x‖)
  exact (representedTracialL4SandwichSpaceEquiv (G := G) (ι := ι)).symm.continuous.norm

/-- The genuine sandwich normed carrier is complete at every finite matrix level. -/
instance representedTracialL4SandwichSpaceCompleteSpace :
    CompleteSpace (representedTracialL4SandwichSpace G ι) := by
  let e := representedTracialL4SandwichSpaceEquiv (G := G) (ι := ι)
  let u : representedTracialL4SandwichSpace G ι ≃ᵤ
      representedTracialL4Completion (G := G) (ι := ι) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

end Parcet.GroupTrace
