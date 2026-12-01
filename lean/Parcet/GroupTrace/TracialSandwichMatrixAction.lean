import Parcet.GroupTrace.TracialSandwichGram
import Parcet.GroupTrace.TracialL4SandwichTopology

/-!
# Rectangular scalar actions on the completed tracial sandwich family

Rectangular scalar tests reduce exactly to square tests by their positive
Gram roots. Composition of the actual completed scalar actions then gives
the second Ruan inequality with the Euclidean operator norms of the two
scalar matrices. No operator-space identification is assumed.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped Matrix.L2OpNorm

universe uG ui uj uk

variable {G : Type uG} [Group G] [DecidableEq G]
variable {i : Type ui} {j : Type uj} {k : Type uk}
variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]

omit [DecidableEq G] in
/-- The concrete represented sandwiches compose across different matrix sizes. -/
theorem representedScalarSandwich_comp
    (P : Matrix k j ℂ) (Q : Matrix j k ℂ)
    (L : Matrix j i ℂ) (R : Matrix i j ℂ)
    (T : matrixActionRange (G := G) (ι := i)) :
    representedScalarSandwich (G := G) P Q (representedScalarSandwich (G := G) L R T) =
      representedScalarSandwich (G := G) (P * L) (R * Q) T := by
  apply representedMatrix_injective
  simp only [representedScalarSandwich_matrix, scalarMatrixLift_mul, Matrix.mul_assoc]

/-- The same composition identity holds on all completed inputs. -/
theorem representedTracialL4ScalarSandwich_comp
    (P : Matrix k j ℂ) (Q : Matrix j k ℂ)
    (L : Matrix j i ℂ) (R : Matrix i j ℂ) :
    (representedTracialL4ScalarSandwich (G := G) P Q).comp
        (representedTracialL4ScalarSandwich (G := G) L R) =
      representedTracialL4ScalarSandwich (G := G) (P * L) (R * Q) := by
  apply representedTracialL4_continuousLinearMap_ext (G := G) (ι := i)
  intro T
  simp only [ContinuousLinearMap.comp_apply, representedTracialL4ScalarSandwich_inclusion,
    representedScalarSandwich_comp]

omit [Fintype k] [DecidableEq k] in
/-- A rectangular S8 test is controlled by the norm defined using square tests. -/
theorem representedTracialL4SandwichNorm_rectangular_bound
    (x : representedTracialL4Completion (G := G) (ι := i))
    (L : Matrix j i ℂ) (R : Matrix i j ℂ) :
    ‖representedTracialL4ScalarSandwich (G := G) L R x‖ ≤
      representedTracialL4SandwichNorm (G := G) (ι := i) x * schattenEight L * schattenEight R := by
  obtain ⟨H, hHstar, hHsq, hHnorm⟩ := exists_schattenEight_gram_square L
  obtain ⟨K, hKstar, hKsq, hKnorm⟩ := exists_schattenEight_gram_square R.conjTranspose
  have hL : L.conjTranspose * L = H.conjTranspose * H := by rw [hHstar, hHsq]
  have hR : R * R.conjTranspose = K * K.conjTranspose := by
    rw [hKstar, hKsq, Matrix.conjTranspose_conjTranspose]
  rw [representedTracialL4ScalarSandwich_norm_eq_of_grams (G := G) L R H K hL hR x]
  simpa only [hHnorm, hKnorm, schattenEight_conjTranspose] using
    representedTracialL4SandwichNorm_bound (G := G) x H K

omit [Fintype k] [DecidableEq k] in
/-- The second Ruan inequality for the actual completed tracial sandwich norms. -/
theorem representedTracialL4SandwichNorm_scalarSandwich_le
    (L : Matrix j i ℂ) (R : Matrix i j ℂ)
    (x : representedTracialL4Completion (G := G) (ι := i)) :
    representedTracialL4SandwichNorm (G := G) (ι := j) (representedTracialL4ScalarSandwich (G := G) L R x) ≤
      ‖L‖ * representedTracialL4SandwichNorm (G := G) (ι := i) x * ‖R‖ := by
  apply representedTracialL4SandwichNorm_le (G := G) (ι := j) _ _
    (mul_nonneg (mul_nonneg (norm_nonneg L)
      (representedTracialL4SandwichNorm_nonneg (G := G) x)) (norm_nonneg R))
  intro P Q
  have hcomp := congrArg (fun f => f x)
    (representedTracialL4ScalarSandwich_comp (G := G) P Q L R)
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp]
  calc
    _ ≤ representedTracialL4SandwichNorm (G := G) (ι := i) x * schattenEight (P * L) *
        schattenEight (R * Q) :=
      representedTracialL4SandwichNorm_rectangular_bound (G := G) x _ _
    _ ≤ (representedTracialL4SandwichNorm (G := G) (ι := i) x * (schattenEight P * ‖L‖)) *
        (‖R‖ * schattenEight Q) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (schattenEight_mul_le_opNorm_right P L)
          (representedTracialL4SandwichNorm_nonneg (G := G) x))
        (schattenEight_mul_le_opNorm_left R Q)
        (schattenEight_nonneg _) (mul_nonneg (representedTracialL4SandwichNorm_nonneg (G := G) x)
          (mul_nonneg (schattenEight_nonneg P) (norm_nonneg L)))
    _ = (‖L‖ * representedTracialL4SandwichNorm (G := G) (ι := i) x * ‖R‖) *
        schattenEight P * schattenEight Q := by ring

end Parcet.GroupTrace
