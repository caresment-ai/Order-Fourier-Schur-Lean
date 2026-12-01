import Parcet.GroupTrace.RepresentedScalarStarHom
import Parcet.Recovery.SchattenSandwichMatrixAction

/-!
# Exact Gram replacement for tracial scalar sandwiches

The rectangular fourth moment depends on a left scalar factor only
through its column Gram, and on a right factor only through its row
Gram. These identities are transported to the represented bounded core
and then to its genuine L4 completion by continuity and density.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

universe uG ui uj uk ul

variable {G : Type uG} [Group G] [DecidableEq G]
variable {i : Type ui} {j : Type uj} {k : Type uk} {l : Type ul}
variable [Fintype i] [Fintype j] [Fintype k] [Fintype l]

theorem matrixTracialFourthMoment_mul_eq_of_left_gram
    (L : Matrix i j (groupVonNeumann G)) (H : Matrix k j (groupVonNeumann G))
    (hLH : L.conjTranspose * L = H.conjTranspose * H)
    (X : Matrix j l (groupVonNeumann G)) :
    matrixTracialFourthMoment (L * X) = matrixTracialFourthMoment (H * X) := by
  have hgram : (L * X).conjTranspose * (L * X) =
      (H * X).conjTranspose * (H * X) := by
    calc
      _ = X.conjTranspose * (L.conjTranspose * L) * X := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = X.conjTranspose * (H.conjTranspose * H) * X := by rw [hLH]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← matrixTracialFourthMoment_conjTranspose (L * X),
    ← matrixTracialFourthMoment_conjTranspose (H * X)]
  simp only [matrixTracialFourthMoment, Matrix.conjTranspose_conjTranspose, hgram]

omit [DecidableEq G] in
theorem matrixTracialFourthMoment_mul_eq_of_right_gram
    (R : Matrix j i (groupVonNeumann G)) (K : Matrix j k (groupVonNeumann G))
    (hRK : R * R.conjTranspose = K * K.conjTranspose)
    (X : Matrix l j (groupVonNeumann G)) :
    matrixTracialFourthMoment (X * R) = matrixTracialFourthMoment (X * K) := by
  have hgram : (X * R) * (X * R).conjTranspose =
      (X * K) * (X * K).conjTranspose := by
    calc
      _ = X * (R * R.conjTranspose) * X.conjTranspose := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = X * (K * K.conjTranspose) * X.conjTranspose := by rw [hRK]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [matrixTracialFourthMoment, hgram]

section Sandwich

variable [DecidableEq i] [DecidableEq j]

theorem representedTracialFourthRoot_sandwich_eq_of_grams
    (L : Matrix j i ℂ) (R : Matrix i j ℂ) (H K : Matrix i i ℂ)
    (hL : L.conjTranspose * L = H.conjTranspose * H)
    (hR : R * R.conjTranspose = K * K.conjTranspose)
    (T : matrixActionRange (G := G) (ι := i)) :
    representedTracialFourthRoot (representedScalarSandwich (G := G) L R T) =
      representedTracialFourthRoot (representedScalarSandwich (G := G) H K T) := by
  have hLLift : (scalarMatrixLift (G := G) L).conjTranspose * scalarMatrixLift (G := G) L =
      (scalarMatrixLift (G := G) H).conjTranspose * scalarMatrixLift (G := G) H := by
    rw [← scalarMatrixLift_conjTranspose, ← scalarMatrixLift_conjTranspose,
      ← scalarMatrixLift_mul, ← scalarMatrixLift_mul, hL]
  have hRLift : scalarMatrixLift (G := G) R * (scalarMatrixLift (G := G) R).conjTranspose =
      scalarMatrixLift (G := G) K * (scalarMatrixLift (G := G) K).conjTranspose := by
    rw [← scalarMatrixLift_conjTranspose, ← scalarMatrixLift_conjTranspose,
      ← scalarMatrixLift_mul, ← scalarMatrixLift_mul, hR]
  apply (pow_left_inj₀ (representedTracialFourthRoot_nonneg _)
    (representedTracialFourthRoot_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [representedTracialFourthRoot_pow_four, representedTracialFourthRoot_pow_four,
    representedTracialFourthPower_eq_matrixMoment, representedTracialFourthPower_eq_matrixMoment,
    representedScalarSandwich_matrix, representedScalarSandwich_matrix]
  rw [Matrix.mul_assoc,
    matrixTracialFourthMoment_mul_eq_of_left_gram (G := G) _ _ hLLift,
    ← Matrix.mul_assoc, matrixTracialFourthMoment_mul_eq_of_right_gram (G := G) _ _ hRLift]

/-- Gram replacement is an identity on the completed tracial norms. -/
theorem representedTracialL4ScalarSandwich_norm_eq_of_grams
    (L : Matrix j i ℂ) (R : Matrix i j ℂ) (H K : Matrix i i ℂ)
    (hL : L.conjTranspose * L = H.conjTranspose * H)
    (hR : R * R.conjTranspose = K * K.conjTranspose)
    (x : representedTracialL4Completion (G := G) (ι := i)) :
    ‖representedTracialL4ScalarSandwich (G := G) L R x‖ =
      ‖representedTracialL4ScalarSandwich (G := G) H K x‖ := by
  apply isClosed_property (representedTracialL4CoreToCompletion_dense (G := G) (ι := i))
    (isClosed_eq (representedTracialL4ScalarSandwich (G := G) L R).continuous.norm
      (representedTracialL4ScalarSandwich (G := G) H K).continuous.norm) _ x
  intro X
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := i))) X
  change ‖representedTracialL4ScalarSandwich (G := G) L R (representedTracialL4Inclusion T)‖ =
    ‖representedTracialL4ScalarSandwich (G := G) H K (representedTracialL4Inclusion T)‖
  rw [representedTracialL4ScalarSandwich_inclusion, representedTracialL4ScalarSandwich_inclusion,
    representedTracialL4Inclusion_norm, representedTracialL4Inclusion_norm]
  exact representedTracialFourthRoot_sandwich_eq_of_grams (G := G) L R H K hL hR T

end Sandwich

end Parcet.GroupTrace
