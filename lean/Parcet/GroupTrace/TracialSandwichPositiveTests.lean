import Parcet.GroupTrace.TracialSandwichGram
import Parcet.Recovery.SchattenSandwichPositiveTests

/-!
# Positive scalar tests determine the completed tracial sandwich norm

Exact Gram replacement reduces arbitrary scalar tests to positive ones.
Adding epsilon times the identity makes them positive definite. The
limit is taken through the actual completed tracial sandwich bilinear
map on the constructed S8 spaces, so no continuity of matrix roots is
assumed.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery Filter Topology
open scoped ComplexOrder

variable {G i : Type*} [Group G] [DecidableEq G] [Fintype i] [DecidableEq i]

theorem exists_positive_tracialSandwich_weights
    (x : representedTracialL4Completion (G := G) (ι := i)) (L R : Matrix i i ℂ) :
    ∃ H K : Matrix i i ℂ, H.PosSemidef ∧ K.PosSemidef ∧
      schattenEight H = schattenEight L ∧ schattenEight K = schattenEight R ∧
      ‖representedTracialL4ScalarSandwich (G := G) H K x‖ =
        ‖representedTracialL4ScalarSandwich (G := G) L R x‖ := by
  let hL := Matrix.posSemidef_conjTranspose_mul_self L
  let hR := Matrix.posSemidef_self_mul_conjTranspose R
  let H := hL.sqrt
  let K := hR.sqrt
  have hH : H.PosSemidef := hL.posSemidef_sqrt
  have hK : K.PosSemidef := hR.posSemidef_sqrt
  have hLg : H.conjTranspose * H = L.conjTranspose * L := by
    rw [hH.isHermitian.eq]
    exact hL.sqrt_mul_self
  have hRg : K * K.conjTranspose = R * R.conjTranspose := by
    rw [hK.isHermitian.eq]
    exact hR.sqrt_mul_self
  refine ⟨H, K, hH, hK, schattenEight_eq_of_left_gram H L hLg, ?_, ?_⟩
  · rw [← schattenEight_conjTranspose K, ← schattenEight_conjTranspose R]
    apply schattenEight_eq_of_left_gram
    simpa only [Matrix.conjTranspose_conjTranspose] using hRg
  · exact (representedTracialL4ScalarSandwich_norm_eq_of_grams (G := G)
      L R H K hLg.symm hRg.symm x).symm

theorem representedTracialL4SandwichNorm_le_of_posSemidef
    (x : representedTracialL4Completion (G := G) (ι := i)) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ L R : Matrix i i ℂ, L.PosSemidef → R.PosSemidef →
      ‖representedTracialL4ScalarSandwich (G := G) L R x‖ ≤ D * schattenEight L * schattenEight R) :
    representedTracialL4SandwichNorm (G := G) x ≤ D := by
  apply representedTracialL4SandwichNorm_le (G := G) x D hD
  intro L R
  obtain ⟨H, K, hH, hK, hHnorm, hKnorm, hnorm⟩ :=
    exists_positive_tracialSandwich_weights (G := G) x L R
  simpa only [hHnorm, hKnorm, hnorm] using hbound H K hH hK

theorem continuous_tracialSandwich_regularization
    (x : representedTracialL4Completion (G := G) (ι := i)) (H K : Matrix i i ℂ) :
    Continuous (fun ε : ℝ =>
      ‖representedTracialL4ScalarSandwich (G := G) (H + (ε : ℂ) • 1) (K + (ε : ℂ) • 1) x‖) := by
  let H₈ : SchattenEightSpace i i := schattenEightSpaceLinearEquiv.symm H
  let K₈ : SchattenEightSpace i i := schattenEightSpaceLinearEquiv.symm K
  let I₈ : SchattenEightSpace i i := schattenEightSpaceLinearEquiv.symm 1
  have hH : Continuous (fun ε : ℝ => H₈ + (ε : ℂ) • I₈) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hK : Continuous (fun ε : ℝ => K₈ + (ε : ℂ) • I₈) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact (((representedTracialL4SandwichBilinear (G := G) x).continuous.comp hH).clm_apply hK).norm

theorem tracialSandwich_posSemidef_bound_of_posDef
    (x : representedTracialL4Completion (G := G) (ι := i)) (D : ℝ)
    (hbound : ∀ L R : Matrix i i ℂ, L.PosDef → R.PosDef →
      ‖representedTracialL4ScalarSandwich (G := G) L R x‖ ≤ D * schattenEight L * schattenEight R)
    (H K : Matrix i i ℂ) (hH : H.PosSemidef) (hK : K.PosSemidef) :
    ‖representedTracialL4ScalarSandwich (G := G) H K x‖ ≤ D * schattenEight H * schattenEight K := by
  have htL : Tendsto
      (fun ε : ℝ =>
        ‖representedTracialL4ScalarSandwich (G := G) (H + (ε : ℂ) • 1) (K + (ε : ℂ) • 1) x‖)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 ‖representedTracialL4ScalarSandwich (G := G) H K x‖) := by
    have h := (continuous_tracialSandwich_regularization (G := G) x H K).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := 0)
    simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_smul, add_zero] using h
  have hcR : Continuous (fun ε : ℝ =>
      D * schattenEight (H + (ε : ℂ) • 1) * schattenEight (K + (ε : ℂ) • 1)) :=
    (continuous_const.mul (continuous_schattenEight_regularization H)).mul
      (continuous_schattenEight_regularization K)
  have htR : Tendsto
      (fun ε : ℝ => D * schattenEight (H + (ε : ℂ) • 1) * schattenEight (K + (ε : ℂ) • 1))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (D * schattenEight H * schattenEight K)) := by
    have h := hcR.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_smul, add_zero] using h
  apply le_of_tendsto_of_tendsto htL htR
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound _ _ (matrix_posDef_add_real_smul_one H hH ε hε)
    (matrix_posDef_add_real_smul_one K hK ε hε)

/-- Bounds on strictly positive scalar weights extend to every test of the
actual completed tracial sandwich norm. -/
theorem representedTracialL4SandwichNorm_le_of_posDef
    (x : representedTracialL4Completion (G := G) (ι := i)) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ L R : Matrix i i ℂ, L.PosDef → R.PosDef →
      ‖representedTracialL4ScalarSandwich (G := G) L R x‖ ≤ D * schattenEight L * schattenEight R) :
    representedTracialL4SandwichNorm (G := G) x ≤ D := by
  apply representedTracialL4SandwichNorm_le_of_posSemidef (G := G) x D hD
  exact tracialSandwich_posSemidef_bound_of_posDef (G := G) x D hbound

end Parcet.GroupTrace
