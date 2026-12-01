import Parcet.Recovery.SchattenSandwichMatrixAction

/-!
# Positive definite tests determine the finite sandwich norm

Arbitrary square scalar tests reduce exactly to positive Gram roots.
Positive semidefinite tests are limits of positive definite tests after
adding `ε I`. The limit is taken in the already constructed S8 spaces and
through the actual continuous bilinear S8--S4 sandwich map. In particular,
no continuity theorem for pinched roots is needed.
-/

noncomputable section

namespace Parcet.Recovery

open Filter Topology
open scoped ComplexOrder

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

omit [Fintype A] in
theorem matrix_posDef_real_smul_one (ε : ℝ) (hε : 0 < ε) :
    ((ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have heq : (ε : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => (ε : ℂ)) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, hij]
  rw [heq]
  exact Matrix.PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr hε)

omit [Fintype A] in
theorem matrix_posDef_add_real_smul_one (H : Matrix ι ι ℂ)
    (hH : H.PosSemidef) (ε : ℝ) (hε : 0 < ε) :
    (H + (ε : ℂ) • 1).PosDef :=
  Matrix.PosDef.posSemidef_add hH (matrix_posDef_real_smul_one ε hε)

/-- Each scalar test has positive semidefinite replacements preserving
both scalar norms and the actual S4 output norm. -/
theorem exists_positive_schattenSandwich_weights
    (X : Matrix (A × ι) (A × ι) ℂ) (L R : Matrix ι ι ℂ) :
    ∃ H K : Matrix ι ι ℂ, H.PosSemidef ∧ K.PosSemidef ∧
      schattenEight H = schattenEight L ∧ schattenEight K = schattenEight R ∧
      schattenFour (scalarBlockSandwich H K X) = schattenFour (scalarBlockSandwich L R X) := by
  classical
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
  · have hLiftL : (scalarBlockLift (A := A) H).conjTranspose * scalarBlockLift H =
        (scalarBlockLift (A := A) L).conjTranspose * scalarBlockLift L := by
      rw [scalarBlockLift_conjTranspose, scalarBlockLift_conjTranspose,
        ← scalarBlockLift_mul, ← scalarBlockLift_mul, hLg]
    have hLiftR : scalarBlockLift (A := A) K * (scalarBlockLift K).conjTranspose =
        scalarBlockLift (A := A) R * (scalarBlockLift R).conjTranspose := by
      rw [scalarBlockLift_conjTranspose, scalarBlockLift_conjTranspose,
        ← scalarBlockLift_mul, ← scalarBlockLift_mul, hRg]
    rw [scalarBlockSandwich_eq_lift_mul, scalarBlockSandwich_eq_lift_mul,
      Matrix.mul_assoc, schattenFour_mul_eq_of_left_gram _ _ hLiftL,
      ← Matrix.mul_assoc, schattenFour_mul_eq_of_right_gram _ _ hLiftR]

theorem schattenFourSandwichNorm_le_of_posSemidef
    (X : Matrix (A × ι) (A × ι) ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ L R : Matrix ι ι ℂ, L.PosSemidef → R.PosSemidef →
      schattenFour (scalarBlockSandwich L R X) ≤ D * schattenEight L * schattenEight R) :
    schattenFourSandwichNorm X ≤ D := by
  apply schattenFourSandwichNorm_le X D hD
  intro L R
  obtain ⟨H, K, hH, hK, hHnorm, hKnorm, hnorm⟩ :=
    exists_positive_schattenSandwich_weights X L R
  simpa only [hHnorm, hKnorm, hnorm] using hbound H K hH hK

omit [Fintype A] in
theorem continuous_schattenEight_regularization (H : Matrix ι ι ℂ) :
    Continuous (fun ε : ℝ => schattenEight (H + (ε : ℂ) • 1)) := by
  let H₈ : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm H
  let I₈ : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm 1
  have h : Continuous (fun ε : ℝ => H₈ + (ε : ℂ) • I₈) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact h.norm

theorem continuous_schattenSandwich_regularization
    (X : Matrix (A × ι) (A × ι) ℂ) (H K : Matrix ι ι ℂ) :
    Continuous (fun ε : ℝ =>
      schattenFour (scalarBlockSandwich (H + (ε : ℂ) • 1) (K + (ε : ℂ) • 1) X)) := by
  let H₈ : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm H
  let K₈ : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm K
  let I₈ : SchattenEightSpace ι ι := schattenEightSpaceLinearEquiv.symm 1
  have hH : Continuous (fun ε : ℝ => H₈ + (ε : ℂ) • I₈) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hK : Continuous (fun ε : ℝ => K₈ + (ε : ℂ) • I₈) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact (((schattenSandwichBilinear X).continuous.comp hH).clm_apply hK).norm

/-- A uniform estimate on strictly positive scalar weights extends to
singular positive weights by a genuine S8/S4 continuity argument. -/
theorem schattenSandwich_posSemidef_bound_of_posDef
    (X : Matrix (A × ι) (A × ι) ℂ) (D : ℝ)
    (hbound : ∀ L R : Matrix ι ι ℂ, L.PosDef → R.PosDef →
      schattenFour (scalarBlockSandwich L R X) ≤ D * schattenEight L * schattenEight R)
    (H K : Matrix ι ι ℂ) (hH : H.PosSemidef) (hK : K.PosSemidef) :
    schattenFour (scalarBlockSandwich H K X) ≤ D * schattenEight H * schattenEight K := by
  have htL : Tendsto
      (fun ε : ℝ => schattenFour
        (scalarBlockSandwich (H + (ε : ℂ) • 1) (K + (ε : ℂ) • 1) X))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (schattenFour (scalarBlockSandwich H K X))) := by
    have h := (continuous_schattenSandwich_regularization X H K).continuousAt.continuousWithinAt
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

/-- Strictly positive scalar tests determine the full finite sandwich norm. -/
theorem schattenFourSandwichNorm_le_of_posDef
    (X : Matrix (A × ι) (A × ι) ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ L R : Matrix ι ι ℂ, L.PosDef → R.PosDef →
      schattenFour (scalarBlockSandwich L R X) ≤ D * schattenEight L * schattenEight R) :
    schattenFourSandwichNorm X ≤ D := by
  apply schattenFourSandwichNorm_le_of_posSemidef X D hD
  exact schattenSandwich_posSemidef_bound_of_posDef X D hbound

end Parcet.Recovery
