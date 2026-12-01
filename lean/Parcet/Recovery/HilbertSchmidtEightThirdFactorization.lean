import Parcet.Recovery.SchattenEightThirdAdjoint
import Parcet.Analysis.HilbertSchmidtFactorWeights

/-!
# Hilbert--Schmidt factorization with true S8/3 and S8 weights

Positive regularization gives an exact rectangular factorization and a
cost bounded by the square root of the regularized Hilbert--Schmidt
moment. Letting the regularization vanish proves the sharp approximate
factorization, including singular matrices and empty index types.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace Filter
open scoped Matrix.L2OpNorm ComplexOrder Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra
local instance hsEightThirdFactorSpectralOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance hsEightThirdFactorStarOrderedRing : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _

/-- The square positive S8/3 factor on the row space. -/
def hsEightThirdLeftFactor (X : Matrix ι κ ℂ) (ε : ℝ) : Matrix ι ι ℂ :=
  hsFactorWeight (X * X.conjTranspose) ε

/-- The exact rectangular S8 residual. -/
def hsEightLeftResidual (X : Matrix ι κ ℂ) (ε : ℝ) : Matrix ι κ ℂ :=
  hsFactorInverseWeight (X * X.conjTranspose) ε * X

/-- Its scalar regularized moment has a simple continuous polynomial form. -/
def hsRegularizedMoment (X : Matrix ι κ ℂ) (ε : ℝ) : ℝ :=
  frobeniusSq X + ε * (Fintype.card ι : ℝ)

theorem hsRegularizedMoment_trace (X : Matrix ι κ ℂ) (ε : ℝ) :
    (Matrix.trace (X * X.conjTranspose + algebraMap ℝ (Matrix ι ι ℂ) ε)).re =
      hsRegularizedMoment X ε := by
  have hs : algebraMap ℝ (Matrix ι ι ℂ) ε = (ε : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (IsScalarTower.algebraMap_smul ℂ ε (1 : Matrix ι ι ℂ)).symm
  rw [hs, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  rw [← frobeniusSq_eq_trace]
  rfl

omit [DecidableEq ι] in
theorem hsRegularizedMoment_nonneg (X : Matrix ι κ ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ hsRegularizedMoment X ε :=
  add_nonneg (frobeniusSq_nonneg X) (mul_nonneg hε (Nat.cast_nonneg _))

/-- Exact multiplication, before taking any limiting norm. -/
theorem hsEightThirdLeftFactor_mul_residual (X : Matrix ι κ ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    hsEightThirdLeftFactor X ε * hsEightLeftResidual X ε = X := by
  unfold hsEightThirdLeftFactor hsEightLeftResidual
  rw [← Matrix.mul_assoc, hsFactorWeight_mul_inverse _
    (positiveMatrix_nonneg (Matrix.posSemidef_self_mul_conjTranspose X)) hε, Matrix.one_mul]

/-- The exact eight-thirds norm of the positive factor. -/
theorem hsEightThirdLeftFactor_norm (X : Matrix ι κ ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    schattenEightThird (hsEightThirdLeftFactor X ε) =
      hsRegularizedMoment X ε ^ (3 / 8 : ℝ) := by
  rw [schattenEightThird_eq_cfc_rpow, schattenEightThirdMoment]
  change (Matrix.trace (cfc (fun x : ℝ => x ^ (4 / 3 : ℝ))
    (star (hsFactorWeight (X * X.conjTranspose) ε) *
      hsFactorWeight (X * X.conjTranspose) ε))).re ^ (3 / 8 : ℝ) = _
  rw [hsFactorWeight_fractional_gram _
    (positiveMatrix_nonneg (Matrix.posSemidef_self_mul_conjTranspose X)) hε,
    hsRegularizedMoment_trace]

theorem schattenEight_pow_eight_eq_rowGram_trace (X : Matrix ι κ ℂ) :
    schattenEight X ^ 8 = (Matrix.trace ((X * X.conjTranspose) ^ (4 : ℕ))).re := by
  rw [schattenEight_pow_eight, fourthMoment_eq_trace]
  have he : rowGram (rowGram X) = (rowGram X) ^ (2 : ℕ) := by
    rw [rowGram, rowGram_conjTranspose, pow_two]
  rw [he, ← pow_two, ← pow_mul]
  rfl

/-- The S8 residual has eighth moment at most the regularized scalar moment. -/
theorem hsEightLeftResidual_pow_eight_le (X : Matrix ι κ ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    schattenEight (hsEightLeftResidual X ε) ^ 8 ≤ hsRegularizedMoment X ε := by
  have hP := positiveMatrix_nonneg (Matrix.posSemidef_self_mul_conjTranspose X)
  have he : hsEightLeftResidual X ε * (hsEightLeftResidual X ε).conjTranspose =
      hsFactorInverseWeight (X * X.conjTranspose) ε * (X * X.conjTranspose) *
        hsFactorInverseWeight (X * X.conjTranspose) ε := by
    simp only [hsEightLeftResidual, Matrix.conjTranspose_mul]
    have hs : (hsFactorInverseWeight (X * X.conjTranspose) ε).conjTranspose =
        hsFactorInverseWeight (X * X.conjTranspose) ε :=
      (hsFactorInverseWeight_selfAdjoint _ _).star_eq
    rw [hs]
    simp only [Matrix.mul_assoc]
  rw [schattenEight_pow_eight_eq_rowGram_trace, he, ← hsRegularizedMoment_trace]
  exact trace_re_monotone_of_starOrder (finiteMatrixTraceCLM (σ := ι)).toLinearMap
    finiteMatrixTraceCLM_positive (hsFactorInverseWeight_fourth_le _ hP hε)

/-- The factorization cost is bounded by the regularized Hilbert--Schmidt root. -/
theorem hsEightThirdLeftFactor_cost_le (X : Matrix ι κ ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    schattenEightThird (hsEightThirdLeftFactor X ε) *
        schattenEight (hsEightLeftResidual X ε) ≤ Real.sqrt (hsRegularizedMoment X ε) := by
  have ht := hsRegularizedMoment_nonneg X hε.le
  have hu : schattenEightThird (hsEightThirdLeftFactor X ε) ^ (8 : ℕ) =
      hsRegularizedMoment X ε ^ (3 : ℕ) := by
    rw [hsEightThirdLeftFactor_norm X hε.le, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
    exact Real.rpow_natCast _ 3
  apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
  calc
    _ = hsRegularizedMoment X ε ^ 3 * schattenEight (hsEightLeftResidual X ε) ^ 8 := by
      rw [mul_pow, hu]
    _ ≤ hsRegularizedMoment X ε ^ 3 * hsRegularizedMoment X ε :=
      mul_le_mul_of_nonneg_left (hsEightLeftResidual_pow_eight_le X hε) (pow_nonneg ht 3)
    _ = Real.sqrt (hsRegularizedMoment X ε) ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt ht]
      ring

/-- Exact factorization with cost arbitrarily close to the genuine S2 norm. -/
theorem exists_hilbertSchmidt_eightThird_eight_factorization
    (X : Matrix ι κ ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ C : Matrix ι ι ℂ, ∃ D : Matrix ι κ ℂ,
      X = C * D ∧ schattenEightThird C * schattenEight D <
        Real.sqrt (frobeniusSq X) + η := by
  have ht : Tendsto (fun ε : ℝ => Real.sqrt (hsRegularizedMoment X ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (Real.sqrt (frobeniusSq X))) := by
    have hc : Continuous (fun ε : ℝ =>
        Real.sqrt (frobeniusSq X + ε * (Fintype.card ι : ℝ))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).sqrt
    have ht₀ := hc.tendsto (0 : ℝ)
    simp only [zero_mul, add_zero] at ht₀
    exact ht₀.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hs : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      Real.sqrt (hsRegularizedMoment X ε) < Real.sqrt (frobeniusSq X) + η :=
    (tendsto_order.mp ht).2 _ (lt_add_of_pos_right _ hη)
  have hp : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hsmall⟩ := (hp.and hs).exists
  exact ⟨hsEightThirdLeftFactor X ε, hsEightLeftResidual X ε,
    (hsEightThirdLeftFactor_mul_residual X hε).symm,
    (hsEightThirdLeftFactor_cost_le X hε).trans_lt hsmall⟩

omit [DecidableEq ι] in
/-- The reverse factor order is obtained by the proved scalar adjoint isometries. -/
theorem exists_hilbertSchmidt_eight_eightThird_factorization [DecidableEq κ]
    (X : Matrix ι κ ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ D : Matrix ι κ ℂ, ∃ C : Matrix κ κ ℂ,
      X = D * C ∧ schattenEight D * schattenEightThird C <
        Real.sqrt (frobeniusSq X) + η := by
  obtain ⟨C, D, hX, hcost⟩ :=
    exists_hilbertSchmidt_eightThird_eight_factorization X.conjTranspose hη
  refine ⟨D.conjTranspose, C.conjTranspose, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul] using
      congrArg Matrix.conjTranspose hX
  · simpa only [schattenEight_conjTranspose, schattenEightThird_conjTranspose,
      frobeniusSq_conjTranspose, mul_comm] using hcost

end Parcet.Recovery
