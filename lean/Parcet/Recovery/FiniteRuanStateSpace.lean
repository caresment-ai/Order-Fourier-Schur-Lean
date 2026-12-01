import Parcet.Analysis.PositiveFourthKernelDirection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Compact finite matrix states and norming vector states -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix Matrix.L2OpNorm ComplexOrder InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
attribute [local instance] finiteMatrixCStarAlgebra

def finiteRuanStateSpace (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {P | P.PosSemidef ∧ (Matrix.trace P).re = 1}

theorem finiteRuanStateSpace_isClosed : IsClosed (finiteRuanStateSpace ι) := by
  exact positiveMatrix_isClosed.inter
    (isClosed_eq (Complex.continuous_re.comp (finiteMatrixTraceCLM (σ := ι)).continuous) continuous_const)

theorem positiveMatrix_norm_le_real_trace {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    ‖P‖ ≤ (Matrix.trace P).re := by
  have hs := matrix_opNorm_le_sqrt_frobeniusSq hP.sqrt
  have ht : frobeniusSq hP.sqrt = (Matrix.trace P).re := by
    rw [frobeniusSq_eq_trace, hP.posSemidef_sqrt.isHermitian.eq, hP.sqrt_mul_self]
  calc
    ‖P‖ = ‖hP.sqrt * hP.sqrt‖ := by rw [hP.sqrt_mul_self]
    _ ≤ ‖hP.sqrt‖ * ‖hP.sqrt‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ Real.sqrt (frobeniusSq hP.sqrt) * Real.sqrt (frobeniusSq hP.sqrt) :=
      mul_self_le_mul_self (norm_nonneg hP.sqrt) hs
    _ = frobeniusSq hP.sqrt := Real.mul_self_sqrt (frobeniusSq_nonneg _)
    _ = _ := ht

theorem finiteRuanStateSpace_isCompact : IsCompact (finiteRuanStateSpace ι) := by
  apply (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset
    finiteRuanStateSpace_isClosed
  intro P hP
  have hp := (positiveMatrix_norm_le_real_trace hP.1).trans_eq hP.2
  simpa only [Metric.mem_closedBall, dist_zero_right] using hp

omit [DecidableEq ι] in
theorem matrix_posSemidef_real_smul {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : (t • P).PosSemidef := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial] using
      congrArg (fun Q : Matrix ι ι ℂ => t • Q) hP.isHermitian.eq
  · intro x
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact smul_nonneg ht (hP.2 x)

omit [DecidableEq ι] in
theorem finiteRuanStateSpace_convex : Convex ℝ (finiteRuanStateSpace ι) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨(matrix_posSemidef_real_smul hP.1 ha).add (matrix_posSemidef_real_smul hQ.1 hb), ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hP.2, hQ.2,
    mul_one]
  exact hab

theorem finiteRuanStateSpace_nonempty [Nonempty ι] : (finiteRuanStateSpace ι).Nonempty := by
  let u : EuclideanSpace ℂ ι := EuclideanSpace.single (Classical.choice ‹Nonempty ι›) 1
  have hu : ‖u‖ = 1 := by simp only [u, EuclideanSpace.norm_single, norm_one]
  exact ⟨unitVectorProjection u, unitVectorProjection_posSemidef u,
    by rw [unitVectorProjection_trace u hu]; rfl⟩

omit [DecidableEq κ] in
theorem matrix_exists_unit_norming_vector [Nonempty ι] (M : Matrix κ ι ℂ) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖Matrix.toEuclideanLin M u‖ = ‖M‖ := by
  let T := (Matrix.toEuclideanLin M).toContinuousLinearMap
  let u₀ : EuclideanSpace ℂ ι := EuclideanSpace.single (Classical.choice ‹Nonempty ι›) 1
  have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, u₀, EuclideanSpace.norm_single, norm_one]
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMaxOn
    ⟨u₀, hu₀⟩ T.continuous.norm.continuousOn
  have hunit : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
  have hupper : ‖T‖ ≤ ‖T u‖ := by
    have h := ContinuousLinearMap.opNorm_le_of_unit_norm
      (f := T.restrictScalars ℝ) (norm_nonneg (T u)) (fun v hv =>
        hmax (by simpa only [Metric.mem_sphere, dist_zero_right] using hv))
    simpa only [ContinuousLinearMap.norm_restrictScalars] using h
  have heq : ‖T u‖ = ‖T‖ :=
    le_antisymm (by simpa only [hunit, mul_one] using T.le_opNorm u) hupper
  refine ⟨u, hunit, ?_⟩
  simpa only [Matrix.l2_opNorm_def] using heq

theorem unitVectorProjection_trace_mul (u : EuclideanSpace ℂ ι) (H : Matrix ι ι ℂ) :
    Matrix.trace (unitVectorProjection u * H) = ⟪u, Matrix.toEuclideanLin H u⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.toEuclideanLin_apply,
    WithLp.equiv_symm_pi_apply]
  change Matrix.trace (unitVectorProjection u * H) =
    ∑ i, star (u i) * (∑ j, H i j * u j)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, unitVectorProjection_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem unitVectorProjection_trace_gram (u : EuclideanSpace ℂ ι) (M : Matrix κ ι ℂ) :
    (Matrix.trace (unitVectorProjection u * (M.conjTranspose * M))).re =
      ‖Matrix.toEuclideanLin M u‖ ^ 2 := by
  rw [unitVectorProjection_trace_mul]
  have hm : Matrix.toEuclideanLin (M.conjTranspose * M) u =
      Matrix.toEuclideanLin M.conjTranspose (Matrix.toEuclideanLin M u) := by
    ext i
    change ((M.conjTranspose * M) *ᵥ (fun j => u j)) i =
      (M.conjTranspose *ᵥ (M *ᵥ (fun j => u j))) i
    rw [Matrix.mulVec_mulVec]
  rw [hm, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (Matrix.toEuclideanLin M u)).symm

/-- Every finite column Gram matrix has a state attaining its operator norm. -/
theorem finiteRuanStateSpace_norming_gram [Nonempty ι] (M : Matrix κ ι ℂ) :
    ∃ P ∈ finiteRuanStateSpace ι,
      (Matrix.trace (P * (M.conjTranspose * M))).re = ‖M‖ ^ 2 := by
  obtain ⟨u, hu, hMu⟩ := matrix_exists_unit_norming_vector M
  refine ⟨unitVectorProjection u,
    ⟨unitVectorProjection_posSemidef u, by rw [unitVectorProjection_trace u hu]; rfl⟩, ?_⟩
  rw [unitVectorProjection_trace_gram, hMu]

/-- Every finite row Gram matrix also has a norming state. -/
theorem finiteRuanStateSpace_norming_rowGram [Nonempty ι] (M : Matrix ι κ ℂ) :
    ∃ P ∈ finiteRuanStateSpace ι,
      (Matrix.trace (P * (M * M.conjTranspose))).re = ‖M‖ ^ 2 := by
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
    finiteRuanStateSpace_norming_gram M.conjTranspose

end Parcet.Recovery
