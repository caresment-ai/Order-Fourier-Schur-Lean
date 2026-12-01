import Parcet.Recovery.SchattenOperatorComparison

/-!
# Matrix coefficients and Hilbert--Schmidt test matrices

Flattening a rectangular scalar matrix gives the actual Euclidean test
vector. Its norm is exactly the Hilbert--Schmidt root. The two resulting
coefficient estimates characterize the ordinary matrix operator norm.
-/

noncomputable section
namespace Parcet.Analysis

open Parcet.Recovery
open scoped Matrix.L2OpNorm InnerProductSpace

variable {n ι κ : Type*} [Fintype n] [Fintype ι] [Fintype κ]

theorem frobeniusSq_entrywiseStar (U : Matrix ι κ ℂ) :
    frobeniusSq (fun i r => star (U i r) : Matrix ι κ ℂ) = frobeniusSq U := by
  simp only [frobeniusSq, Complex.star_def, Complex.normSq_conj]

theorem frobeniusSq_transpose (U : Matrix ι κ ℂ) :
    frobeniusSq U.transpose = frobeniusSq U := by
  simp only [frobeniusSq, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The actual Euclidean vector obtained by flattening a rectangular matrix. -/
def matrixHilbertVector (U : Matrix ι κ ℂ) : EuclideanSpace ℂ (ι × κ) :=
  (EuclideanSpace.equiv (ι × κ) ℂ).symm (fun u => U u.1 u.2)

theorem matrixHilbertVector_norm_sq (U : Matrix ι κ ℂ) :
    ‖matrixHilbertVector U‖ ^ 2 = frobeniusSq U := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [matrixHilbertVector, Fintype.sum_prod_type, Complex.sq_norm, frobeniusSq]
  rfl

theorem matrixHilbertVector_norm (U : Matrix ι κ ℂ) :
    ‖matrixHilbertVector U‖ = Real.sqrt (frobeniusSq U) := by
  rw [← matrixHilbertVector_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The raw coefficient sum is the Hilbert-space matrix coefficient. -/
theorem matrix_coefficient_eq_inner [DecidableEq ι] [DecidableEq κ] (M : Matrix (ι × κ) (ι × κ) ℂ)
    (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) * M u v * V v.1 v.2) =
      ⟪matrixHilbertVector U, Matrix.toEuclideanLin M (matrixHilbertVector V)⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  change (∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) * M u v * V v.1 v.2) =
    ∑ u : ι × κ, star (U u.1 u.2) * ∑ v : ι × κ, M u v * V v.1 v.2
  simp only [Finset.mul_sum, mul_assoc]

theorem matrix_inner_opNorm_bound [DecidableEq n] (M : Matrix n n ℂ)
    (u v : EuclideanSpace ℂ n) :
    ‖⟪u, Matrix.toEuclideanLin M v⟫_ℂ‖ ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  calc
    _ ≤ ‖u‖ * ‖Matrix.toEuclideanLin M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖M‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec M v) (norm_nonneg u)
    _ = _ := by ring

/-- The exact scalar estimate needed when testing an amplified entry pairing. -/
theorem matrix_coefficient_opNorm_bound [DecidableEq ι] [DecidableEq κ]
    (M : Matrix (ι × κ) (ι × κ) ℂ) (U V : Matrix ι κ ℂ) :
    ‖∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) * M u v * V v.1 v.2‖ ≤
      ‖M‖ * Real.sqrt (frobeniusSq U) * Real.sqrt (frobeniusSq V) := by
  rw [matrix_coefficient_eq_inner]
  simpa only [matrixHilbertVector_norm] using
    matrix_inner_opNorm_bound M (matrixHilbertVector U) (matrixHilbertVector V)

/-- Hilbert-space matrix coefficients determine the actual operator norm. -/
theorem matrix_opNorm_le_of_inner_bound [DecidableEq n]
    (M : Matrix n n ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ u v : EuclideanSpace ℂ n,
      ‖⟪u, Matrix.toEuclideanLin M v⟫_ℂ‖ ≤ K * ‖u‖ * ‖v‖) : ‖M‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  change ‖Matrix.toEuclideanLin M v‖ ≤ K * ‖v‖
  let w := Matrix.toEuclideanLin M v
  have hh := h w v
  change ‖⟪w, w⟫_ℂ‖ ≤ K * ‖w‖ * ‖v‖ at hh
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hh
  change ‖w‖ ≤ K * ‖v‖
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact mul_nonneg hK (norm_nonneg v)
  · have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    apply (mul_le_mul_left hp).mp
    nlinarith [hh]

/-- Rectangular Hilbert--Schmidt tests give the same characterization. -/
theorem matrix_opNorm_le_of_coefficient_bound [DecidableEq ι] [DecidableEq κ]
    (M : Matrix (ι × κ) (ι × κ) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ U V : Matrix ι κ ℂ,
      ‖∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) * M u v * V v.1 v.2‖ ≤
        K * Real.sqrt (frobeniusSq U) * Real.sqrt (frobeniusSq V)) : ‖M‖ ≤ K := by
  apply matrix_opNorm_le_of_inner_bound M K hK
  intro u v
  let U : Matrix ι κ ℂ := fun i r => u (i, r)
  let V : Matrix ι κ ℂ := fun i r => v (i, r)
  have hU : matrixHilbertVector U = u := by ext p; rfl
  have hV : matrixHilbertVector V = v := by ext p; rfl
  have hh := h U V
  rw [matrix_coefficient_eq_inner, ← matrixHilbertVector_norm,
    ← matrixHilbertVector_norm, hU, hV] at hh
  exact hh

end Parcet.Analysis
