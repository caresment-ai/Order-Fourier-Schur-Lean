import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- Scalars multiplying one fixed element commute, without requiring
commutativity of the ambient algebra. -/
theorem gram_scalar_commute (L : A) (a b : ℂ) :
    Commute (a • L) (b • L) := by
  show (a • L) * (b • L) = (b • L) * (a • L)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm a b]

/-- The Gram of the exponential source family, assuming the logarithm
commutes with the original Gram. -/
theorem sourceFamily_gram (F L : A) (z : ℂ)
    (hL : IsSelfAdjoint L) (hcomm : Commute (star F * F) L) :
    star (sourceFamily F L z) * sourceFamily F L z =
      (star F * F) * NormedSpace.exp ℂ
        (((2 * (z.re : ℂ) - 1) : ℂ) • L) := by
  let w : ℂ := z - 1 / 2
  have hw : star w + w = 2 * (z.re : ℂ) - 1 := by
    apply Complex.ext
    · simp [w]
      ring
    · simp [w]
  have hc : Commute (star F * F) (star w • L) := by
    show (star F * F) * (star w • L) = (star w • L) * (star F * F)
    rw [mul_smul_comm, smul_mul_assoc, hcomm.eq]
  have he := hc.exp_right (𝕂 := ℂ)
  change star (F * NormedSpace.exp ℂ (w • L)) *
    (F * NormedSpace.exp ℂ (w • L)) = _
  rw [star_mul, NormedSpace.star_exp, star_smul, hL.star_eq]
  calc
    _ = (NormedSpace.exp ℂ (star w • L) * (star F * F)) *
          NormedSpace.exp ℂ (w • L) := by simp only [mul_assoc]
    _ = (star F * F) * (NormedSpace.exp ℂ (star w • L) *
          NormedSpace.exp ℂ (w • L)) := by rw [← he.eq, mul_assoc]
    _ = _ := by
      rw [← NormedSpace.exp_add_of_commute (gram_scalar_commute L _ _),
        ← add_smul, hw]

/-- The logarithm commutes with the Gram because its exponential is
the Gram plus a central scalar. -/
theorem regularizedGram_log_commute (F : A) (ε : ℝ)
    (hexp : NormedSpace.exp ℂ (CFC.log (regularizedGram F ε)) =
      regularizedGram F ε) :
    Commute (star F * F) (CFC.log (regularizedGram F ε)) := by
  let L := CFC.log (regularizedGram F ε)
  have h : Commute (NormedSpace.exp ℂ L) L :=
    (Commute.refl L).exp_left (𝕂 := ℂ)
  change Commute (star F * F) L
  change NormedSpace.exp ℂ L * L = L * NormedSpace.exp ℂ L at h
  change NormedSpace.exp ℂ L = regularizedGram F ε at hexp
  rw [hexp, regularizedGram, add_mul, mul_add,
    Algebra.commutes] at h
  exact add_left_cancel h

/-- Actual right boundary Gram: no trace or interpolation theorem assumed. -/
theorem sourceFamily_right_gram (F : A) (ε : ℝ)
    (hexp : NormedSpace.exp ℂ (CFC.log (regularizedGram F ε)) =
      regularizedGram F ε) (z : ℂ) (hz : z.re = 1) :
    star (sourceFamily F (CFC.log (regularizedGram F ε)) z) *
      sourceFamily F (CFC.log (regularizedGram F ε)) z =
        (star F * F) * regularizedGram F ε := by
  rw [sourceFamily_gram F _ z (regularizedGram_log_selfAdjoint F ε)
      (regularizedGram_log_commute F ε hexp), hz]
  norm_num
  rw [hexp]

end Parcet.Analysis
