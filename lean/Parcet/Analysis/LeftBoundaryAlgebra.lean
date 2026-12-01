import Parcet.Analysis.RegularizedSpectrum

noncomputable section
namespace Parcet.Analysis

variable {A : Type*} [CStarAlgebra A]

/-- Algebraic left boundary identity for any right inverse of the regularized Gram. -/
theorem leftGram_sub (F : A) (ε : ℝ) (K : A)
    (hK : regularizedGram F ε * K = 1) :
    (star F * F) * K = 1 - (ε : ℂ) • K := by
  have hs : algebraMap ℝ A ε = (ε : ℂ) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (IsScalarTower.algebraMap_smul ℂ ε (1 : A)).symm
  rw [regularizedGram, hs, add_mul, smul_mul_assoc, one_mul] at hK
  calc
    (star F * F) * K = ((ε : ℂ) • K + (star F * F) * K) -
        (ε : ℂ) • K := by abel
    _ = _ := by rw [hK]

/-- Order reduction: positivity of the correction gives the upper bound.
The positivity of the inverse and the actual exponential identity remain separate. -/
theorem leftGram_le_one [PartialOrder A] [IsOrderedAddMonoid A]
    (F : A) (ε : ℝ) (K : A)
    (hK : regularizedGram F ε * K = 1)
    (hpos : 0 ≤ (ε : ℂ) • K) :
    (star F * F) * K ≤ 1 := by
  rw [leftGram_sub F ε K hK]
  exact sub_le_self _ hpos

end Parcet.Analysis
