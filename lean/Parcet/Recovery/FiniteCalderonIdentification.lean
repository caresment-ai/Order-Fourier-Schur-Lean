import Parcet.Recovery.FiniteCalderonEndpoint
import Parcet.Recovery.FiniteCalderonOptimizedBound

/-!
# Exact finite canonical quarter interpolation spaces

The target is the entire independently constructed Calderón quotient
of the operator algebra and the actual matrix predual. Its quotient
norm equals the previously proved sandwich norm. Surjectivity uses the
bijective endpoint inclusion in finite dimension, without any density
assumption or replacement of the quotient by a closure.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] calderonFamilyGroup calderonFamilySeminormedGroup calderonFamilySpace

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

theorem finiteL1CbInclusion_norm_le_of_entry_bounds
    (Y : Matrix (A × ι) (A × ι) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ k : ℕ, ∀ X : Matrix (A × Fin k) (A × Fin k) ℂ,
      ‖finiteL1EntryAmplification Y X‖ ≤ K * ‖X‖) :
    ‖finiteL1CbInclusion A ι Y‖ ≤ K := by
  apply finiteL1CbInclusion_norm_le_of_amplification_bound
  intro k
  exact ContinuousLinearMap.opNorm_le_bound _ hK (h k)

omit [Fintype ι] [DecidableEq ι] in
/-- The independent quarter quotient norm is exactly the finite S8--S4 sandwich norm. -/
theorem finiteCalderon_core_norm_eq_sandwich (n : ℕ)
    (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    ‖calderonCore (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ) X‖ =
      schattenFourSandwichNorm X := by
  apply le_antisymm
  · have h := finite_calderonCore_le_sandwich_of_amplifications
      (finiteL1CbInclusion A (Fin n)) finiteL1CbInclusion_norm_le_of_entry_bounds X
    have hz : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
    rw [hz] at h
    exact h
  · exact finiteCalderon_sandwich_le_core n X

omit [Fintype ι] [DecidableEq ι] in
/-- The usual interpolation quotient at integer matrix level n. -/
abbrev finiteSchattenFourCalderonSpace (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) :=
  CalderonInterpolation (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)

omit [Fintype ι] [DecidableEq ι] in
def finiteSchattenFourCalderonEmbedding (n : ℕ) :
    SchattenFourSandwichSpace A (Fin n) →ₗᵢ[ℂ] finiteSchattenFourCalderonSpace A n where
  toLinearMap := (calderonCoreLinear (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)).comp
    (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).toLinearMap
  norm_map' X := finiteCalderon_core_norm_eq_sandwich n (schattenFourSandwichSpaceLinearEquiv X)

omit [Fintype ι] [DecidableEq ι] in
theorem finiteSchattenFourCalderonEmbedding_surjective (n : ℕ) :
    Function.Surjective (finiteSchattenFourCalderonEmbedding (A := A) n) := by
  intro y
  let X := finiteL1CbSpaceEquiv A (Fin n)
    (calderonValue (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ) y)
  refine ⟨(schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm X, ?_⟩
  apply calderonValue_injective (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)
  change calderonValue (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)
      (calderonCore (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ) X) = _
  rw [calderonValue_core]
  exact (finiteL1CbSpaceEquiv A (Fin n)).symm_apply_apply _

omit [Fintype ι] [DecidableEq ι] in
/-- Onto the entire independent quotient, at every matrix size including zero. -/
def finiteSchattenFourCalderonEquiv (n : ℕ) :
    SchattenFourSandwichSpace A (Fin n) ≃ₗᵢ[ℂ] finiteSchattenFourCalderonSpace A n :=
  LinearIsometryEquiv.ofSurjective (finiteSchattenFourCalderonEmbedding (A := A) n)
    (finiteSchattenFourCalderonEmbedding_surjective n)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem finiteSchattenFourCalderonEquiv_apply (n : ℕ)
    (X : SchattenFourSandwichSpace A (Fin n)) :
    finiteSchattenFourCalderonEquiv n X =
      calderonCore (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)
        (schattenFourSandwichSpaceLinearEquiv X) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem finiteSchattenFourCalderonEquiv_value (n : ℕ)
    (X : SchattenFourSandwichSpace A (Fin n)) :
    calderonValue (finiteL1CbInclusion A (Fin n)) (1 / 4 : ℂ)
      (finiteSchattenFourCalderonEquiv n X) =
        finiteL1CbInclusion A (Fin n) (schattenFourSandwichSpaceLinearEquiv X) :=
  calderonValue_core _ _ _

end Parcet.Recovery
