import Parcet.Recovery.SchattenFour
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite Schatten-four Banach spaces

Equip a separate copy of complex matrices with the previously proved
Schatten-four norm. No change is made to the Frobenius or operator norm
on the original matrix type. Completeness follows from finite dimension.
This does not assert any operator-space or interpolation identification.
-/

noncomputable section

namespace Parcet.Recovery

universe u v

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

/-- A distinct carrier for the finite Schatten-four norm. -/
abbrev SchattenFourSpace (ι : Type u) (κ : Type v) :=
  WithLp 4 (Matrix ι κ ℂ)

/-- The norm on this copy is the concrete fourth trace root. -/
noncomputable instance schattenFourSpaceNorm :
    Norm (SchattenFourSpace ι κ) where
  norm X := schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) X)

private def schattenFourSpaceCore :
    NormedSpace.Core ℂ (SchattenFourSpace ι κ) where
  norm_nonneg X := schattenFour_nonneg _
  norm_smul c X := by
    change schattenFour (c • ((WithLp.equiv 4 (Matrix ι κ ℂ)) X)) =
      ‖c‖ * schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) X)
    exact schattenFour_smul c _
  norm_triangle X Y := by
    change schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) X +
      (WithLp.equiv 4 (Matrix ι κ ℂ)) Y) ≤
      schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) X) +
        schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) Y)
    exact schattenFour_add_le _ _
  norm_eq_zero_iff X := by
    change schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) X) = 0 ↔
      (WithLp.equiv 4 (Matrix ι κ ℂ)) X = 0
    exact schattenFour_eq_zero_iff _

noncomputable instance schattenFourSpaceNormedAddCommGroup :
    NormedAddCommGroup (SchattenFourSpace ι κ) :=
  NormedAddCommGroup.ofCore (schattenFourSpaceCore (ι := ι) (κ := κ))

noncomputable instance schattenFourSpaceNormedSpace :
    NormedSpace ℂ (SchattenFourSpace ι κ) :=
  NormedSpace.ofCore (schattenFourSpaceCore (ι := ι) (κ := κ))

/-- The actual norm agrees with the previously proved formula. -/
theorem schattenFourSpace_norm (X : SchattenFourSpace ι κ) :
    ‖X‖ = schattenFour ((WithLp.equiv 4 (Matrix ι κ ℂ)) X) := rfl

/-- Forget the new norm, retaining the same vector-space coordinates. -/
def schattenFourSpaceLinearEquiv :
    SchattenFourSpace ι κ ≃ₗ[ℂ] Matrix ι κ ℂ where
  toEquiv := WithLp.equiv 4 (Matrix ι κ ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance schattenFourSpaceFiniteDimensional :
    FiniteDimensional ℂ (SchattenFourSpace ι κ) :=
  FiniteDimensional.of_injective
    (schattenFourSpaceLinearEquiv (ι := ι) (κ := κ)).toLinearMap
    (schattenFourSpaceLinearEquiv (ι := ι) (κ := κ)).injective

/-- The finite Schatten-four target is complete in its own norm. -/
theorem schattenFourSpace_complete :
    CompleteSpace (SchattenFourSpace ι κ) :=
  FiniteDimensional.complete ℂ (SchattenFourSpace ι κ)

/-- Recover the numerical fourth norm of a matrix embedded in this space. -/
theorem schattenFourSpace_ofMatrix_norm (X : Matrix ι κ ℂ) :
    ‖(schattenFourSpaceLinearEquiv (ι := ι) (κ := κ)).symm X‖ =
      schattenFour X := by
  rw [schattenFourSpace_norm]
  rfl

end Parcet.Recovery
