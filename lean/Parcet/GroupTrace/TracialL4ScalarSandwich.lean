import Parcet.GroupTrace.MatrixTracialScalarIdeal
import Parcet.GroupTrace.TracialL4L2Extension
import Parcet.Recovery.LocalSchurNorm

/-!
# Scalar sandwiches on the completed tracial L4 spaces

The concrete rectangular scalar action has norm at most the product of the
two Euclidean operator norms. It therefore extends to the L4 completions.
The supported Fourier multiplier commutes with this actual extended action,
by the concrete coefficient theorem and density of bounded operators.

This construction does not assume an operator-space identification.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped Matrix.L2OpNorm

universe uG uι uκ

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} {κ : Type uκ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The actual scalar sandwich from the L4 core into the output completion. -/
def representedTracialL4ScalarSandwichLinear
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialL4Core G ι →ₗ[ℂ]
      representedTracialL4Completion (G := G) (ι := κ) :=
  (representedTracialL4CoreToCompletion (G := G) (ι := κ)).toLinearMap.comp
    ((WithLp.linearEquiv 4 ℂ (matrixActionRange (G := G) (ι := κ))).symm.toLinearMap.comp
      ((representedScalarSandwichLinear (G := G) A B).comp
        (WithLp.linearEquiv 4 ℂ (matrixActionRange (G := G) (ι := ι))).toLinearMap))

theorem representedTracialL4ScalarSandwichLinear_apply
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (X : representedTracialL4Core G ι) :
    representedTracialL4ScalarSandwichLinear (G := G) A B X =
      representedTracialL4Inclusion (representedScalarSandwich (G := G) A B
        ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)) := rfl

theorem representedTracialL4ScalarSandwichLinear_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (X : representedTracialL4Core G ι) :
    ‖representedTracialL4ScalarSandwichLinear (G := G) A B X‖ ≤ (‖A‖ * ‖B‖) * ‖X‖ := by
  let T := (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X
  rw [representedTracialL4ScalarSandwichLinear_apply, representedTracialL4Inclusion_norm]
  calc
    representedTracialFourthRoot (representedScalarSandwich (G := G) A B T) ≤
        ‖A‖ * representedTracialFourthRoot T * ‖B‖ :=
      representedTracialFourthRoot_scalarSandwich A B T
    _ = (‖A‖ * ‖B‖) * ‖X‖ := by
      rw [representedTracialL4Core_norm]
      change ‖A‖ * representedTracialFourthRoot T * ‖B‖ =
        (‖A‖ * ‖B‖) * representedTracialFourthRoot T
      ring

/-- Continuity is established in the tracial norm before taking completion. -/
def representedTracialL4ScalarSandwichCore
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialL4Core G ι →L[ℂ]
      representedTracialL4Completion (G := G) (ι := κ) :=
  (representedTracialL4ScalarSandwichLinear (G := G) A B).mkContinuous
    (‖A‖ * ‖B‖) (representedTracialL4ScalarSandwichLinear_bound (G := G) A B)

/-- Rectangular scalar sandwiching on the actual tracial L4 completion. -/
def representedTracialL4ScalarSandwich
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    representedTracialL4Completion (G := G) (ι := ι) →L[ℂ]
      representedTracialL4Completion (G := G) (ι := κ) :=
  (representedTracialL4ScalarSandwichCore (G := G) A B).extend
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing

theorem representedTracialL4ScalarSandwich_core
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (X : representedTracialL4Core G ι) :
    representedTracialL4ScalarSandwich (G := G) A B
        (representedTracialL4CoreToCompletion (G := G) (ι := ι) X) =
      representedTracialL4ScalarSandwichCore (G := G) A B X :=
  ContinuousLinearMap.extend_eq
    (representedTracialL4ScalarSandwichCore (G := G) A B)
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).toContinuousLinearMap
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).isometry.isUniformInducing X

/-- On bounded represented operators this is the literal scalar block product. -/
theorem representedTracialL4ScalarSandwich_inclusion
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4ScalarSandwich (G := G) A B (representedTracialL4Inclusion T) =
      representedTracialL4Inclusion (representedScalarSandwich (G := G) A B T) :=
  representedTracialL4ScalarSandwich_core (G := G) A B
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))).symm T)

/-- The completed scalar action retains the exact dimension-independent bound. -/
theorem representedTracialL4ScalarSandwich_opNorm_le
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) :
    ‖representedTracialL4ScalarSandwich (G := G) A B‖ ≤ ‖A‖ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  apply isClosed_property
    (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι))
    (isClosed_le (representedTracialL4ScalarSandwich (G := G) A B).continuous.norm
      (continuous_const.mul continuous_norm))
  intro X
  rw [representedTracialL4ScalarSandwich_core,
    (representedTracialL4CoreToCompletion (G := G) (ι := ι)).norm_map]
  exact representedTracialL4ScalarSandwichLinear_bound (G := G) A B X

theorem representedTracialL4ScalarSandwich_bound
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialL4Completion (G := G) (ι := ι)) :
    ‖representedTracialL4ScalarSandwich (G := G) A B x‖ ≤ (‖A‖ * ‖B‖) * ‖x‖ :=
  ((representedTracialL4ScalarSandwich (G := G) A B).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (representedTracialL4ScalarSandwich_opNorm_le (G := G) A B)
      (norm_nonneg x))

/-- A continuous linear map is determined by its bounded represented inputs. -/
theorem representedTracialL4_continuousLinearMap_ext
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : representedTracialL4Completion (G := G) (ι := ι) →L[ℂ] E}
    (h : ∀ T : matrixActionRange (G := G) (ι := ι),
      f (representedTracialL4Inclusion T) = g (representedTracialL4Inclusion T)) : f = g := by
  apply DFunLike.coe_injective
  apply (representedTracialL4CoreToCompletion_dense (G := G) (ι := ι)).equalizer
    f.continuous g.continuous
  funext X
  exact h ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)

section FreeSymbol

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Naturality of the Fourier action on every completed matrix level, derived
from the actual bounded scalar block products and density. -/
theorem representedTracialL4SymbolLocal_scalarSandwich
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha
        (representedTracialL4ScalarSandwich (G := FreeGroup α) A B x) =
      representedTracialL4ScalarSandwich (G := FreeGroup α) A B
        (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x) := by
  have h :
      (representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha).comp
          (representedTracialL4ScalarSandwich (G := FreeGroup α) A B) =
        (representedTracialL4ScalarSandwich (G := FreeGroup α) A B).comp
          (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha) := by
    apply representedTracialL4_continuousLinearMap_ext
    intro T
    simp only [ContinuousLinearMap.comp_apply]
    calc
      representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha
          (representedTracialL4ScalarSandwich (G := FreeGroup α) A B
            (representedTracialL4Inclusion T)) =
          representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha
            (representedTracialL4Inclusion (representedScalarSandwich (G := FreeGroup α) A B T)) :=
        congrArg (representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha)
          (representedTracialL4ScalarSandwich_inclusion (G := FreeGroup α) A B T)
      _ = representedTracialL4Inclusion
          (representedFreeSymbolOutput N a (representedScalarSandwich (G := FreeGroup α) A B T)) :=
        representedTracialL4SymbolLocal_inclusion (α := α) (ι := κ) N a ha _
      _ = representedTracialL4Inclusion
          (representedScalarSandwich (G := FreeGroup α) A B (representedFreeSymbolOutput N a T)) :=
        congrArg (representedTracialL4Inclusion (G := FreeGroup α) (ι := κ))
          (representedFreeSymbolOutput_scalarSandwich N a ha A B T)
      _ = representedTracialL4ScalarSandwich (G := FreeGroup α) A B
          (representedTracialL4Inclusion (representedFreeSymbolOutput N a T)) :=
        (representedTracialL4ScalarSandwich_inclusion (G := FreeGroup α) A B
          (representedFreeSymbolOutput N a T)).symm
      _ = representedTracialL4ScalarSandwich (G := FreeGroup α) A B
          (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha
            (representedTracialL4Inclusion T)) :=
        congrArg (representedTracialL4ScalarSandwich (G := FreeGroup α) A B)
          (representedTracialL4SymbolLocal_inclusion (α := α) (ι := ι) N a ha T).symm
  exact congrArg (fun f => f x) h

/-- The multiplier estimate holds for each scalar sandwich test, with exactly
its operator norm at the output level. This includes every S8-weighted test. -/
theorem representedTracialL4SymbolLocal_scalarSandwich_norm_le
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    ‖representedTracialL4ScalarSandwich (G := FreeGroup α) A B
      (representedTracialL4SymbolLocal (α := α) (ι := ι) N a ha x)‖ ≤
      ‖representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha‖ *
        ‖representedTracialL4ScalarSandwich (G := FreeGroup α) A B x‖ := by
  rw [← representedTracialL4SymbolLocal_scalarSandwich N a ha A B x]
  exact (representedTracialL4SymbolLocal (α := α) (ι := κ) N a ha).le_opNorm _

end FreeSymbol

end Parcet.GroupTrace
