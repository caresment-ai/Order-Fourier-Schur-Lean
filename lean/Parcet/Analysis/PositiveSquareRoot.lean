import Parcet.Analysis.PositiveFourthSphere

/-! # Strict positivity of the actual positive matrix square root -/

noncomputable section
namespace Parcet.Analysis

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A positive square root of a positive definite matrix is positive definite. -/
theorem positive_squareRoot_posDef {a C : Matrix ι ι ℂ}
    (ha : a.PosSemidef) (ha2 : a * a = C) (hC : C.PosDef) : a.PosDef := by
  refine ⟨ha.isHermitian, fun x hx => ?_⟩
  apply lt_of_le_of_ne (ha.2 x)
  intro hz
  have ha0 : a *ᵥ x = 0 := (ha.dotProduct_mulVec_zero_iff x).mp hz.symm
  have hC0 : C *ᵥ x = 0 := by
    rw [← ha2, ← Matrix.mulVec_mulVec, ha0, Matrix.mulVec_zero]
  have hp := hC.2 x hx
  rw [hC0, dotProduct_zero] at hp
  exact lt_irrefl _ hp

/-- The spectral positive square root preserves positive definiteness. -/
theorem posSemidef_sqrt_posDef {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (hCpd : C.PosDef) : hC.sqrt.PosDef :=
  positive_squareRoot_posDef hC.posSemidef_sqrt hC.sqrt_mul_self hCpd

end Parcet.Analysis
