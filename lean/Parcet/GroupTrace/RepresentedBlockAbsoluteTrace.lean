import Parcet.GroupTrace.RepresentedBlockDiagonal
import Parcet.GroupTrace.ConcreteAbsolutePairing

/-!
# Absolute traces of actual represented blocks

The positive CFC square root respects the genuine represented diagonal.
The unnormalized trace of the absolute value is therefore additive on
the two blocks. Left isometries and right coisometries inside the
represented algebra preserve this absolute trace.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis

private theorem tracialBlock_binary_nonneg {A B C : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder C] [StarOrderedRing C]
    (D : A → B → C)
    (hstar : ∀ X Y, star (D X Y) = D (star X) (star Y))
    (hmul : ∀ X X' Y Y', D X Y * D X' Y' = D (X * X') (Y * Y'))
    (X : A) (Y : B) (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ D X Y := by
  let H := D (CFC.sqrt X) (CFC.sqrt Y)
  have hx : star (CFC.sqrt X) = CFC.sqrt X :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := X))).star_eq
  have hy : star (CFC.sqrt Y) = CFC.sqrt Y :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := Y))).star_eq
  have heq : star H * H = D X Y := by
    change star (D (CFC.sqrt X) (CFC.sqrt Y)) * D (CFC.sqrt X) (CFC.sqrt Y) = _
    rw [hstar, hx, hy, hmul, CFC.sqrt_mul_sqrt_self X hX, CFC.sqrt_mul_sqrt_self Y hY]
  rw [← heq]
  exact star_mul_self_nonneg H

private theorem tracialBlock_binary_cfcSqrt {A B C : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder C] [StarOrderedRing C]
    (D : A → B → C)
    (hmul : ∀ X X' Y Y', D X Y * D X' Y' = D (X * X') (Y * Y'))
    (hpos : ∀ X Y, 0 ≤ X → 0 ≤ Y → 0 ≤ D X Y)
    (X : A) (Y : B) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    CFC.sqrt (D X Y) = D (CFC.sqrt X) (CFC.sqrt Y) := by
  apply CFC.sqrt_unique
  · rw [hmul, CFC.sqrt_mul_sqrt_self X hX, CFC.sqrt_mul_sqrt_self Y hY]
  · exact hpos _ _ CFC.sqrt_nonneg CFC.sqrt_nonneg

private theorem tracialBlock_cfcSqrt_coisometry {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (U X : A) (hU : U * star U = 1) (hX : 0 ≤ X) :
    CFC.sqrt (star U * X * U) = star U * CFC.sqrt X * U := by
  apply CFC.sqrt_unique
  · calc
      (star U * CFC.sqrt X * U) * (star U * CFC.sqrt X * U) =
          star U * CFC.sqrt X * (U * star U) * CFC.sqrt X * U := by simp only [mul_assoc]
      _ = star U * (CFC.sqrt X * CFC.sqrt X) * U := by
        rw [hU]
        simp only [mul_one, mul_assoc]
      _ = star U * X * U := by rw [CFC.sqrt_mul_sqrt_self X hX]
  · exact conjugate_nonneg CFC.sqrt_nonneg U

private theorem tracialBlock_absoluteTrace_right {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ X Y, τ (X * Y) = τ (Y * X))
    (Z U : A) (hU : U * star U = 1) :
    (τ (CFC.sqrt (star (Z * U) * (Z * U)))).re =
      (τ (CFC.sqrt (star Z * Z))).re := by
  have hGram : star (Z * U) * (Z * U) = star U * (star Z * Z) * U := by
    simp only [star_mul, mul_assoc]
  rw [hGram, tracialBlock_cfcSqrt_coisometry U (star Z * Z) hU (star_mul_self_nonneg Z)]
  have htrace : ∀ S : A, τ (star U * S * U) = τ S := by
    intro S
    calc
      _ = τ ((S * U) * star U) := by rw [mul_assoc, htr]
      _ = τ S := by rw [mul_assoc, hU, mul_one]
  rw [htrace]

universe uG uι uκ

variable {G : Type uG} [Group G]

local instance representedBlockAbsoluteTraceOperatorRealSMul {n : Type*} [Fintype n] :
    SMul ℝ (MatrixOperator G n) := ContinuousLinearMap.instSMul

local instance representedBlockAbsoluteTraceOrder {n : Type*} [Fintype n] [DecidableEq n] :
    PartialOrder (matrixActionRange (G := G) (ι := n)) :=
  CStarAlgebra.spectralOrder _
local instance representedBlockAbsoluteTraceStarOrder {n : Type*} [Fintype n] [DecidableEq n] :
    StarOrderedRing (matrixActionRange (G := G) (ι := n)) :=
  CStarAlgebra.spectralOrderedRing _

variable {ι : Type uι} {κ : Type uκ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- The actual positive CFC square root at one represented matrix level. -/
def representedCfcSqrt (X : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := ι) := CFC.sqrt X

omit [Fintype κ] [DecidableEq κ] in
theorem representedCfcSqrt_eq (X : matrixActionRange (G := G) (ι := ι)) :
    representedCfcSqrt X = CFC.sqrt X := rfl

/-- A diagonal of two positive represented operators is positive. -/
theorem representedBlockDiagonal_nonneg
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ representedBlockDiagonal X Y :=
  tracialBlock_binary_nonneg representedBlockDiagonal representedBlockDiagonal_star
    representedBlockDiagonal_mul X Y hX hY

/-- The actual CFC square root of the represented positive diagonal. -/
theorem representedBlockDiagonal_cfcSqrt
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    representedCfcSqrt (representedBlockDiagonal X Y) =
      representedBlockDiagonal (representedCfcSqrt X) (representedCfcSqrt Y) :=
  tracialBlock_binary_cfcSqrt
    (A := matrixActionRange (G := G) (ι := ι))
    (B := matrixActionRange (G := G) (ι := κ))
    (C := matrixActionRange (G := G) (ι := ι ⊕ κ))
    (representedBlockDiagonal (G := G) (ι := ι) (κ := κ))
    (representedBlockDiagonal_mul (G := G) (ι := ι) (κ := κ))
    (representedBlockDiagonal_nonneg (G := G) (ι := ι) (κ := κ)) X Y hX hY

omit [Fintype κ] [DecidableEq κ] in
/-- The genuine absolute trace at a represented matrix level. -/
def representedAbsoluteTrace (Z : matrixActionRange (G := G) (ι := ι)) : ℝ :=
  (representedTrace (representedCfcSqrt (star Z * Z))).re

omit [Fintype κ] [DecidableEq κ] in
theorem representedAbsoluteTrace_nonneg [DecidableEq G]
    (Z : matrixActionRange (G := G) (ι := ι)) : 0 ≤ representedAbsoluteTrace Z :=
  absolute_trace_nonneg (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    representedTraceCLM_positive Z

omit [Fintype κ] [DecidableEq κ] in
theorem representedAbsoluteTrace_pairing [DecidableEq G]
    (Y Z : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace (Y * Z)‖ ≤ ‖Y‖ * representedAbsoluteTrace Z :=
  representedTraceCLM_absolute_pairing Y Z

/-- Exact additivity of the absolute trace on the actual represented diagonal. -/
theorem representedBlockDiagonal_absoluteTrace
    (X : matrixActionRange (G := G) (ι := ι))
    (Y : matrixActionRange (G := G) (ι := κ)) :
    representedAbsoluteTrace (representedBlockDiagonal X Y) =
      representedAbsoluteTrace X + representedAbsoluteTrace Y := by
  unfold representedAbsoluteTrace
  rw [representedBlockDiagonal_star, representedBlockDiagonal_mul,
    representedBlockDiagonal_cfcSqrt _ _ (star_mul_self_nonneg X) (star_mul_self_nonneg Y),
    representedBlockDiagonal_trace, Complex.add_re]

omit [Fintype κ] [DecidableEq κ] in
theorem represented_cfcSqrt_coisometry_conjugation
    (U X : matrixActionRange (G := G) (ι := ι))
    (hU : U * star U = 1) (hX : 0 ≤ X) :
    CFC.sqrt (star U * X * U) = star U * CFC.sqrt X * U :=
  tracialBlock_cfcSqrt_coisometry U X hU hX

omit [Fintype κ] [DecidableEq κ] in
theorem representedAbsoluteTrace_mul_left_isometry
    (U Z : matrixActionRange (G := G) (ι := ι)) (hU : star U * U = 1) :
    representedAbsoluteTrace (U * Z) = representedAbsoluteTrace Z := by
  have hGram : star (U * Z) * (U * Z) = star Z * Z := by
    rw [star_mul]
    calc
      star Z * star U * (U * Z) = star Z * (star U * U) * Z := by simp only [mul_assoc]
      _ = star Z * Z := by rw [hU, mul_one]
  unfold representedAbsoluteTrace
  rw [hGram]

omit [Fintype κ] [DecidableEq κ] in
theorem representedAbsoluteTrace_mul_right_coisometry [DecidableEq G]
    (Z U : matrixActionRange (G := G) (ι := ι)) (hU : U * star U = 1) :
    representedAbsoluteTrace (Z * U) = representedAbsoluteTrace Z :=
  tracialBlock_absoluteTrace_right (representedTraceLinear (G := G) (ι := ι))
    representedTrace_mul Z U hU

omit [Fintype κ] [DecidableEq κ] in
/-- Actual left and right isometric phases preserve the represented absolute trace. -/
theorem representedAbsoluteTrace_isometry_sandwich [DecidableEq G]
    (U Z V : matrixActionRange (G := G) (ι := ι))
    (hU : star U * U = 1) (hV : V * star V = 1) :
    representedAbsoluteTrace (U * Z * V) = representedAbsoluteTrace Z := by
  rw [representedAbsoluteTrace_mul_right_coisometry (U * Z) V hV,
    representedAbsoluteTrace_mul_left_isometry U Z hU]

end Parcet.GroupTrace
