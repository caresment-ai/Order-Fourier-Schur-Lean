import Parcet.GroupTrace.TracialL2Core

/-!
# A tracial 4-4-2 Holder core inequality, without an L4 norm assumption

The noncommutative matrix trace is evaluated on actual regular operators in
the closed C-star range. Its Hilbert L2 coefficient realization satisfies

  ‖Φ(A* B)‖² ≤ ‖Φ(AA*)‖ · ‖Φ(BB*)‖,

where * denotes adjoint. This follows from cyclicity and Cauchy-Schwarz on
the honest coefficient Hilbert space, without any interpolation or cb claims.

We also prove the cyclic equality between the L2 energies of left and right
Gram operators; these statements are algebraic/Hilbert inequalities, not yet
a declaration that the fourth trace root is a norm or that completed L4 exists.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

/-- Tracial cyclicity in the precise order needed for Cauchy-Schwarz:
τ((A*B)*(A*B)) = τ((AA*)(BB*)). No factors are commuted. -/
theorem representedTrace_adjoint_product_gram [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    representedTrace (star (star A * B) * (star A * B)) =
      representedTrace ((A * star A) * (B * star B)) := by
  calc
    representedTrace (star (star A * B) * (star A * B)) =
        representedTrace (star B * ((A * star A) * B)) := by
      simp only [star_mul, star_star, mul_assoc]
    _ = representedTrace (((A * star A) * B) * star B) :=
      representedTrace_mul (star B) ((A * star A) * B)
    _ = representedTrace ((A * star A) * (B * star B)) := by
      simp only [mul_assoc]

/-- The trace pairing of two right-Gram operators is their actual Hilbert
coefficient inner product, with no abstract trace-form axiom. -/
theorem representedTrace_gram_pair_inner [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    representedTrace ((A * star A) * (B * star B)) =
      @inner ℂ _ _
        (representedCoefficientHilbert (A * star A))
        (representedCoefficientHilbert (B * star B)) := by
  simpa only [star_mul, star_star] using
    (representedCoefficientHilbert_inner (A * star A) (B * star B)).symm

/-- The tracial 4-4-2 Holder core bound: one honest Hilbert Cauchy-Schwarz,
once the cyclic trace identity has been established. -/
theorem representedHolder_4_4_2_sq [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert (star A * B)‖ ^ 2 ≤
      ‖representedCoefficientHilbert (A * star A)‖ *
        ‖representedCoefficientHilbert (B * star B)‖ := by
  calc
    ‖representedCoefficientHilbert (star A * B)‖ ^ 2 =
        (representedTrace (star (star A * B) * (star A * B))).re :=
      representedCoefficientHilbert_norm_sq (star A * B)
    _ = (representedTrace ((A * star A) * (B * star B))).re :=
      congrArg Complex.re (representedTrace_adjoint_product_gram A B)
    _ ≤ ‖representedTrace ((A * star A) * (B * star B))‖ :=
      Complex.re_le_norm _
    _ = ‖@inner ℂ _ _
          (representedCoefficientHilbert (A * star A))
          (representedCoefficientHilbert (B * star B))‖ := by
      rw [representedTrace_gram_pair_inner]
    _ ≤ ‖representedCoefficientHilbert (A * star A)‖ *
          ‖representedCoefficientHilbert (B * star B)‖ :=
      norm_inner_le_norm _ _

/-- The version for AB places A*A on the left and BB* on the right. -/
theorem representedHolder_product_sq [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert (A * B)‖ ^ 2 ≤
      ‖representedCoefficientHilbert (star A * A)‖ *
        ‖representedCoefficientHilbert (B * star B)‖ := by
  simpa only [star_star] using
    (representedHolder_4_4_2_sq (star A) B)

/-- The trace of the square of the left Gram equals that of the right Gram
by cycling exactly one star factor. -/
theorem representedTrace_gram_squares_cyclic [DecidableEq G]
    (A : matrixActionRange (G := G) (ι := ι)) :
    representedTrace ((star A * A) * (star A * A)) =
      representedTrace ((A * star A) * (A * star A)) := by
  calc
    representedTrace ((star A * A) * (star A * A)) =
        representedTrace (star A * ((A * star A) * A)) := by
      simp only [mul_assoc]
    _ = representedTrace (((A * star A) * A) * star A) :=
      representedTrace_mul (star A) ((A * star A) * A)
    _ = representedTrace ((A * star A) * (A * star A)) := by
      simp only [mul_assoc]

/-- The fourth trace power does not depend on whether the Gram is left
or right. The equality is proved by trace cyclicity, not by commutativity. -/
theorem represented_left_right_gram_norm_sq [DecidableEq G]
    (A : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert (star A * A)‖ ^ 2 =
      ‖representedCoefficientHilbert (A * star A)‖ ^ 2 := by
  calc
    ‖representedCoefficientHilbert (star A * A)‖ ^ 2 =
        (representedTrace ((star A * A) * (star A * A))).re := by
      rw [representedCoefficientHilbert_norm_sq]
      simp only [star_mul, star_star]
    _ = (representedTrace ((A * star A) * (A * star A))).re :=
      congrArg Complex.re (representedTrace_gram_squares_cyclic A)
    _ = ‖representedCoefficientHilbert (A * star A)‖ ^ 2 := by
      rw [representedCoefficientHilbert_norm_sq]
      simp only [star_mul, star_star]

/-- Equality of the left/right Gram Hilbert norms (including zero). -/
theorem represented_left_right_gram_norm [DecidableEq G]
    (A : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert (star A * A)‖ =
      ‖representedCoefficientHilbert (A * star A)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (represented_left_right_gram_norm_sq A)

/-- A symmetric 4-4-2 core estimate, with both right-Gram norms.
This is the key component required for a future L4 product bound. -/
theorem representedHolder_product_symmetric_sq [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert (A * B)‖ ^ 2 ≤
      ‖representedCoefficientHilbert (A * star A)‖ *
        ‖representedCoefficientHilbert (B * star B)‖ := by
  simpa only [represented_left_right_gram_norm A] using
    (representedHolder_product_sq A B)

end Parcet.GroupTrace
