import Parcet.GroupTrace.TracialFourthPower
import Parcet.GroupTrace.TracialHolderCore

/-!
# Minkowski and complex homogeneity of the concrete tracial fourth root

The fourth root `(Re τ((T T*)²))^(1/4)` was established to be faithful in
`TracialFourthPower`, and the noncommutative 4-4-2 Holder core was proved
independently in `TracialHolderCore`. We combine these two verified branches
to derive Minkowski's inequality for the fourth root.

The argument stays inside the represented, closed C-star algebra, uses
the actual Hilbert coefficient map and its triangle inequality, and
does not silently assume completed noncommutative L4 or cb norms.

The completion and identification with canonical tracial L4 follow only
after a full normed-space structure and density/functional-analysis
proofs have been constructed.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G] {ι : Type uι}
  [Fintype ι] [DecidableEq ι]

local instance fourthTriangleSpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance fourthTriangleStarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

/-- The actual coefficient-vector map is additive on represented operators. -/
@[simp] theorem representedCoefficientHilbert_add
    (A B : matrixActionRange (G := G) (ι := ι)) :
    representedCoefficientHilbert (A + B) =
      representedCoefficientHilbert A + representedCoefficientHilbert B := by
  simp only [representedCoefficientHilbert, representedMatrix_add,
    matrixCoefficientHilbert_add]

/-- The coefficient-vector map is complex linear. -/
@[simp] theorem representedCoefficientHilbert_smul
    (c : ℂ) (A : matrixActionRange (G := G) (ι := ι)) :
    representedCoefficientHilbert (c • A) =
      c • representedCoefficientHilbert A := by
  simp only [representedCoefficientHilbert, representedMatrix_smul,
    matrixCoefficientHilbert_smul]

/-- The square of the fourth root is the *actual* L2 coefficient norm of
the right Gram operator, not an inferred Schatten-class norm. -/
theorem representedFourthRoot_sq_eq_gram [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot T ^ 2 =
      ‖representedCoefficientHilbert (T * star T)‖ := by
  simpa only [representedCoefficientHilbert,
    representedMatrix_mul, representedMatrix_star,
    Matrix.star_eq_conjTranspose] using
    (representedTracialFourthRoot_sq_eq_L2Gram_norm T)

/-- Each mixed Gram term is controlled by the product of fourth roots.
Hölder and equality of left/right Gram norms are proved independently. -/
theorem representedCrossGram_bound [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert (A * star B)‖ ≤
      representedTracialFourthRoot A * representedTracialFourthRoot B := by
  have hholder := representedHolder_product_symmetric_sq A (star B)
  simp only [star_star] at hholder
  rw [represented_left_right_gram_norm B] at hholder
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (representedTracialFourthRoot_nonneg A)
      (representedTracialFourthRoot_nonneg B))).mp
  calc
    ‖representedCoefficientHilbert (A * star B)‖ ^ 2 ≤
        ‖representedCoefficientHilbert (A * star A)‖ *
          ‖representedCoefficientHilbert (B * star B)‖ :=
      hholder
    _ = (representedTracialFourthRoot A *
        representedTracialFourthRoot B) ^ 2 := by
      rw [← representedFourthRoot_sq_eq_gram A,
        ← representedFourthRoot_sq_eq_gram B]
      ring

set_option maxHeartbeats 2000000 in
/-- The Gram of A+B expands into four noncommuting terms. The Hilbert
triangle inequality controls the four corresponding coefficient vectors. -/
theorem representedGram_add_norm_bound
    (A B : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert ((A + B) * star (A + B))‖ ≤
      (‖representedCoefficientHilbert (A * star A)‖ +
        ‖representedCoefficientHilbert (B * star A)‖) +
      (‖representedCoefficientHilbert (A * star B)‖ +
        ‖representedCoefficientHilbert (B * star B)‖) := by
  have hexpand :
      (A + B) * star (A + B) =
        (A * star A + B * star A) +
          (A * star B + B * star B) := by
    rw [star_add, add_mul, mul_add, mul_add]
    abel
  rw [hexpand, representedCoefficientHilbert_add,
    representedCoefficientHilbert_add, representedCoefficientHilbert_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) (norm_add_le _ _))

/-- Minkowski (triangle inequality) for the faithful unnormalized fourth
trace root. No L4 completion or interpolation is presupposed. -/
theorem representedFourthRoot_triangle [DecidableEq G]
    (A B : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot (A + B) ≤
      representedTracialFourthRoot A + representedTracialFourthRoot B := by
  apply (sq_le_sq₀ (representedTracialFourthRoot_nonneg (A + B))
    (add_nonneg (representedTracialFourthRoot_nonneg A)
      (representedTracialFourthRoot_nonneg B))).mp
  calc
    representedTracialFourthRoot (A + B) ^ 2 =
        ‖representedCoefficientHilbert ((A + B) * star (A + B))‖ :=
      representedFourthRoot_sq_eq_gram (A + B)
    _ ≤
        (‖representedCoefficientHilbert (A * star A)‖ +
          ‖representedCoefficientHilbert (B * star A)‖) +
        (‖representedCoefficientHilbert (A * star B)‖ +
          ‖representedCoefficientHilbert (B * star B)‖) :=
      representedGram_add_norm_bound A B
    _ =
        (representedTracialFourthRoot A ^ 2 +
          ‖representedCoefficientHilbert (B * star A)‖) +
        (‖representedCoefficientHilbert (A * star B)‖ +
          representedTracialFourthRoot B ^ 2) := by
      rw [representedFourthRoot_sq_eq_gram A,
        representedFourthRoot_sq_eq_gram B]
    _ ≤
        (representedTracialFourthRoot A ^ 2 +
          representedTracialFourthRoot B * representedTracialFourthRoot A) +
        (representedTracialFourthRoot A * representedTracialFourthRoot B +
          representedTracialFourthRoot B ^ 2) := by
      exact add_le_add
        (add_le_add_left (representedCrossGram_bound B A) _)
        (add_le_add_right (representedCrossGram_bound A B) _)
    _ = (representedTracialFourthRoot A +
        representedTracialFourthRoot B) ^ 2 := by ring

/-- The fourth-root function is zero at the zero operator. -/
@[simp] theorem representedFourthRoot_zero [DecidableEq G] :
    representedTracialFourthRoot
      (0 : matrixActionRange (G := G) (ι := ι)) = 0 :=
  (representedTracialFourthRoot_eq_zero_iff 0).mpr rfl

/-- The positive fourth root is homogeneous for complex scalars. -/
theorem representedFourthRoot_smul [DecidableEq G]
    (c : ℂ) (A : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourthRoot (c • A) =
      ‖c‖ * representedTracialFourthRoot A := by
  have hgram :
      (c • A) * star (c • A) =
        (c * star c) • (A * star A) := by
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (star c) c]
  apply (sq_eq_sq₀ (representedTracialFourthRoot_nonneg (c • A))
    (mul_nonneg (norm_nonneg _) (representedTracialFourthRoot_nonneg A))).mp
  calc
    representedTracialFourthRoot (c • A) ^ 2 =
        ‖representedCoefficientHilbert ((c • A) * star (c • A))‖ :=
      representedFourthRoot_sq_eq_gram (c • A)
    _ = ‖c‖ * ‖c‖ *
        ‖representedCoefficientHilbert (A * star A)‖ := by
      rw [hgram, representedCoefficientHilbert_smul, norm_smul, norm_mul, norm_star]
    _ = (‖c‖ * representedTracialFourthRoot A) ^ 2 := by
      rw [← representedFourthRoot_sq_eq_gram A]
      ring

end Parcet.GroupTrace
