import Parcet.Analysis.TraceQuadraticObjective
import Parcet.Analysis.PositiveFourthOptimizer
import Parcet.GroupTrace.TracialScalarPartialTrace

/-!
# The actual represented trace objective for scalar weight optimization

The objective is the fourth trace polynomial of the actual bounded group
operator and its scalar weights. Positivity, separate quadratic
homogeneity, and positive-order monotonicity are proved directly. The
compact optimizer therefore supplies strictly positive maximizing scalar
weights without any interpolation or factorization hypothesis.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped Matrix.L2OpNorm ComplexOrder

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

attribute [local instance] finiteMatrixCStarAlgebra

local instance fourthOptimizationRangeCStarAlgebra :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationRangeSemigroup :
    Semigroup (matrixActionRange (G := G) (ι := ι)) := inferInstance
local instance fourthOptimizationRangeNonUnitalSemiring :
    NonUnitalSemiring (matrixActionRange (G := G) (ι := ι)) := inferInstance

local instance fourthOptimizationScalarOrder : PartialOrder (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrder _
local instance fourthOptimizationScalarStarOrder : StarOrderedRing (Matrix ι ι ℂ) :=
  CStarAlgebra.spectralOrderedRing _
local instance fourthOptimizationRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrder _
local instance fourthOptimizationRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing _

omit [DecidableEq G] in
/-- Positivity of the actual scalar embedding, proved from a concrete matrix square root. -/
theorem representedScalarMatrix_posSemidef_nonneg
    (C : Matrix ι ι ℂ) (hC : C.PosSemidef) :
    0 ≤ representedScalarMatrix (G := G) C := by
  have hs : star (representedScalarMatrix (G := G) hC.sqrt) =
      representedScalarMatrix (G := G) hC.sqrt := by
    rw [← representedScalarMatrix_star, Matrix.star_eq_conjTranspose,
      hC.posSemidef_sqrt.isHermitian.eq]
  have he : representedScalarMatrix (G := G) C =
      star (representedScalarMatrix (G := G) hC.sqrt) *
        representedScalarMatrix (G := G) hC.sqrt := by
    rw [hs, ← representedScalarMatrix_mul, hC.sqrt_mul_self]
  rw [he]
  exact star_mul_self_nonneg _

/-- The literal positive fourth-moment weight objective. -/
def representedFourthOptimizationObjective
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) : ℝ :=
  traceSquareProduct (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedScalarMatrix (G := G) C) (Y * representedScalarMatrix (G := G) D * star Y)

/-- The chosen polynomial is exactly the conventional fourth trace expression. -/
theorem representedFourthOptimizationObjective_eq
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) :
    representedFourthOptimizationObjective Y C D =
      (representedTrace ((star Y * representedScalarMatrix (G := G) C * Y *
        representedScalarMatrix (G := G) D) ^ 2)).re := by
  simpa only [representedFourthOptimizationObjective, traceSquareProduct,
    ContinuousLinearMap.coe_coe, representedTraceCLM_apply, pow_two, mul_assoc] using
    congrArg Complex.re (representedTrace_mul
      (representedScalarMatrix (G := G) C * Y * representedScalarMatrix (G := G) D * star Y *
        representedScalarMatrix (G := G) C * Y * representedScalarMatrix (G := G) D) (star Y))

theorem representedFourthOptimizationObjective_star_swap
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ) :
    representedFourthOptimizationObjective Y C D =
      representedFourthOptimizationObjective (star Y) D C := by
  rw [representedFourthOptimizationObjective_eq]
  simpa only [representedFourthOptimizationObjective, traceSquareProduct,
    ContinuousLinearMap.coe_coe, representedTraceCLM_apply, star_star] using
    traceSquareProduct_swap (representedTraceCLM (G := G) (ι := ι)).toLinearMap
      (fun X Z => representedTrace_mul X Z)
      (star Y * representedScalarMatrix (G := G) C * Y) (representedScalarMatrix (G := G) D)

theorem representedFourthOptimizationObjective_nonneg
    (Y : matrixActionRange (G := G) (ι := ι)) (C D : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ representedFourthOptimizationObjective Y C D := by
  exact traceSquareProduct_nonneg (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι))
    (fun X Z => representedTrace_mul X Z) _ _
    (representedScalarMatrix_posSemidef_nonneg C hC)
    (conjugate_nonneg' (representedScalarMatrix_posSemidef_nonneg D hD) Y)

theorem representedFourthOptimizationObjective_add_left_le
    (Y : matrixActionRange (G := G) (ι := ι)) (C D P : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) :
    representedFourthOptimizationObjective Y C D ≤
      representedFourthOptimizationObjective Y (C + P) D := by
  simp only [representedFourthOptimizationObjective, representedScalarMatrix_add]
  exact traceSquareProduct_mono_add_left (representedTraceCLM (G := G) (ι := ι)).toLinearMap
    (representedTraceCLM_positive (G := G) (ι := ι))
    (fun X Z => representedTrace_mul X Z) _ _ _
    (representedScalarMatrix_posSemidef_nonneg C hC)
    (conjugate_nonneg' (representedScalarMatrix_posSemidef_nonneg D hD) Y)
    (representedScalarMatrix_posSemidef_nonneg P hP)

theorem representedFourthOptimizationObjective_add_right_le
    (Y : matrixActionRange (G := G) (ι := ι)) (C D P : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) :
    representedFourthOptimizationObjective Y C D ≤
      representedFourthOptimizationObjective Y C (D + P) := by
  rw [representedFourthOptimizationObjective_star_swap Y C D,
    representedFourthOptimizationObjective_star_swap Y C (D + P)]
  exact representedFourthOptimizationObjective_add_left_le (star Y) D C P hD hC hP

theorem representedFourthOptimizationObjective_real_smul_left
    (Y : matrixActionRange (G := G) (ι := ι)) (r : ℝ) (C D : Matrix ι ι ℂ) :
    representedFourthOptimizationObjective Y ((r : ℂ) • C) D =
      r ^ 2 * representedFourthOptimizationObjective Y C D := by
  simp only [representedFourthOptimizationObjective, representedScalarMatrix_smul,
    traceSquareProduct_real_smul_left]

theorem representedFourthOptimizationObjective_real_smul_right
    (Y : matrixActionRange (G := G) (ι := ι)) (r : ℝ) (C D : Matrix ι ι ℂ) :
    representedFourthOptimizationObjective Y C ((r : ℂ) • D) =
      r ^ 2 * representedFourthOptimizationObjective Y C D := by
  simp only [representedFourthOptimizationObjective, representedScalarMatrix_smul,
    mul_smul_comm, smul_mul_assoc, traceSquareProduct_real_smul_right]

theorem representedFourthOptimizationObjective_continuous
    (Y : matrixActionRange (G := G) (ι := ι)) :
    Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ =>
      representedFourthOptimizationObjective Y p.1 p.2) := by
  have hscalar : Continuous (representedScalarMatrix (G := G) (ι := ι)) :=
    representedScalarMatrixStarAlgHom_continuous
  exact Complex.continuous_re.comp ((representedTraceCLM (G := G) (ι := ι)).continuous.comp
    (((hscalar.comp continuous_fst).mul
      ((continuous_const.mul (hscalar.comp continuous_snd)).mul continuous_const)).pow 2))

/-- Actual positive definite maximizing scalar weights for every positive regularization. -/
theorem exists_representedFourth_regularized_max [Nonempty ι]
    (Y : matrixActionRange (G := G) (ι := ι)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C ∈ positiveFourthSphere ι, ∃ D ∈ positiveFourthSphere ι,
      C.PosDef ∧ D.PosDef ∧
      ∀ C' ∈ positiveFourthSphere ι, ∀ D' ∈ positiveFourthSphere ι,
        representedFourthOptimizationObjective Y C' D' +
            ε * (Matrix.trace C').re * (Matrix.trace D').re ≤
          representedFourthOptimizationObjective Y C D +
            ε * (Matrix.trace C).re * (Matrix.trace D).re :=
  exists_posDef_fourth_regularized_max (representedFourthOptimizationObjective Y)
    (representedFourthOptimizationObjective_continuous Y)
    (fun r _ C D _ _ => representedFourthOptimizationObjective_real_smul_left Y r C D)
    (fun r _ C D _ _ => representedFourthOptimizationObjective_real_smul_right Y r C D)
    (representedFourthOptimizationObjective_add_left_le Y)
    (representedFourthOptimizationObjective_add_right_le Y) ε hε

end Parcet.GroupTrace
