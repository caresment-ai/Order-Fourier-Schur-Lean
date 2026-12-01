import Parcet.GroupTrace.MatrixCStarRange
import Parcet.GroupTrace.MatrixTrace
import Parcet.GroupTrace.RegularCutExtraction

/-!
# The finite amplified trace on the closed concrete C-star algebra

Transport the original, unnormalized matrix trace through the faithful C-star
representation. Its arguments are now genuine bounded block operators in the
closed represented algebra, not bare matrices with a default entrywise norm.

Only norm-topological continuity and bounded tracial moments are asserted.
Normality for the ultraweak operator topology, completed noncommutative Lp
spaces, and canonical cb norms are separate obligations.
-/

noncomputable section

namespace Parcet.GroupTrace

-- The nested star equivalences require deeper typeclass elaboration than the default.
set_option synthInstance.maxHeartbeats 200000

universe uG uι

variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- Recover the unique bounded matrix represented by an element of the closed C-star range. -/
def representedMatrix
    (T : matrixActionRange (G := G) (ι := ι)) :
    Matrix ι ι (groupVonNeumann G) :=
  (CStarMatrix.ofMatrixStarAlgEquiv
    (n := ι) (A := groupVonNeumann G)).symm
      ((matrixActionCStarEquiv (G := G) (ι := ι)).symm T)

@[simp] theorem representedMatrix_add
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedMatrix (T + U) = representedMatrix T + representedMatrix U := by
  simp only [representedMatrix, map_add]

@[simp] theorem representedMatrix_smul
    (c : ℂ) (T : matrixActionRange (G := G) (ι := ι)) :
    representedMatrix (c • T) = c • representedMatrix T := by
  simp only [representedMatrix, map_smul]

@[simp] theorem representedMatrix_mul
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedMatrix (T * U) = representedMatrix T * representedMatrix U := by
  simp only [representedMatrix, map_mul]

@[simp] theorem representedMatrix_star
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedMatrix (star T) = star (representedMatrix T) := by
  simp only [representedMatrix, map_star]

@[simp] theorem representedMatrix_zero :
    representedMatrix (0 : matrixActionRange (G := G) (ι := ι)) = 0 := by
  simp only [representedMatrix, map_zero]

@[simp] theorem representedMatrix_injective :
    Function.Injective (representedMatrix (G := G) (ι := ι)) := by
  intro T U h
  apply (matrixActionCStarEquiv (G := G) (ι := ι)).symm.injective
  apply (CStarMatrix.ofMatrixStarAlgEquiv
    (n := ι) (A := groupVonNeumann G)).symm.injective
  exact h

/-- The unnormalized trace on the closed represented algebra. -/
def representedTrace (T : matrixActionRange (G := G) (ι := ι)) : ℂ :=
  matrixTrace (representedMatrix T)

/-- A complex linear trace on the represented C-star algebra. -/
def representedTraceLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] ℂ where
  toFun := representedTrace
  map_add' T U := by
    simp only [representedTrace, representedMatrix_add, matrixTrace_add]
  map_smul' c T := by
    simp only [representedTrace, representedMatrix_smul, matrixTrace_smul, RingHom.id_apply, smul_eq_mul]

@[simp] theorem representedTraceLinear_apply
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTraceLinear T = representedTrace T := rfl

@[simp] theorem representedTrace_zero :
    representedTrace (0 : matrixActionRange (G := G) (ι := ι)) = 0 := by
  simp [representedTrace]

theorem representedTrace_add
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedTrace (T + U) = representedTrace T + representedTrace U :=
  map_add (representedTraceLinear (G := G) (ι := ι)) T U

/-- Traciality holds in the concrete represented algebra. -/
theorem representedTrace_mul [DecidableEq G]
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedTrace (T * U) = representedTrace (U * T) := by
  simp only [representedTrace, representedMatrix_mul]
  exact matrixTrace_mul (representedMatrix T) (representedMatrix U)

/-- The positive quadratic form is exactly the full matrix coefficient energy. -/
theorem representedTrace_star_mul_self [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTrace (star T * T) =
      (matrixCoefficientEnergy (representedMatrix T) : ℂ) := by
  simp only [representedTrace, representedMatrix_mul, representedMatrix_star]
  exact matrixTrace_star_mul_self (representedMatrix T)

/-- Faithfulness survives transport to the represented C-star algebra. -/
theorem representedTrace_faithful [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι))
    (hT : representedTrace (star T * T) = 0) : T = 0 := by
  have hmatrix : representedMatrix T = 0 := by
    apply matrixTrace_faithful
    simpa only [representedTrace, representedMatrix_mul, representedMatrix_star] using hT
  apply representedMatrix_injective
  simpa only [representedMatrix_zero] using hmatrix

/-- The represented second moment is the full Fourier coefficient energy. -/
theorem representedTrace_plancherel [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    (representedTrace (star T * T)).re =
      ∑' g : G, ∑ i, ∑ j,
        ‖matrixFourierCoefficient (representedMatrix T) g i j‖ ^ 2 := by
  rw [representedTrace_star_mul_self, Complex.ofReal_re]
  exact matrixCoefficientEnergy_eq_tsum (representedMatrix T)

/-- The fourth tracial moment is an actual nonnegative group coefficient energy. -/
theorem representedTrace_fourth_moment [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    (representedTrace ((T * star T) * (T * star T))).re =
      matrixCoefficientEnergy
        (representedMatrix T * (representedMatrix T).conjTranspose) := by
  simp only [representedTrace, representedMatrix_mul, representedMatrix_star]
  exact matrixTracialFourthMoment_eq_energy (representedMatrix T)

open scoped Matrix.L2OpNorm

/-- The original operator-norm endpoint, restated on the represented C-star algebra. -/
theorem represented_freeCut_opNorm_bound
    {α : Type*} [DecidableEq α] [Fintype α]
    (N : ℕ) (T : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    ‖freeRegularCut N (representedMatrix T)‖ ≤ 2 * ‖(T : MatrixOperator (FreeGroup α) ι)‖ := by
  have h : matrixAction (representedMatrix T) =
      (T : MatrixOperator (FreeGroup α) ι) := by
    change matrixActionCStarHom (CStarMatrix.ofMatrix (representedMatrix T)) = _
    simp only [representedMatrix]
    exact (matrixActionCStarEquiv (G := FreeGroup α) (ι := ι)).apply_symm_apply T
      |> congrArg Subtype.val
  rw [← h]
  exact freeRegularCut_opNorm_bound N (representedMatrix T)

end Parcet.GroupTrace
