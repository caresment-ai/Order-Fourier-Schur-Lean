import Parcet.GroupTrace.TraceDensityScalarSandwich
import Parcet.GroupTrace.TracialMatrixL1Endpoint
import Parcet.GroupTrace.ScalarMatrixCoordinates

/-!
# Actual amplifications of closed trace densities

Every entry is evaluation of the actual operator-dual functional on a
literal matrix unit. The resulting maps are continuous linear maps in
the operator norms, with a bound uniform in the amplification level.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery
open scoped BigOperators Matrix.L2OpNorm

variable {G ι κ : Type*} [Group G]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance densityAmplificationGroupDecidable : DecidableEq G := Classical.decEq G

local instance densityAmplificationRangeCStar {j : Type*} [Fintype j] [DecidableEq j] :
    CStarAlgebra (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityAmplificationRangeNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityAmplificationRangeSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityAmplificationRangeModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityAmplificationRangeNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (matrixActionRange (G := G) (ι := j)) := inferInstance

local instance densityAmplificationClosedNormed {j : Type*} [Fintype j] [DecidableEq j] :
    NormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityAmplificationClosedSeminormed {j : Type*} [Fintype j] [DecidableEq j] :
    SeminormedAddCommGroup (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityAmplificationClosedModule {j : Type*} [Fintype j] [DecidableEq j] :
    Module ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

local instance densityAmplificationClosedNormedSpace {j : Type*} [Fintype j] [DecidableEq j] :
    NormedSpace ℂ (representedTraceDensitySpace (G := G) (ι := j)) := inferInstance

omit [DecidableEq κ] in
private theorem densityMatrixUnit_expansion {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (X : Matrix κ κ E) (k l : ι) :
    (∑ i, ∑ j, ∑ r, ∑ s, (A i r * B s j) •
      (if k = i ∧ l = j then X r s else 0)) =
      ∑ r, ∑ s, (A k r * B s l) • X r s := by
  simp [smul_ite, ite_and]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem densityLinear_coefficient_sum {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : E →ₗ[ℂ] ℂ) (Z : ι → ι → κ → κ → E) (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) *
      f (Z u.1 v.1 u.2 v.2) * V v.1 v.2) =
      f (∑ i, ∑ j, ∑ r, ∑ s, (star (U i r) * V j s) • Z i j r s) := by
  simp only [Fintype.sum_prod_type, map_sum, map_smul, smul_eq_mul]
  calc
    _ = ∑ i, ∑ j, ∑ r, ∑ s, star (U i r) * f (Z i j r s) * V j s := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring

omit [DecidableEq κ] in
private theorem densityLinear_matrixUnit_expansion
    {E H : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid H] [Module ℂ H]
    (L : E →ₗ[ℂ] Matrix ι ι H) (hL : Function.Injective L)
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (X : Matrix κ κ H)
    (Z : ι → ι → κ → κ → E) (T : E)
    (hZ : ∀ i j r s k l, L (Z i j r s) k l = if k = i ∧ l = j then X r s else 0)
    (hT : L T = scalarModuleSandwich A B X) :
    (∑ i, ∑ j, ∑ r, ∑ s, (A i r * B s j) • Z i j r s) = T := by
  apply hL
  simp only [map_sum, map_smul]
  rw [hT]
  apply Matrix.ext
  intro k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, hZ, scalarModuleSandwich]
  exact densityMatrixUnit_expansion A B X k l

private theorem densityMatrix_coefficient_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E →L[ℂ] ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) (R : ℝ) (hR : 0 ≤ R)
    (S : Matrix ι κ ℂ → Matrix ι κ ℂ → E)
    (hp : ∀ U V, (∑ u : ι × κ, ∑ v : ι × κ,
      star (U u.1 u.2) * M u v * V v.1 v.2) = f (S U V))
    (hs : ∀ U V, ‖S U V‖ ≤ Real.sqrt (frobeniusSq U) * Real.sqrt (frobeniusSq V) * R) :
    ‖M‖ ≤ ‖f‖ * R := by
  apply matrix_opNorm_le_of_coefficient_bound _ _ (mul_nonneg (norm_nonneg f) hR)
  intro U V
  rw [hp]
  calc
    _ ≤ ‖f‖ * ‖S U V‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (Real.sqrt (frobeniusSq U) * Real.sqrt (frobeniusSq V) * R) :=
      mul_le_mul_of_nonneg_left (hs U V) (norm_nonneg f)
    _ = _ := by ring

private def densityAmplificationCoordinatesLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] Matrix ι ι (groupVonNeumann G) where
  toFun := representedMatrix
  map_add' := representedMatrix_add
  map_smul' := representedMatrix_smul

private theorem densityAmplificationCoordinatesLinear_apply
    (X : matrixActionRange (G := G) (ι := ι)) :
    densityAmplificationCoordinatesLinear (G := G) X = representedMatrix X := rfl

theorem representedScalarSandwich_matrixUnit_expansion
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ)
    (X : matrixActionRange (G := G) (ι := κ)) :
    (∑ i, ∑ j, ∑ r, ∑ s, (A i r * B s j) •
      representedScalarMatrixUnit (G := G) i j (representedScalarEntry (G := G) r s X)) =
      representedScalarSandwich (G := G) A B X := by
  apply densityLinear_matrixUnit_expansion (densityAmplificationCoordinatesLinear (G := G))
    (representedMatrix_injective (G := G) (ι := ι)) A B (representedMatrix X)
    (fun i j r s => representedScalarMatrixUnit (G := G) i j
      (representedScalarEntry (G := G) r s X))
  · intro i j r s k l
    change representedMatrix (representedScalarMatrixUnit (G := G) i j
      (representedScalarEntry (G := G) r s X)) k l = _
    rw [representedScalarMatrixUnit_matrix, representedScalarEntry_matrix]
  · exact representedScalarSandwich_eq_moduleSandwich (G := G) A B X

/-- Literal matrix-unit amplification of a closed trace-density functional. -/
def representedL1DensityAmplificationLinear
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := κ) →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  LinearMap.pi (fun u => LinearMap.pi (fun v =>
    (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ).toLinearMap.comp
      ((representedScalarSandwichLinear (G := G)
          (scalarCoordinateColumn u.1) (scalarCoordinateRow v.1)).comp
        (representedScalarSandwichLinear (G := G)
          (scalarCoordinateRow u.2) (scalarCoordinateColumn v.2)))))

theorem representedL1DensityAmplificationLinear_apply
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (u v : ι × κ) :
    representedL1DensityAmplificationLinear (G := G) (ι := ι) (κ := κ) f X u v =
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
        (representedScalarMatrixUnit (G := G) u.1 v.1
          (representedScalarEntry (G := G) u.2 v.2 X)) := rfl

theorem representedL1DensityAmplificationLinear_scalar_pairing
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) *
      representedL1DensityAmplificationLinear (G := G) (ι := ι) (κ := κ) f X u v * V v.1 v.2) =
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
        (representedScalarSandwich (G := G) (fun i r => star (U i r)) V.transpose X) := by
  exact (densityLinear_coefficient_sum
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ).toLinearMap
      (fun i j r s => representedScalarMatrixUnit (G := G) i j
        (representedScalarEntry (G := G) r s X)) U V).trans
    (congrArg (fun T => (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) T)
      (representedScalarSandwich_matrixUnit_expansion (G := G)
        (fun i r => star (U i r)) V.transpose X))

theorem representedL1DensityAmplificationLinear_bound
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) :
    ‖representedL1DensityAmplificationLinear (G := G) (ι := ι) (κ := κ) f X‖ ≤ ‖f‖ * ‖X‖ := by
  apply densityMatrix_coefficient_bound
    (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ) _ ‖X‖ (norm_nonneg X)
    (fun U V => representedScalarSandwich (G := G) (fun i r => star (U i r)) V.transpose X)
    (representedL1DensityAmplificationLinear_scalar_pairing (G := G) (ι := ι) (κ := κ) f X)
  intro U V
  simpa only [frobeniusSq_entrywiseStar, frobeniusSq_transpose] using
    representedScalarSandwich_hilbertSchmidt_bound (G := G)
      (fun i r => star (U i r)) V.transpose X

/-- A genuine continuous amplification, uniformly bounded by the density norm. -/
def representedL1DensityAmplification
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := κ) →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
  (representedL1DensityAmplificationLinear (G := G) (ι := ι) (κ := κ) f).mkContinuous ‖f‖
    (representedL1DensityAmplificationLinear_bound (G := G) (ι := ι) (κ := κ) f)

@[simp] theorem representedL1DensityAmplification_apply
    (f : representedTraceDensitySpace (G := G) (ι := ι))
    (X : matrixActionRange (G := G) (ι := κ)) (u v : ι × κ) :
    representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f X u v =
      (f : matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ)
        (representedScalarMatrixUnit (G := G) u.1 v.1
          (representedScalarEntry (G := G) u.2 v.2 X)) := rfl

theorem representedL1DensityAmplification_opNorm_le
    (f : representedTraceDensitySpace (G := G) (ι := ι)) :
    ‖representedL1DensityAmplification (G := G) (ι := ι) (κ := κ) f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

end Parcet.GroupTrace
