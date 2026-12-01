import Parcet.GroupTrace.RepresentedScalarStarHom
import Parcet.Recovery.ScalarPartialTrace

/-!
# Scalar partial trace of represented group operators

The entrywise canonical group trace is an actual unital positive
complex-linear map to finite scalar matrices. Its positivity follows
from the Gram matrices of the concrete coefficient vectors. Scalar
sandwiching and the unnormalized full trace are preserved literally.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery
open scoped BigOperators Matrix ComplexOrder

universe uG uι uκ uμ

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ} {μ : Type uμ}

/-- Entrywise canonical group trace, retaining the scalar matrix indices. -/
def matrixScalarPartialTrace (X : Matrix ι κ (groupVonNeumann G)) : Matrix ι κ ℂ :=
  fun i j => canonicalTrace (X i j)

@[simp] theorem matrixScalarPartialTrace_apply
    (X : Matrix ι κ (groupVonNeumann G)) (i : ι) (j : κ) :
    matrixScalarPartialTrace X i j = canonicalTrace (X i j) := rfl

theorem matrixScalarPartialTrace_eq_coefficient (X : Matrix ι κ (groupVonNeumann G)) :
    matrixScalarPartialTrace X = matrixFourierCoefficient X 1 := rfl

@[simp] theorem matrixScalarPartialTrace_zero :
    matrixScalarPartialTrace (0 : Matrix ι κ (groupVonNeumann G)) = 0 := by
  ext i j
  exact (canonicalTraceLinear (G := G)).map_zero

@[simp] theorem matrixScalarPartialTrace_add
    (X Y : Matrix ι κ (groupVonNeumann G)) :
    matrixScalarPartialTrace (X + Y) = matrixScalarPartialTrace X + matrixScalarPartialTrace Y := by
  ext i j
  exact (canonicalTraceLinear (G := G)).map_add (X i j) (Y i j)

@[simp] theorem matrixScalarPartialTrace_smul (c : ℂ)
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixScalarPartialTrace (c • X) = c • matrixScalarPartialTrace X := by
  ext i j
  exact (canonicalTraceLinear (G := G)).map_smul c (X i j)

def matrixScalarPartialTraceLinearMap :
    Matrix ι κ (groupVonNeumann G) →ₗ[ℂ] Matrix ι κ ℂ where
  toFun := matrixScalarPartialTrace
  map_add' := matrixScalarPartialTrace_add
  map_smul' := matrixScalarPartialTrace_smul

@[simp] theorem matrixScalarPartialTrace_conjTranspose
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixScalarPartialTrace X.conjTranspose = (matrixScalarPartialTrace X).conjTranspose := by
  ext i j
  simp only [matrixScalarPartialTrace_apply, Matrix.conjTranspose_apply,
    canonicalTrace_star, Complex.star_def]

@[simp] theorem matrixScalarPartialTrace_scalarMatrixLift (L : Matrix ι κ ℂ) :
    matrixScalarPartialTrace (scalarMatrixLift (G := G) L) = L := by
  classical
  ext i j
  change (canonicalTraceLinear (G := G)) (L i j • (1 : groupVonNeumann G)) = L i j
  rw [map_smul]
  change L i j * canonicalTrace (1 : groupVonNeumann G) = L i j
  simp [canonicalTrace]

@[simp] theorem matrixScalarPartialTrace_one [DecidableEq ι] :
    matrixScalarPartialTrace (1 : Matrix ι ι (groupVonNeumann G)) = 1 := by
  rw [← scalarMatrixLift_one, matrixScalarPartialTrace_scalarMatrixLift]

theorem matrixScalarPartialTrace_trace [Fintype ι]
    (X : Matrix ι ι (groupVonNeumann G)) :
    Matrix.trace (matrixScalarPartialTrace X) = matrixTrace X :=
  (matrixTrace_eq_sum X).symm

theorem matrixScalarPartialTrace_lift_mul [Fintype κ]
    (L : Matrix ι κ ℂ) (X : Matrix κ μ (groupVonNeumann G)) :
    matrixScalarPartialTrace (scalarMatrixLift L * X) = L * matrixScalarPartialTrace X :=
  matrixFourierCoefficient_scalarMatrixLift_mul L X 1

theorem matrixScalarPartialTrace_mul_lift [Fintype κ]
    (X : Matrix ι κ (groupVonNeumann G)) (R : Matrix κ μ ℂ) :
    matrixScalarPartialTrace (X * scalarMatrixLift R) = matrixScalarPartialTrace X * R :=
  matrixFourierCoefficient_mul_scalarMatrixLift X R 1

/-- Positivity of a genuine Hilbert Gram matrix, with the complex
inner-product convention used by the group coefficient vectors. -/
def finiteInnerGram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) : Matrix ι ι ℂ := fun i j => @inner ℂ H _ (v i) (v j)

theorem finiteInnerGram_posSemidef {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (v : ι → H) :
    (finiteInnerGram v).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    change star (@inner ℂ H _ (v j) (v i)) = @inner ℂ H _ (v i) (v j)
    exact inner_conj_symm (𝕜 := ℂ) (v i) (v j)
  · have h : 0 ≤ @inner ℂ H _ (∑ i, x i • v i) (∑ i, x i • v i) :=
      RCLike.nonneg_iff.mpr ⟨inner_self_nonneg, inner_self_im _⟩
    have heq : @inner ℂ H _ (∑ i, x i • v i) (∑ i, x i • v i) =
        dotProduct (star x) (finiteInnerGram v *ᵥ x) := by
      rw [sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, finiteInnerGram,
        Matrix.mulVec, dotProduct, Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact heq ▸ h

/-- The partial trace of a rectangular operator Gram is a sum of
ordinary positive Gram matrices of actual vectors in ℓ²(G). -/
theorem matrixScalarPartialTrace_conjTranspose_mul_self_posSemidef
    [Fintype ι] [Fintype κ] (X : Matrix κ ι (groupVonNeumann G)) :
    (matrixScalarPartialTrace (X.conjTranspose * X)).PosSemidef := by
  classical
  have heq : matrixScalarPartialTrace (X.conjTranspose * X) =
      ∑ k : κ, finiteInnerGram (H := GroupHilbert G)
        (fun i => coefficientVector (G := G) (X k i)) := by
    ext i j
    simp only [matrixScalarPartialTrace_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.sum_apply, finiteInnerGram]
    change (canonicalTraceLinear (G := G)) (∑ k, star (X k i) * X k j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact canonicalTrace_star_mul_inner (X k i) (X k j)
  rw [heq]
  apply matrix_posSemidef_finset_sum Finset.univ _
  intro k _
  exact finiteInnerGram_posSemidef (ι := ι) (H := GroupHilbert G)
    (fun i => coefficientVector (G := G) (X k i))

section Represented

variable [Fintype ι] [DecidableEq ι]

local instance tracialScalarPartialTraceCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance tracialScalarPartialTraceCoefficientStarOrder : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- The actual scalar partial trace on the represented C-star algebra. -/
def representedScalarPartialTrace (T : matrixActionRange (G := G) (ι := ι)) :
    Matrix ι ι ℂ := matrixScalarPartialTrace (representedMatrix (G := G) (ι := ι) T)

@[simp] theorem representedScalarPartialTrace_apply
    (T : matrixActionRange (G := G) (ι := ι)) (i j : ι) :
    representedScalarPartialTrace (G := G) (ι := ι) T i j =
      canonicalTrace (representedMatrix (G := G) (ι := ι) T i j) := rfl

theorem representedScalarPartialTrace_eq_coefficient
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := ι) T =
      matrixFourierCoefficient (representedMatrix (G := G) (ι := ι) T) 1 := rfl

@[simp] theorem representedScalarPartialTrace_add
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := ι) (T + U) =
      representedScalarPartialTrace (G := G) (ι := ι) T +
        representedScalarPartialTrace (G := G) (ι := ι) U := by
  simp only [representedScalarPartialTrace, representedMatrix_add, matrixScalarPartialTrace_add]

@[simp] theorem representedScalarPartialTrace_smul (c : ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := ι) (c • T) =
      c • representedScalarPartialTrace (G := G) (ι := ι) T := by
  simp only [representedScalarPartialTrace, representedMatrix_smul, matrixScalarPartialTrace_smul]

def representedScalarPartialTraceLinearMap :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := representedScalarPartialTrace (G := G) (ι := ι)
  map_add' := representedScalarPartialTrace_add
  map_smul' := representedScalarPartialTrace_smul

@[simp] theorem representedScalarPartialTrace_zero :
    representedScalarPartialTrace (G := G) (ι := ι) 0 = 0 :=
  (representedScalarPartialTraceLinearMap (G := G) (ι := ι)).map_zero

@[simp] theorem representedScalarPartialTrace_sub
    (T U : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := ι) (T - U) =
      representedScalarPartialTrace (G := G) (ι := ι) T -
        representedScalarPartialTrace (G := G) (ι := ι) U :=
  map_sub (representedScalarPartialTraceLinearMap (G := G) (ι := ι)) T U

@[simp] theorem representedScalarPartialTrace_one :
    representedScalarPartialTrace (G := G) (ι := ι) 1 = 1 := by
  simp only [representedScalarPartialTrace, representedMatrix_one, matrixScalarPartialTrace_one]

@[simp] theorem representedScalarPartialTrace_star
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := ι) (star T) =
      (representedScalarPartialTrace (G := G) (ι := ι) T).conjTranspose := by
  simp only [representedScalarPartialTrace, representedMatrix_star,
    Matrix.star_eq_conjTranspose, matrixScalarPartialTrace_conjTranspose]

theorem representedScalarPartialTrace_trace
    (T : matrixActionRange (G := G) (ι := ι)) :
    Matrix.trace (representedScalarPartialTrace (G := G) (ι := ι) T) =
      representedTrace (G := G) (ι := ι) T :=
  matrixScalarPartialTrace_trace (representedMatrix (G := G) (ι := ι) T)

theorem representedScalarPartialTrace_representedScalarSandwich
    [Fintype κ] [DecidableEq κ] (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := κ) (representedScalarSandwich L R T) =
      L * representedScalarPartialTrace (G := G) (ι := ι) T * R :=
  representedScalarSandwich_coefficient L R T 1

theorem representedScalarPartialTrace_scalar_mul_scalar
    (L R : Matrix ι ι ℂ) (T : matrixActionRange (G := G) (ι := ι)) :
    representedScalarPartialTrace (G := G) (ι := ι)
        (representedScalarMatrix (G := G) L * T * representedScalarMatrix (G := G) R) =
      L * representedScalarPartialTrace (G := G) (ι := ι) T * R := by
  rw [← representedScalarSandwich_eq_mul]
  exact representedScalarPartialTrace_representedScalarSandwich (G := G) (ι := ι) L R T

@[simp] theorem representedScalarPartialTrace_representedScalarMatrix (L : Matrix ι ι ℂ) :
    representedScalarPartialTrace (G := G) (ι := ι) (representedScalarMatrix (G := G) L) = L := by
  simp only [representedScalarPartialTrace, representedScalarMatrix_matrix,
    matrixScalarPartialTrace_scalarMatrixLift]

theorem representedScalarPartialTrace_star_mul_self_posSemidef
    (T : matrixActionRange (G := G) (ι := ι)) :
    (representedScalarPartialTrace (G := G) (ι := ι) (star T * T)).PosSemidef := by
  simpa only [representedScalarPartialTrace, representedMatrix_mul,
    representedMatrix_star, Matrix.star_eq_conjTranspose] using
    matrixScalarPartialTrace_conjTranspose_mul_self_posSemidef
      (representedMatrix (G := G) (ι := ι) T)

local instance tracialScalarPartialTraceRangeOrder :
    PartialOrder (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrder (matrixActionRange (G := G) (ι := ι))
local instance tracialScalarPartialTraceRangeStarOrder :
    StarOrderedRing (matrixActionRange (G := G) (ι := ι)) :=
  CStarAlgebra.spectralOrderedRing (matrixActionRange (G := G) (ι := ι))
local instance tracialScalarPartialTraceRangeOrderedAdd :
    IsOrderedAddMonoid (matrixActionRange (G := G) (ι := ι)) :=
  StarOrderedRing.toIsOrderedAddMonoid
local instance tracialScalarPartialTraceRangeAddLeftMono :
    AddLeftMono (matrixActionRange (G := G) (ι := ι)) :=
  IsOrderedAddMonoid.toAddLeftMono
local instance tracialScalarPartialTraceRangeAddRightMono :
    AddRightMono (matrixActionRange (G := G) (ι := ι)) :=
  IsOrderedAddMonoid.toAddRightMono

theorem representedScalarPartialTrace_posSemidef_of_nonneg
    (T : matrixActionRange (G := G) (ι := ι)) (hT : 0 ≤ T) :
    (representedScalarPartialTrace (G := G) (ι := ι) T).PosSemidef := by
  refine AddSubmonoid.closure_induction (motive := fun S _ =>
    (representedScalarPartialTrace (G := G) (ι := ι) S).PosSemidef)
    ?_ ?_ ?_ (StarOrderedRing.nonneg_iff.mp hT)
  · rintro S ⟨R, rfl⟩
    exact representedScalarPartialTrace_star_mul_self_posSemidef (G := G) (ι := ι) R
  · change (representedScalarPartialTrace (G := G) (ι := ι) 0).PosSemidef
    rw [representedScalarPartialTrace_zero]
    exact Matrix.PosSemidef.zero
  · intro S R _ _ hS hR
    change (representedScalarPartialTrace (G := G) (ι := ι) (S + R)).PosSemidef
    rw [representedScalarPartialTrace_add]
    exact hS.add hR

theorem representedScalarPartialTrace_sub_posSemidef
    (T U : matrixActionRange (G := G) (ι := ι)) (hTU : T ≤ U) :
    (representedScalarPartialTrace (G := G) (ι := ι) U -
      representedScalarPartialTrace (G := G) (ι := ι) T).PosSemidef := by
  rw [← representedScalarPartialTrace_sub]
  exact representedScalarPartialTrace_posSemidef_of_nonneg (G := G) (ι := ι)
    (U - T) (sub_nonneg.mpr hTU)

end Represented

end Parcet.GroupTrace
