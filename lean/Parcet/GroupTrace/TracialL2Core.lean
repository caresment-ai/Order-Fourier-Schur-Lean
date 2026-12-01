import Parcet.GroupTrace.RepresentedTrace
import Mathlib.Topology.Algebra.Module.Basic

/-!
# A concrete Hilbert realization of the tracial L2 core

For a finite rectangular matrix of bounded group von Neumann operators, send
each entry to its actual coefficient vector in ℓ²(G). The resulting nested
finite Hilbert sum has square norm equal to the unnormalized matrix trace of
X*X. Its inner product equals the tracial polarization τ(X*Y).

The represented square-matrix algebra embeds linearly and faithfully into
this Hilbert coefficient space. We define its tracial L2 completion as the
closed linear range inside that concrete complete Hilbert space. This is a
well-defined Hilbert realization; density in the full coefficient space,
identification with independently defined noncommutative Lp constructions,
and L4 interpolation are not asserted here.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι uκ

open scoped BigOperators

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ} [Fintype ι] [Fintype κ]

/-- A finite pair of Hilbert indices with actual group coefficient vectors. -/
abbrev TracialCoefficientHilbert (G : Type uG) [Group G]
    (ι : Type uι) (κ : Type uκ) [Fintype ι] [Fintype κ] :=
  PiLp 2 (fun _ : ι => MatrixHilbert G κ)

/-- Completeness of the nested finite Hilbert direct sum. -/
instance tracialCoefficientHilbert_completeSpace :
    CompleteSpace (TracialCoefficientHilbert G ι κ) := by
  change CompleteSpace (ι → MatrixHilbert G κ)
  infer_instance

/-- The matrix of actual coefficient vectors, in a genuine Hilbert space. -/
def matrixCoefficientHilbert
    (X : Matrix ι κ (groupVonNeumann G)) :
    TracialCoefficientHilbert G ι κ :=
  (WithLp.equiv 2 (ι → MatrixHilbert G κ)).symm
    (fun i => (WithLp.equiv 2 (κ → GroupHilbert G)).symm
      (fun j => coefficientVector (X i j)))

@[simp] theorem matrixCoefficientHilbert_apply
    (X : Matrix ι κ (groupVonNeumann G)) (i : ι) (j : κ) :
    matrixCoefficientHilbert X i j = coefficientVector (X i j) := rfl

/-- Linearity: coefficients preserve matrix addition and scalar multiplication. -/
def matrixCoefficientHilbertLinear :
    Matrix ι κ (groupVonNeumann G) →ₗ[ℂ] TracialCoefficientHilbert G ι κ where
  toFun := matrixCoefficientHilbert
  map_add' X Y := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact map_add (coefficientVector (G := G)) (X i j) (Y i j)
  map_smul' c X := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact map_smul (coefficientVector (G := G)) c (X i j)

@[simp] theorem matrixCoefficientHilbertLinear_apply
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientHilbertLinear X = matrixCoefficientHilbert X := rfl

@[simp] theorem matrixCoefficientHilbert_add
    (X Y : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientHilbert (X + Y) =
      matrixCoefficientHilbert X + matrixCoefficientHilbert Y :=
  map_add (matrixCoefficientHilbertLinear (G := G) (ι := ι) (κ := κ)) X Y

@[simp] theorem matrixCoefficientHilbert_smul
    (c : ℂ) (X : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientHilbert (c • X) = c • matrixCoefficientHilbert X :=
  map_smul (matrixCoefficientHilbertLinear (G := G) (ι := ι) (κ := κ)) c X

/-- The squared Hilbert norm is exactly the full tracial coefficient energy. -/
theorem matrixCoefficientHilbert_norm_sq
    (X : Matrix ι κ (groupVonNeumann G)) :
    ‖matrixCoefficientHilbert X‖ ^ 2 = matrixCoefficientEnergy X := by
  calc
    ‖matrixCoefficientHilbert X‖ ^ 2 =
        ∑ i : ι, ‖matrixCoefficientHilbert X i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ _
    _ = ∑ i : ι, ∑ j : κ, ‖matrixCoefficientHilbert X i j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact PiLp.norm_sq_eq_of_L2 _ _
    _ = matrixCoefficientEnergy X := by
      simp only [matrixCoefficientHilbert_apply, coefficientVector_apply,
        matrixCoefficientEnergy]

/-- The inner product of coefficient matrices equals the actual matrix trace
pairing, not an abstract formal symbol. -/
theorem matrixCoefficientHilbert_inner [DecidableEq G]
    (X Y : Matrix ι κ (groupVonNeumann G)) :
    @inner ℂ _ _ (matrixCoefficientHilbert X) (matrixCoefficientHilbert Y) =
      matrixTrace (X.conjTranspose * Y) := by
  calc
    @inner ℂ _ _ (matrixCoefficientHilbert X) (matrixCoefficientHilbert Y) =
        ∑ i : ι, ∑ j : κ, @inner ℂ _ _
          ((X i j : GroupOperator G) deltaOne)
          ((Y i j : GroupOperator G) deltaOne) := by
      simp only [PiLp.inner_apply, matrixCoefficientHilbert_apply, coefficientVector_apply]
    _ = matrixTrace (X.conjTranspose * Y) :=
      (matrixTrace_conjTranspose_mul_inner X Y).symm

/-- Faithfulness is inherited from the separating coefficient vector. -/
theorem matrixCoefficientHilbert_injective :
    Function.Injective (matrixCoefficientHilbert (G := G) (ι := ι) (κ := κ)) := by
  intro X Y h
  apply Matrix.ext
  intro i j
  apply coefficientVector_injective
  have hij := congrArg
    (fun Z : TracialCoefficientHilbert G ι κ => Z i j) h
  simpa only [matrixCoefficientHilbert_apply] using hij

section RepresentedSquare

variable [DecidableEq ι]

local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- Coefficient vector of a bounded block operator in the closed C-star range. -/
def representedCoefficientHilbert
    (T : matrixActionRange (G := G) (ι := ι)) :
    TracialCoefficientHilbert G ι ι :=
  matrixCoefficientHilbert (representedMatrix T)

/-- A genuine linear map from the represented algebra into its tracial Hilbert core. -/
def representedCoefficientHilbertLinear :
    matrixActionRange (G := G) (ι := ι) →ₗ[ℂ]
      TracialCoefficientHilbert G ι ι where
  toFun := representedCoefficientHilbert
  map_add' T U := by
    simp only [representedCoefficientHilbert, representedMatrix_add,
      matrixCoefficientHilbert_add]
  map_smul' c T := by
    simp only [representedCoefficientHilbert, representedMatrix_smul,
      matrixCoefficientHilbert_smul, RingHom.id_apply]

@[simp] theorem representedCoefficientHilbertLinear_apply
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedCoefficientHilbertLinear T = representedCoefficientHilbert T := rfl

/-- The represented quadratic trace is a squared concrete Hilbert norm. -/
theorem representedCoefficientHilbert_norm_sq [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedCoefficientHilbert T‖ ^ 2 =
      (representedTrace (star T * T)).re := by
  calc
    ‖representedCoefficientHilbert T‖ ^ 2 =
        matrixCoefficientEnergy (representedMatrix T) :=
      matrixCoefficientHilbert_norm_sq (representedMatrix T)
    _ = (representedTrace (star T * T)).re := by
      rw [representedTrace_star_mul_self, Complex.ofReal_re]

/-- The represented trace-pairing is the Hilbert inner product. -/
theorem representedCoefficientHilbert_inner [DecidableEq G]
    (T U : matrixActionRange (G := G) (ι := ι)) :
    @inner ℂ _ _ (representedCoefficientHilbert T) (representedCoefficientHilbert U) =
      representedTrace (star T * U) := by
  calc
    @inner ℂ _ _ (representedCoefficientHilbert T) (representedCoefficientHilbert U) =
        matrixTrace (star (representedMatrix T) * representedMatrix U) := by
      simpa only [representedCoefficientHilbert, Matrix.star_eq_conjTranspose] using
        matrixCoefficientHilbert_inner (representedMatrix T) (representedMatrix U)
    _ = representedTrace (star T * U) := by
      simp only [representedTrace, representedMatrix_mul, representedMatrix_star]

/-- The tracial Hilbert coefficient map has no kernel. -/
theorem representedCoefficientHilbert_injective :
    Function.Injective (representedCoefficientHilbert (G := G) (ι := ι)) := by
  intro T U h
  apply representedMatrix_injective
  apply matrixCoefficientHilbert_injective
  exact h

/-- The L2 completion is the Hilbert-closed linear range of actual
matrix coefficient vectors, with inherited Hilbert norm and inner product. -/
def representedTracialL2Completion :
    Submodule ℂ (TracialCoefficientHilbert G ι ι) :=
  (LinearMap.range (representedCoefficientHilbertLinear (G := G) (ι := ι))).topologicalClosure

/-- By construction, this completion is a complete metric/Hilbert subspace. -/
theorem representedTracialL2Completion_completeSpace :
    CompleteSpace (representedTracialL2Completion (G := G) (ι := ι)) := by
  unfold representedTracialL2Completion
  infer_instance

/-- Every represented bounded operator lies in the dense tracial core. -/
theorem representedCoefficientHilbert_mem_completion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedCoefficientHilbert T ∈
      representedTracialL2Completion (G := G) (ι := ι) := by
  change representedCoefficientHilbert T ∈
    (LinearMap.range (representedCoefficientHilbertLinear (G := G) (ι := ι))).topologicalClosure
  apply (Submodule.le_topologicalClosure _)
  exact ⟨T, rfl⟩

/-- The bounded represented algebra embeds into its completed tracial L2
Hilbert subspace (injectivity is proved separately below). -/
def representedTracialL2Inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL2Completion (G := G) (ι := ι) :=
  ⟨representedCoefficientHilbert T,
    representedCoefficientHilbert_mem_completion T⟩

theorem representedTracialL2Inclusion_injective :
    Function.Injective (representedTracialL2Inclusion (G := G) (ι := ι)) := by
  intro T U h
  apply representedCoefficientHilbert_injective
  exact congrArg Subtype.val h

/-- The completed-space inclusion carries exactly the trace L2 square norm. -/
theorem representedTracialL2Inclusion_norm_sq [DecidableEq G]
    (T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL2Inclusion T‖ ^ 2 =
      (representedTrace (star T * T)).re :=
  representedCoefficientHilbert_norm_sq T

end RepresentedSquare

end Parcet.GroupTrace
