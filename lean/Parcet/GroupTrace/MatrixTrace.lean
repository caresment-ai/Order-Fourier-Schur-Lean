import Parcet.GroupTrace.TracePlancherel
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators

/-!
# The unnormalized trace on finite matrices over the group algebra

The scalar canonical trace is applied to the ordinary matrix trace. All index
sets are arbitrary finite types, and rectangular Gram products are included.
The Hilbert formulas below use the actual regular operators on complex ell2.
They do not identify a completed noncommutative Lp space or a cb norm.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι uκ

open scoped BigOperators ComplexConjugate

variable {G : Type uG} [Group G]
variable {ι : Type uι} {κ : Type uκ} [Fintype ι] [Fintype κ]

/-- The ordinary, unnormalized finite matrix amplification of the group trace. -/
def matrixTrace (X : Matrix ι ι (groupVonNeumann G)) : ℂ :=
  canonicalTrace (Matrix.trace X)

/-- The amplified trace as a complex linear map. -/
def matrixTraceLinear : Matrix ι ι (groupVonNeumann G) →ₗ[ℂ] ℂ :=
  canonicalTraceLinear.comp (Matrix.traceLinearMap ι ℂ (groupVonNeumann G))

@[simp] theorem matrixTraceLinear_apply (X : Matrix ι ι (groupVonNeumann G)) :
    matrixTraceLinear X = matrixTrace X := rfl

private theorem matrixTrace_aux_sum {α : Type*} (s : Finset α)
    (f : α → groupVonNeumann G) :
    canonicalTrace (∑ a ∈ s, f a) = ∑ a ∈ s, canonicalTrace (f a) :=
  map_sum (canonicalTraceLinear (G := G)) f s

theorem matrixTrace_eq_sum (X : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace X = ∑ i, canonicalTrace (X i i) := by
  exact matrixTrace_aux_sum Finset.univ (fun i => X i i)

@[simp] theorem matrixTrace_zero :
    matrixTrace (0 : Matrix ι ι (groupVonNeumann G)) = 0 :=
  map_zero (matrixTraceLinear (G := G) (ι := ι))

@[simp] theorem matrixTrace_add (X Y : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (X + Y) = matrixTrace X + matrixTrace Y :=
  map_add (matrixTraceLinear (G := G) (ι := ι)) X Y

@[simp] theorem matrixTrace_smul (c : ℂ) (X : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (c • X) = c * matrixTrace X := by
  exact map_smul (matrixTraceLinear (G := G) (ι := ι)) c X

@[simp] theorem matrixTrace_neg (X : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (-X) = -matrixTrace X :=
  map_neg (matrixTraceLinear (G := G) (ι := ι)) X

@[simp] theorem matrixTrace_sub (X Y : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (X - Y) = matrixTrace X - matrixTrace Y :=
  map_sub (matrixTraceLinear (G := G) (ι := ι)) X Y

@[simp] theorem matrixTrace_star (X : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (star X) = conj (matrixTrace X) := by
  simp only [matrixTrace_eq_sum, Matrix.star_apply, canonicalTrace_star, map_sum]

/-- This trace has mass equal to the matrix size, not mass one. -/
@[simp] theorem matrixTrace_one [DecidableEq ι] :
    matrixTrace (1 : Matrix ι ι (groupVonNeumann G)) = (Fintype.card ι : ℂ) := by
  simp [matrixTrace_eq_sum, canonicalTrace]

/-- Traciality also holds across rectangular products. -/
theorem matrixTrace_mul [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) (Y : Matrix κ ι (groupVonNeumann G)) :
    matrixTrace (X * Y) = matrixTrace (Y * X) := by
  simp only [matrixTrace_eq_sum, Matrix.mul_apply, matrixTrace_aux_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact canonicalTrace_mul (X i j) (Y j i)

/-- The trace pairing is the sum of the coefficient-vector Hilbert pairings. -/
theorem matrixTrace_conjTranspose_mul_inner [DecidableEq G]
    (X Y : Matrix ι κ (groupVonNeumann G)) :
    matrixTrace (X.conjTranspose * Y) =
      ∑ i, ∑ j, @inner ℂ _ _ ((X i j : GroupOperator G) deltaOne)
        ((Y i j : GroupOperator G) deltaOne) := by
  simp only [matrixTrace_eq_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixTrace_aux_sum, canonicalTrace_star_mul_inner]
  exact Finset.sum_comm

/-- The square-matrix form of the amplified Hilbert pairing. -/
theorem matrixTrace_star_mul_inner [DecidableEq G]
    (X Y : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (star X * Y) =
      ∑ i, ∑ j, @inner ℂ _ _ ((X i j : GroupOperator G) deltaOne)
        ((Y i j : GroupOperator G) deltaOne) :=
  matrixTrace_conjTranspose_mul_inner X Y

/-- The squared Hilbert size of all coefficient vectors, without normalization. -/
def matrixCoefficientEnergy (X : Matrix ι κ (groupVonNeumann G)) : ℝ :=
  ∑ i, ∑ j, ‖(X i j : GroupOperator G) deltaOne‖ ^ 2

theorem matrixCoefficientEnergy_nonneg (X : Matrix ι κ (groupVonNeumann G)) :
    0 ≤ matrixCoefficientEnergy X := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The positive trace formula for any rectangular matrix of group operators. -/
theorem matrixTrace_conjTranspose_mul_self [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixTrace (X.conjTranspose * X) = (matrixCoefficientEnergy X : ℂ) := by
  rw [matrixTrace_conjTranspose_mul_inner]
  have hv (v : GroupHilbert G) : @inner ℂ _ _ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    · exact inner_self_im (𝕜 := ℂ) v
  simp only [hv, matrixCoefficientEnergy, Complex.ofReal_sum]

theorem matrixTrace_star_mul_self [DecidableEq G]
    (X : Matrix ι ι (groupVonNeumann G)) :
    matrixTrace (star X * X) = (matrixCoefficientEnergy X : ℂ) :=
  matrixTrace_conjTranspose_mul_self X

theorem matrixTrace_conjTranspose_mul_self_re_nonneg [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    0 ≤ (matrixTrace (X.conjTranspose * X)).re := by
  rw [matrixTrace_conjTranspose_mul_self, Complex.ofReal_re]
  exact matrixCoefficientEnergy_nonneg X

@[simp] theorem matrixTrace_conjTranspose_mul_self_im [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    (matrixTrace (X.conjTranspose * X)).im = 0 := by
  rw [matrixTrace_conjTranspose_mul_self, Complex.ofReal_im]

/-- Zero coefficient energy forces every entry to vanish, by the scalar separating vector. -/
theorem matrixCoefficientEnergy_eq_zero_iff [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientEnergy X = 0 ↔ X = 0 := by
  constructor
  · intro hX
    have hrow : ∀ i, ∑ j, ‖(X i j : GroupOperator G) deltaOne‖ ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp hX i (Finset.mem_univ i)
    apply Matrix.ext
    intro i j
    have hij : ‖(X i j : GroupOperator G) deltaOne‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        (hrow i) j (Finset.mem_univ j)
    apply groupVN_separating (X i j)
    rw [← deltaOne_eq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp [matrixCoefficientEnergy]

/-- Faithfulness of the rectangular Gram trace, including empty index types. -/
theorem matrixTrace_conjTranspose_mul_self_eq_zero_iff [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixTrace (X.conjTranspose * X) = 0 ↔ X = 0 := by
  rw [matrixTrace_conjTranspose_mul_self, Complex.ofReal_eq_zero,
    matrixCoefficientEnergy_eq_zero_iff]

/-- Faithfulness of the unnormalized finite matrix trace. -/
theorem matrixTrace_faithful [DecidableEq G]
    (X : Matrix ι ι (groupVonNeumann G)) (hX : matrixTrace (star X * X) = 0) : X = 0 :=
  (matrixTrace_conjTranspose_mul_self_eq_zero_iff X).mp hX

/-- Plancherel before exchanging the finite matrix sums and the group sum. -/
theorem matrixCoefficientEnergy_eq_sum_tsum (X : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientEnergy X =
      ∑ i, ∑ j, ∑' g : G, ‖fourierCoefficient (X i j) g‖ ^ 2 := by
  simp only [matrixCoefficientEnergy, ← coefficientVector_apply, coefficientVector_norm_sq]

/-- The actual matrix-valued coefficients of a finite matrix of group operators. -/
def matrixFourierCoefficient (X : Matrix ι κ (groupVonNeumann G)) (g : G) :
    Matrix ι κ ℂ := fun i j => fourierCoefficient (X i j) g

/-- The sum of the squared matrix coefficient entries is summable over the group. -/
theorem summable_matrixFourierCoefficient_energy (X : Matrix ι κ (groupVonNeumann G)) :
    Summable (fun g : G => ∑ i, ∑ j, ‖matrixFourierCoefficient X g i j‖ ^ 2) := by
  exact summable_sum (fun i _ => summable_sum (fun j _ =>
    summable_fourierCoefficient_norm_sq (X i j)))

/-- Finite matrix sums may be exchanged with the convergent group sum. -/
theorem matrixCoefficientEnergy_eq_tsum (X : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientEnergy X =
      ∑' g : G, ∑ i, ∑ j, ‖matrixFourierCoefficient X g i j‖ ^ 2 := by
  calc
    matrixCoefficientEnergy X =
        ∑ i, ∑ j, ∑' g : G, ‖fourierCoefficient (X i j) g‖ ^ 2 :=
      matrixCoefficientEnergy_eq_sum_tsum X
    _ = ∑ i, ∑' g : G, ∑ j, ‖fourierCoefficient (X i j) g‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Summable.tsum_finsetSum (fun j _ =>
        summable_fourierCoefficient_norm_sq (X i j))).symm
    _ = ∑' g : G, ∑ i, ∑ j, ‖matrixFourierCoefficient X g i j‖ ^ 2 := by
      exact (Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ =>
        summable_fourierCoefficient_norm_sq (X i j)))).symm

/-- Amplified Plancherel for the concrete regular representation and ordinary matrix trace. -/
theorem matrixTrace_conjTranspose_mul_self_re_eq_tsum [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    (matrixTrace (X.conjTranspose * X)).re =
      ∑' g : G, ∑ i, ∑ j, ‖matrixFourierCoefficient X g i j‖ ^ 2 := by
  rw [matrixTrace_conjTranspose_mul_self, Complex.ofReal_re,
    matrixCoefficientEnergy_eq_tsum]

/-- The fourth tracial moment of a rectangular matrix of bounded group operators. -/
def matrixTracialFourthMoment (X : Matrix ι κ (groupVonNeumann G)) : ℝ :=
  (matrixTrace ((X * X.conjTranspose) * (X * X.conjTranspose))).re

/-- The fourth moment is the coefficient-vector energy of the actual matrix Gram operator. -/
theorem matrixTracialFourthMoment_eq_energy [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixTracialFourthMoment X = matrixCoefficientEnergy (X * X.conjTranspose) := by
  simpa only [matrixTracialFourthMoment, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.ofReal_re] using
    congrArg Complex.re (matrixTrace_conjTranspose_mul_self (X * X.conjTranspose))

/-- Matrix fourth-moment Plancherel, with the group sum justified by summability. -/
theorem matrixTracialFourthMoment_eq_tsum [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) :
    matrixTracialFourthMoment X =
      ∑' g : G, ∑ i, ∑ j,
        ‖matrixFourierCoefficient (X * X.conjTranspose) g i j‖ ^ 2 := by
  rw [matrixTracialFourthMoment_eq_energy, matrixCoefficientEnergy_eq_tsum]

theorem matrixTracialFourthMoment_nonneg [DecidableEq G]
    (X : Matrix ι κ (groupVonNeumann G)) : 0 ≤ matrixTracialFourthMoment X := by
  rw [matrixTracialFourthMoment_eq_energy]
  exact matrixCoefficientEnergy_nonneg _

end Parcet.GroupTrace
