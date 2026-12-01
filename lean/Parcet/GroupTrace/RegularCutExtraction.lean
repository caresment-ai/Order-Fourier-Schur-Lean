import Parcet.GroupTrace.MatrixTrace
import Parcet.GroupTrace.AmplifiedCompression
import Parcet.Recovery.WordCutHilbert
import Parcet.Recovery.WordCutMask

/-!
# Word-cut extraction from concrete bounded group operators

The coefficients are those of the actual regular representation. The Hilbert
endpoint uses the entire coefficient energy and the unnormalized matrix trace;
the operator endpoint comes from actual Hilbert compression followed by the
word-cut mask. No support hypothesis is imposed on the input operator.
Completed tracial Lp spaces and their canonical cb norms are not identified.
-/

noncomputable section

namespace Parcet.GroupTrace

open scoped BigOperators
open Parcet.Recovery

variable {α ι κ : Type*} [DecidableEq α]

/-- The cut matrix of the actual Fourier coefficients of a bounded matrix. -/
def freeRegularCut (N : ℕ) (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    Matrix (FreeWordBall α N × ι) (FreeWordBall α N × κ) ℂ :=
  wordGramCutMatrix (fun g : FreeGroup α => g.toWord.length ≤ N)
    WordCutNoCancellation (matrixFourierCoefficient X)

theorem freeRegularCut_apply (N : ℕ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α)))
    (u : FreeWordBall α N × ι) (t : FreeWordBall α N × κ) :
    freeRegularCut N X u t =
      if WordCutNoCancellation u.1.val t.1.val then
        fourierCoefficient (X u.2 t.2) (u.1.val * t.1.val⁻¹) else 0 := by
  classical
  by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
    simp [freeRegularCut, wordGramCutMatrix, wordGramCutBlock,
      matrixFourierCoefficient, h]

/-- Extraction is algebraically linear on bounded operator matrices. -/
def freeRegularCutLinear (N : ℕ) :
    Matrix ι κ (groupVonNeumann (FreeGroup α)) →ₗ[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × κ) ℂ where
  toFun := freeRegularCut N
  map_add' X Y := by
    classical
    apply Matrix.ext
    intro u t
    by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
      simp [freeRegularCut_apply, h]
  map_smul' c X := by
    classical
    apply Matrix.ext
    intro u t
    by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
      simp [freeRegularCut_apply, h]

@[simp] theorem freeRegularCutLinear_apply (N : ℕ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    freeRegularCutLinear N X = freeRegularCut N X := rfl

@[simp] theorem freeRegularCut_zero (N : ℕ) :
    freeRegularCut N (0 : Matrix ι κ (groupVonNeumann (FreeGroup α))) = 0 :=
  map_zero (freeRegularCutLinear N)

@[simp] theorem freeRegularCut_add (N : ℕ)
    (X Y : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    freeRegularCut N (X + Y) = freeRegularCut N X + freeRegularCut N Y :=
  map_add (freeRegularCutLinear N) X Y

@[simp] theorem freeRegularCut_smul (N : ℕ) (c : ℂ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    freeRegularCut N (c • X) = c • freeRegularCut N X :=
  map_smul (freeRegularCutLinear N) c X

variable [Fintype ι] [Fintype κ]

/-- The previously defined coefficient energy is the full Frobenius energy. -/
theorem matrixCoefficientEnergy_eq_tsum_frobeniusSq
    {G : Type*} [Group G] (X : Matrix ι κ (groupVonNeumann G)) :
    matrixCoefficientEnergy X = ∑' g, frobeniusSq (matrixFourierCoefficient X g) := by
  simpa only [frobeniusSq, Complex.sq_norm] using matrixCoefficientEnergy_eq_tsum X

theorem summable_matrixFourierCoefficient_frobeniusSq
    {G : Type*} [Group G] (X : Matrix ι κ (groupVonNeumann G)) :
    Summable (fun g => frobeniusSq (matrixFourierCoefficient X g)) := by
  simpa only [frobeniusSq, Complex.sq_norm] using
    summable_matrixFourierCoefficient_energy X

variable [Fintype α]

/-- Exact cut multiplicities for the coefficients of the concrete operator. -/
theorem freeRegularCut_hilbert_energy_eq_multiplicity (N : ℕ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    frobeniusSq (freeRegularCut N X) =
      ∑ z : FreeWordBall α (2 * N),
        (wordCutMultiplicity N z.val.toWord.length : ℝ) *
          frobeniusSq (matrixFourierCoefficient X z.val) :=
  freeWordCut_hilbert_energy_eq_multiplicity N (matrixFourierCoefficient X)

/-- The bounded-algebra Hilbert endpoint, using all Fourier coefficients. -/
theorem freeRegularCut_hilbert_energy_bound (N : ℕ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    frobeniusSq (freeRegularCut N X) ≤
      ((N + 1 : ℕ) : ℝ) * matrixCoefficientEnergy X := by
  rw [matrixCoefficientEnergy_eq_tsum_frobeniusSq]
  exact freeWordCut_hilbert_tsum_bound N (matrixFourierCoefficient X)
    (summable_matrixFourierCoefficient_frobeniusSq X)

/-- The same endpoint with the actual unnormalized tracial quadratic form. -/
theorem freeRegularCut_hilbert_trace_bound (N : ℕ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    frobeniusSq (freeRegularCut N X) ≤
      ((N + 1 : ℕ) : ℝ) * (matrixTrace (X.conjTranspose * X)).re := by
  rw [matrixTrace_conjTranspose_mul_self, Complex.ofReal_re]
  exact freeRegularCut_hilbert_energy_bound N X

section FrobeniusNorm

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

private theorem extraction_frobeniusSq_eq_norm_sq (A : Matrix ι κ ℂ) :
    frobeniusSq A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Complex.sq_norm]
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (frobeniusSq_nonneg A)).symm

/-- The finite Schatten-2 output is controlled by the bounded tracial quadratic form.
This statement does not require a completed noncommutative L2 space. -/
theorem freeRegularCut_frobenius_norm_bound (N : ℕ)
    (X : Matrix ι κ (groupVonNeumann (FreeGroup α))) :
    ‖freeRegularCut N X‖ ≤
      Real.sqrt ((N + 1 : ℕ) : ℝ) *
        Real.sqrt (matrixTrace (X.conjTranspose * X)).re := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (matrixTrace_conjTranspose_mul_self_re_nonneg X),
    ← extraction_frobeniusSq_eq_norm_sq]
  exact freeRegularCut_hilbert_trace_bound N X

end FrobeniusNorm

section OperatorNorm

open scoped Matrix.L2OpNorm

attribute [local instance] Classical.propDecidable

/-- Compression followed by the word-cut mask, on all bounded block operators. -/
def freeOperatorCut (N : ℕ) (T : MatrixOperator (FreeGroup α) ι) :
    Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ := by
  classical
  exact freeWordCutMask (fun u : FreeWordBall α N × ι => u.1.val)
    (finiteAmplifiedCompressionMatrix
      (fun g : FreeWordBall α N => g.val) Subtype.val_injective T)

theorem freeOperatorCut_apply (N : ℕ) (T : MatrixOperator (FreeGroup α) ι)
    (u t : FreeWordBall α N × ι) :
    freeOperatorCut N T u t =
      if WordCutNoCancellation u.1.val t.1.val then
        (T (matrixHilbertSingle t.2 (lp.single 2 t.1.val (1 : ℂ)))) u.2 u.1.val
      else 0 := by
  rcases u with ⟨a, i⟩
  rcases t with ⟨b, j⟩
  rw [freeOperatorCut, freeWordCutMask_apply, finiteAmplifiedCompressionMatrix_apply]
  by_cases h : WordCutNoCancellation a.val b.val
  · simp only [h, if_pos]
    apply congrArg (fun ξ : GroupHilbert (FreeGroup α) =>
      (T (matrixHilbertSingle j ξ)) i a.val)
    exact congrArg (fun d : DecidableEq (FreeGroup α) =>
      @lp.single (FreeGroup α) (fun _ => ℂ) (fun _ => inferInstance) d 2 b.val (1 : ℂ))
      (Subsingleton.elim _ _)
  · simp only [h, if_false]

def freeOperatorCutLinear (N : ℕ) :
    MatrixOperator (FreeGroup α) ι →ₗ[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ where
  toFun := freeOperatorCut N
  map_add' T U := by
    classical
    apply Matrix.ext
    intro u t
    by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
      simp [freeOperatorCut_apply, h]
  map_smul' c T := by
    classical
    apply Matrix.ext
    intro u t
    by_cases h : WordCutNoCancellation u.1.val t.1.val <;>
      simp [freeOperatorCut_apply, h]

/-- The operator endpoint is uniform in the finite matrix index and in the radius. -/
theorem freeOperatorCut_norm_bound (N : ℕ) (T : MatrixOperator (FreeGroup α) ι) :
    ‖freeOperatorCut N T‖ ≤ 2 * ‖T‖ := by
  classical
  calc
    ‖freeOperatorCut N T‖ ≤ 2 * ‖finiteAmplifiedCompressionMatrix
        (fun g : FreeWordBall α N => g.val) Subtype.val_injective T‖ :=
      freeWordCutMask_opNorm_le (fun u : FreeWordBall α N × ι => u.1.val) _
    _ ≤ 2 * ‖T‖ := mul_le_mul_of_nonneg_left
      (norm_finiteAmplifiedCompressionMatrix_le _ _ T) (by norm_num)

/-- A continuous linear cut map between actual operator-normed spaces. -/
def freeOperatorCutMap (N : ℕ) :
    MatrixOperator (FreeGroup α) ι →L[ℂ]
      Matrix (FreeWordBall α N × ι) (FreeWordBall α N × ι) ℂ :=
  (freeOperatorCutLinear (α := α) (ι := ι) N).mkContinuous 2
    (fun T => freeOperatorCut_norm_bound N T)

@[simp] theorem freeOperatorCutMap_apply (N : ℕ) (T : MatrixOperator (FreeGroup α) ι) :
    freeOperatorCutMap N T = freeOperatorCut N T := rfl

theorem freeOperatorCutMap_norm_le (N : ℕ) :
    ‖freeOperatorCutMap (α := α) (ι := ι) N‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact freeOperatorCut_norm_bound N

/-- The same cut map has both the tracial Hilbert endpoint and the operator endpoint. -/
theorem freeRegularCut_eq_freeOperatorCut (N : ℕ)
    (X : Matrix ι ι (groupVonNeumann (FreeGroup α))) :
    freeRegularCut N X = freeOperatorCut N (matrixAction X) := by
  classical
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  simp only [freeRegularCut_apply, freeOperatorCut, freeWordCutMask_apply,
    finiteAmplifiedCompressionMatrix_fourierCoefficient]

@[simp] theorem freeOperatorCutMap_matrixAction (N : ℕ)
    (X : Matrix ι ι (groupVonNeumann (FreeGroup α))) :
    freeOperatorCutMap N (matrixAction X) = freeRegularCut N X :=
  (freeRegularCut_eq_freeOperatorCut N X).symm

/-- The concrete regular matrix representation supplies the norm on the input.
No default norm on the algebraic Matrix type is substituted for this norm. -/
theorem freeRegularCut_opNorm_bound (N : ℕ)
    (X : Matrix ι ι (groupVonNeumann (FreeGroup α))) :
    ‖freeRegularCut N X‖ ≤ 2 * ‖matrixAction X‖ := by
  rw [freeRegularCut_eq_freeOperatorCut]
  exact freeOperatorCut_norm_bound N (matrixAction X)

end OperatorNorm

end Parcet.GroupTrace
