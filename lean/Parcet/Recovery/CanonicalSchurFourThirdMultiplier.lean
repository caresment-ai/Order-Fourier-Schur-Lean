import Parcet.Recovery.CanonicalSchurFourThirdFiniteEmbedding
import Parcet.Recovery.OperatorSchattenFourThirdSchur
import Parcet.Recovery.FiniteFullDualMatrixSchur

/-!
# Literal global Schur action on the full canonical q matrix spaces

The action is the actual coefficient multiplier on all Schatten
four-thirds operators, continuous for the supremum of independently
constructed finite dual matrix norms. Finite corners embed isometrically.
The proved estimate compares its canonical operator norm to the ordinary
Schatten operator norm. The reverse cb comparison is not asserted here.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.GroupTrace

attribute [local instance] Classical.propDecidable

variable {I A G : Type*} [Group G] [Fintype A]

theorem operatorSchattenFourThirdSchur_matrixEmbedding (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (X : Matrix A A ℂ) :
    operatorSchattenFourThirdSchur w a hne (operatorSchattenFourThirdMatrixEmbedding e X) =
      operatorSchattenFourThirdMatrixEmbedding e (finiteSectionSchur (fun i => w (e i)) a X) := by
  change operatorSchattenFourThirdSchur w a hne
    (kernelSchattenFourThirdOperatorLinearIsometryEquiv
      (kernelSchattenFourThirdInclusion (finiteKernelFromMatrix e X))) = _
  rw [operatorSchattenFourThirdSchur_intertwining, kernelFourThirdSchur_fromMatrix]
  rfl

omit [Fintype A] in
theorem operatorSchattenFourThirdSchur_finiteMatrix (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (T : OperatorSchattenFourThird I) :
    operatorSchattenFourThirdFiniteMatrix e (operatorSchattenFourThirdSchur w a hne T) =
      finiteSectionSchur (fun i => w (e i)) a (operatorSchattenFourThirdFiniteMatrix e T) := by
  ext i j
  exact operatorSchattenFourThirdSchur_coefficient w a hne T (e i) (e j)

theorem finiteSectionSchurFourThird_bound_by_operatorNorm [DecidableEq A] (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (X : Matrix A A ℂ) :
    schattenFourThird (finiteSectionSchur (fun i => w (e i)) a X) ≤
      ‖operatorSchattenFourThirdSchur w a hne‖ * schattenFourThird X := by
  have h := (operatorSchattenFourThirdSchur w a hne).le_opNorm (operatorSchattenFourThirdMatrixEmbedding e X)
  rwa [operatorSchattenFourThirdSchur_matrixEmbedding, operatorSchattenFourThirdMatrixEmbedding_norm,
    operatorSchattenFourThirdMatrixEmbedding_norm] at h

omit [Fintype A] in
theorem canonicalSchurFourThirdMatrixNorm_map_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ)
    (T : OperatorSchattenFourThird (I × Fin n)) :
    canonicalSchurFourThirdMatrixNorm n
        (operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne T) ≤
      ‖operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne‖ *
        canonicalSchurFourThirdMatrixNorm n T := by
  classical
  apply canonicalSchurFourThirdMatrixNorm_le
  intro s
  rw [canonicalSchurFourThirdDualCorner_norm, operatorSchattenFourThirdSchur_finiteMatrix]
  have hlocal : ‖localSchurFourThirdAmplification (fun i : s => w i.val) a (Fin n)‖ ≤
      ‖operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro X
    rw [schattenFourThirdSpace_norm_formula, schattenFourThirdSpace_norm_formula]
    exact finiteSectionSchurFourThird_bound_by_operatorNorm (canonicalSchurCornerEmbedding s n)
      (fun u : I × Fin n => w u.1) a hne (schattenFourThirdSpaceLinearEquiv X)
  have hbound := (finiteSectionSchur_fourThirdSandwich_bound (fun i : s => w i.val) a
    (operatorSchattenFourThirdFiniteMatrix (canonicalSchurCornerEmbedding s n) T)).trans
      (mul_le_mul_of_nonneg_right hlocal (finiteFourThirdSandwichNorm_nonneg _))
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (by simpa only [canonicalSchurFourThirdDualCorner_norm] using canonicalSchurFourThirdDualCorner_le n s T)
    (norm_nonneg _))

omit [Fintype A] in
def canonicalSchurFourThirdLinear (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    CanonicalSchurFourThirdMatrixSpace I n →ₗ[ℂ] CanonicalSchurFourThirdMatrixSpace I n :=
  (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).symm.toLinearMap.comp
    ((operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne).toLinearMap.comp
      (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).toLinearMap)

omit [Fintype A] in
/-- The actual matrix-level Schur map on the entire canonical global space. -/
def canonicalSchurFourThirdAmplification (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    CanonicalSchurFourThirdMatrixSpace I n →L[ℂ] CanonicalSchurFourThirdMatrixSpace I n :=
  (canonicalSchurFourThirdLinear w a hne n).mkContinuous
    ‖operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne‖
    (fun T => canonicalSchurFourThirdMatrixNorm_map_le w a hne n
      (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T))

omit [Fintype A] in
theorem canonicalSchurFourThirdAmplification_operator (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ)
    (T : CanonicalSchurFourThirdMatrixSpace I n) :
    canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n (canonicalSchurFourThirdAmplification w a hne n T) =
      operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne
        (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T) := rfl

omit [Fintype A] in
theorem canonicalSchurFourThirdAmplification_coefficient (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ)
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : I × Fin n) :
    kernelOperatorCoefficient i j (operatorSchattenFourThirdCarrierEquiv
        (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n
          (canonicalSchurFourThirdAmplification w a hne n T))).val =
      a (w i.1 * (w j.1)⁻¹) * kernelOperatorCoefficient i j
        (operatorSchattenFourThirdCarrierEquiv
          (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T)).val := by
  rw [canonicalSchurFourThirdAmplification_operator]
  exact operatorSchattenFourThirdSchur_coefficient _ a hne _ i j

omit [Fintype A] in
theorem canonicalSchurFourThirdAmplification_opNorm_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    ‖canonicalSchurFourThirdAmplification w a hne n‖ ≤
      ‖operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  exact canonicalSchurFourThirdMatrixNorm_map_le w a hne n
    (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T)

theorem finiteSectionSchur_fourThirdSandwich_bound_by_canonical (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    finiteFourThirdSandwichNorm (finiteSectionSchur (fun u : A × Fin n => w (e u.1)) a X) ≤
      ‖canonicalSchurFourThirdAmplification w a hne n‖ * finiteFourThirdSandwichNorm X := by
  let T := operatorSchattenFourThirdMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n))) X
  have h := (canonicalSchurFourThirdAmplification w a hne n).le_opNorm
    ((canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n).symm T)
  change canonicalSchurFourThirdMatrixNorm n
      (operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne T) ≤
    ‖canonicalSchurFourThirdAmplification w a hne n‖ * canonicalSchurFourThirdMatrixNorm n T at h
  dsimp only [T] at h
  rwa [operatorSchattenFourThirdSchur_matrixEmbedding,
    canonicalSchurFourThirdMatrixNorm_embedding, canonicalSchurFourThirdMatrixNorm_embedding] at h

omit [Fintype A] in
/-- The actual cb supremum on the complete q matrix spaces. -/
def canonicalSchurFourThirdCbNorm (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) : ℝ :=
  sSup (Set.range (fun n : ℕ =>
    ‖canonicalSchurFourThirdAmplification (id : G → G) a hne n‖))

omit [Fintype A] in
theorem canonicalSchurFourThirdAmplification_opNorm_le_finiteTestNorm
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    ‖canonicalSchurFourThirdAmplification w a hne n‖ ≤ finiteSchurFourThirdTestNorm a := by
  apply (canonicalSchurFourThirdAmplification_opNorm_le w a hne n).trans
  rw [operatorSchattenFourThirdSchur_opNorm_eq]
  exact kernelFourThirdSchur_opNorm_le _ a hne

omit [Fintype A] in
theorem canonicalSchurFourThirdCbValues_bddAbove
    (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    BddAbove (Set.range (fun n : ℕ =>
      ‖canonicalSchurFourThirdAmplification (id : G → G) a hne n‖)) := by
  refine ⟨finiteSchurFourThirdTestNorm a, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact canonicalSchurFourThirdAmplification_opNorm_le_finiteTestNorm _ a hne n

omit [Fintype A] in
theorem canonicalSchurFourThirdCbNorm_nonneg
    (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    0 ≤ canonicalSchurFourThirdCbNorm a hne :=
  (norm_nonneg _).trans (le_csSup (canonicalSchurFourThirdCbValues_bddAbove a hne)
    (Set.mem_range_self 0))

omit [Fintype A] in
theorem canonicalSchurFourThirdCbNorm_le_finiteTestNorm
    (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    canonicalSchurFourThirdCbNorm a hne ≤ finiteSchurFourThirdTestNorm a := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact canonicalSchurFourThirdAmplification_opNorm_le_finiteTestNorm _ a hne n

end Parcet.Recovery
