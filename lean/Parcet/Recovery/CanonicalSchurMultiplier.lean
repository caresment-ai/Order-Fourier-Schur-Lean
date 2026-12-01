import Parcet.Recovery.CanonicalSchurFiniteEmbedding
import Parcet.Recovery.OperatorSchattenFourSchur
import Parcet.Recovery.LocalSchurSandwichEquality

/-!
# Actual Schur action and its canonical completely bounded norm

The matrix-level action is the literal coefficient multiplier on the full
global canonical matrix space.  Finite coordinate embeddings and marginal
factorization prove both operator-norm inequalities at every level.  Taking
the supremum therefore identifies the independently defined canonical cb
norm with the existing amplified norm of actual Schatten operators.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.GroupTrace

variable {I A G : Type*} [Group G] [Fintype A]

theorem operatorSchattenFourSchur_matrixEmbedding (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (X : Matrix A A ℂ) :
    operatorSchattenFourSchur w a hne (operatorSchattenFourMatrixEmbedding e X) =
      operatorSchattenFourMatrixEmbedding e (finiteSectionSchur (fun i => w (e i)) a X) := by
  change operatorSchattenFourSchur w a hne
    (kernelSchattenFourOperatorLinearIsometryEquiv
      (kernelSchattenFourInclusion (finiteKernelFromMatrix e X))) = _
  rw [operatorSchattenFourSchur_intertwining, kernelSchur_fromMatrix]
  rfl

omit [Fintype A] in
theorem operatorSchattenFourSchur_finiteMatrix (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (T : OperatorSchattenFour I) :
    operatorSchattenFourFiniteMatrix e (operatorSchattenFourSchur w a hne T) =
      finiteSectionSchur (fun i => w (e i)) a (operatorSchattenFourFiniteMatrix e T) := by
  ext i j
  exact operatorSchattenFourSchur_coefficient w a hne T (e i) (e j)

theorem finiteSectionSchur_bound_by_operatorNorm (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (X : Matrix A A ℂ) :
    schattenFour (finiteSectionSchur (fun i => w (e i)) a X) ≤
      ‖operatorSchattenFourSchur w a hne‖ * schattenFour X := by
  have h := (operatorSchattenFourSchur w a hne).le_opNorm (operatorSchattenFourMatrixEmbedding e X)
  rwa [operatorSchattenFourSchur_matrixEmbedding, operatorSchattenFourMatrixEmbedding_norm,
    operatorSchattenFourMatrixEmbedding_norm] at h

omit [Fintype A] in
theorem canonicalSchurMatrixNorm_map_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ)
    (T : OperatorSchattenFour (I × Fin n)) :
    canonicalSchurMatrixNorm n
        (operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne T) ≤
      ‖operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne‖ *
        canonicalSchurMatrixNorm n T := by
  classical
  apply canonicalSchurMatrixNorm_le
  intro s
  rw [canonicalSchurCalderonCorner_norm, operatorSchattenFourSchur_finiteMatrix]
  have hbound := finiteSectionSchur_sandwich_bound (fun i : s => w i.val) a
    ‖operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne‖ (norm_nonneg _)
    (fun X => finiteSectionSchur_bound_by_operatorNorm (canonicalSchurCornerEmbedding s n)
      (fun u : I × Fin n => w u.1) a hne X)
    (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T)
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (by simpa only [canonicalSchurCalderonCorner_norm] using canonicalSchurCalderonCorner_le n s T)
    (norm_nonneg _))

omit [Fintype A] in
def canonicalSchurLinear (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ) :
    CanonicalSchurMatrixSpace I n →ₗ[ℂ] CanonicalSchurMatrixSpace I n :=
  (canonicalSchurMatrixSpaceLinearEquiv (I := I) n).symm.toLinearMap.comp
    ((operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne).toLinearMap.comp
      (canonicalSchurMatrixSpaceLinearEquiv (I := I) n).toLinearMap)

omit [Fintype A] in
/-- The actual matrix-level Schur map on the entire canonical global space. -/
def canonicalSchurAmplification (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ) :
    CanonicalSchurMatrixSpace I n →L[ℂ] CanonicalSchurMatrixSpace I n :=
  (canonicalSchurLinear w a hne n).mkContinuous
    ‖operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne‖
    (fun T => canonicalSchurMatrixNorm_map_le w a hne n
      (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T))

omit [Fintype A] in
theorem canonicalSchurAmplification_operator (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ)
    (T : CanonicalSchurMatrixSpace I n) :
    canonicalSchurMatrixSpaceLinearEquiv (I := I) n (canonicalSchurAmplification w a hne n T) =
      operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne
        (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T) := rfl

omit [Fintype A] in
theorem canonicalSchurAmplification_coefficient (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ)
    (T : CanonicalSchurMatrixSpace I n) (i j : I × Fin n) :
    kernelOperatorCoefficient i j (operatorSchattenFourCarrierEquiv
        (canonicalSchurMatrixSpaceLinearEquiv (I := I) n
          (canonicalSchurAmplification w a hne n T))).val =
      a (w i.1 * (w j.1)⁻¹) * kernelOperatorCoefficient i j
        (operatorSchattenFourCarrierEquiv
          (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T)).val := by
  rw [canonicalSchurAmplification_operator]
  exact operatorSchattenFourSchur_coefficient _ a hne _ i j

omit [Fintype A] in
theorem canonicalSchurAmplification_opNorm_le (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ) :
    ‖canonicalSchurAmplification w a hne n‖ ≤
      ‖operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  exact canonicalSchurMatrixNorm_map_le w a hne n
    (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T)

theorem finiteSectionSchur_sandwich_bound_by_canonical (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    schattenFourSandwichNorm (finiteSectionSchur (fun u : A × Fin n => w (e u.1)) a X) ≤
      ‖canonicalSchurAmplification w a hne n‖ * schattenFourSandwichNorm X := by
  let T := operatorSchattenFourMatrixEmbedding (e.prodMap (Function.Embedding.refl (Fin n))) X
  have h := (canonicalSchurAmplification w a hne n).le_opNorm
    ((canonicalSchurMatrixSpaceLinearEquiv (I := I) n).symm T)
  change canonicalSchurMatrixNorm n
      (operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne T) ≤
    ‖canonicalSchurAmplification w a hne n‖ * canonicalSchurMatrixNorm n T at h
  dsimp only [T] at h
  rwa [operatorSchattenFourSchur_matrixEmbedding,
    canonicalSchurMatrixNorm_embedding, canonicalSchurMatrixNorm_embedding] at h

theorem finiteSectionSchur_four_bound_by_canonical (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    schattenFour (finiteSectionSchur (fun u : A × Fin n => w (e u.1)) a X) ≤
      ‖canonicalSchurAmplification w a hne n‖ * schattenFour X := by
  apply schattenFour_naturalMap_bound_of_sandwich
    (finiteSectionSchur (fun u : A × Fin n => w (e u.1)) a)
    ‖canonicalSchurAmplification w a hne n‖ (norm_nonneg _)
  · intro L R Y
    exact finiteSectionSchur_scalarBlockSandwich (fun i => w (e i)) a L R Y
  · exact finiteSectionSchur_sandwich_bound_by_canonical e w a hne n

omit [Group G] [Fintype A] in
theorem operatorSchattenFour_norm_le_of_base_corners (n : ℕ)
    (T : OperatorSchattenFour (I × Fin n)) (D : ℝ)
    (hD : ∀ s : Finset I,
      schattenFour (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T) ≤ D) :
    ‖T‖ ≤ D := by
  classical
  apply operatorSchattenFourNorm_le
  intro t
  let s : Finset I := t.image Prod.fst
  let e : t ↪ s × Fin n :=
    { toFun := fun u => (⟨u.val.1, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩, u.val.2)
      inj' := by
        intro u v h
        apply Subtype.ext
        exact Prod.ext (congrArg (fun z : s × Fin n => z.1.val) h)
          (congrArg (fun z : s × Fin n => z.2) h) }
  have hc : kernelOperatorMatrix t (operatorSchattenFourCarrierEquiv T).val =
      (operatorSchattenFourFiniteMatrix (canonicalSchurCornerEmbedding s n) T).submatrix e e := rfl
  rw [hc]
  exact (schattenFour_submatrix_le e e _).trans (hD s)

omit [Fintype A] in
theorem operatorSchattenFourSchur_opNorm_le_canonical (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ) :
    ‖operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne‖ ≤
      ‖canonicalSchurAmplification w a hne n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  apply operatorSchattenFour_norm_le_of_base_corners n
  intro s
  rw [operatorSchattenFourSchur_finiteMatrix]
  exact (finiteSectionSchur_four_bound_by_canonical
    (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) w a hne n _).trans
      (mul_le_mul_of_nonneg_left (operatorSchattenFourFiniteMatrix_norm_le _ T) (norm_nonneg _))

omit [Fintype A] in
/-- The two operator norms agree at every size, although their vector norms differ. -/
theorem canonicalSchurAmplification_opNorm_eq (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurUpperBounds a).Nonempty) (n : ℕ) :
    ‖canonicalSchurAmplification w a hne n‖ =
      ‖operatorSchattenFourSchur (fun u : I × Fin n => w u.1) a hne‖ :=
  le_antisymm (canonicalSchurAmplification_opNorm_le w a hne n)
    (operatorSchattenFourSchur_opNorm_le_canonical w a hne n)

omit [Fintype A] in
/-- Supremum of norms of actual actions on the complete canonical matrix spaces. -/
def canonicalSchurCbNorm (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty) : ℝ :=
  sSup (Set.range (fun n : ℕ => ‖canonicalSchurAmplification (id : G → G) a hne n‖))

omit [Fintype A] in
theorem canonicalSchurCbNorm_eq_operatorSchattenFourSchurAmplifiedNorm
    (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty) :
    canonicalSchurCbNorm a hne = operatorSchattenFourSchurAmplifiedNorm a hne := by
  unfold canonicalSchurCbNorm operatorSchattenFourSchurAmplifiedNorm
  simp only [canonicalSchurAmplification_opNorm_eq, operatorSchattenFourSchurAmplification, id_eq]

omit [Fintype A] in
theorem canonicalSchurCbNorm_eq_finiteSchurTestNorm
    (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty) :
    canonicalSchurCbNorm a hne = finiteSchurTestNorm a := by
  rw [canonicalSchurCbNorm_eq_operatorSchattenFourSchurAmplifiedNorm,
    operatorSchattenFourSchurAmplifiedNorm_eq_finiteSchurTestNorm]

end Parcet.Recovery
