import Parcet.Recovery.KernelSchattenFourBlockCoordinates
import Parcet.Recovery.CanonicalSchurMultiplier

/-!
# Canonical global matrix coordinates over the same scalar space

These maps are continuous linear equivalences. Their target product norm
is used only for the topology: the canonical matrix norm remains the
independently defined finite-corner norm on the source.
-/

noncomputable section
namespace Parcet.Recovery
open Parcet.GroupTrace
variable {I : Type*} {n : ℕ}

noncomputable def canonicalSchurMatrixCoordinatesEquiv (n : ℕ) :
    CanonicalSchurMatrixSpace I n ≃L[ℂ]
      Matrix (Fin n) (Fin n) (OperatorSchattenFour I) :=
  (canonicalSchurMatrixSpaceEquiv (I := I) n).trans
    (operatorSchattenFourMatrixCoordinatesEquiv n)

theorem canonicalSchurMatrixCoordinatesEquiv_apply
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) :
    canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j =
      operatorSchattenFourMatrixCoordinatesEquiv n (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T) i j := rfl

theorem canonicalSchurMatrixCoordinatesEquiv_coefficient
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) (a b : I) :
    kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv
      (canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j)).val =
        kernelOperatorCoefficient (a, i) (b, j) (operatorSchattenFourCarrierEquiv
          (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T)).val :=
  (congrArg (fun U : OperatorSchattenFour I =>
    kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv (I := I) U).val)
      (canonicalSchurMatrixCoordinatesEquiv_apply (I := I) T i j)).trans
        (operatorSchattenFourMatrixCoordinatesEquiv_coefficient (I := I) (n := n)
          (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T) i j a b)

theorem canonicalSchurMatrixCoordinatesEquiv_finiteEmbedding
    {A : Type*} [Fintype A] [DecidableEq A] (e : A ↪ I)
    (X : SchattenFourSandwichSpace A (Fin n)) (i j : Fin n) :
    canonicalSchurMatrixCoordinatesEquiv (I := I) n
        (canonicalSchurFiniteEmbedding e n X) i j =
      operatorSchattenFourMatrixEmbedding e
        (fun a b => schattenFourSandwichSpaceLinearEquiv X (a, i) (b, j)) :=
  (canonicalSchurMatrixCoordinatesEquiv_apply (I := I) (canonicalSchurFiniteEmbedding e n X) i j).trans
    ((congrArg (fun U : OperatorSchattenFour (I × Fin n) =>
      operatorSchattenFourMatrixCoordinatesEquiv (I := I) n U i j)
        (canonicalSchurFiniteEmbedding_operator e n X)).trans
          (operatorSchattenFourMatrixCoordinatesEquiv_finiteEmbedding e (schattenFourSandwichSpaceLinearEquiv X) i j))

/-- The first canonical level provides the common scalar carrier. -/
noncomputable def canonicalSchurScalarCoordinatesEquiv :
    CanonicalSchurMatrixSpace I 1 ≃L[ℂ] OperatorSchattenFour I :=
  (canonicalSchurMatrixCoordinatesEquiv (I := I) 1).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ (Fin 1 → OperatorSchattenFour I)).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ (OperatorSchattenFour I)))

theorem canonicalSchurScalarCoordinatesEquiv_apply
    (T : CanonicalSchurMatrixSpace I 1) :
    canonicalSchurScalarCoordinatesEquiv (I := I) T = canonicalSchurMatrixCoordinatesEquiv (I := I) 1 T 0 0 := rfl

theorem canonicalSchurScalarCoordinatesEquiv_coefficient
    (T : CanonicalSchurMatrixSpace I 1) (a b : I) :
    kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv
      (canonicalSchurScalarCoordinatesEquiv (I := I) T)).val =
        kernelOperatorCoefficient (a, (0 : Fin 1)) (b, (0 : Fin 1))
          (operatorSchattenFourCarrierEquiv
            (canonicalSchurMatrixSpaceLinearEquiv (I := I) 1 T)).val :=
  (congrArg (fun U : OperatorSchattenFour I =>
    kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv (I := I) U).val)
      (canonicalSchurScalarCoordinatesEquiv_apply (I := I) T)).trans
        (canonicalSchurMatrixCoordinatesEquiv_coefficient (I := I) T 0 0 a b)

/-- Every global level is literally all matrices over its own first level. -/
noncomputable def canonicalSchurMatrixScalarCoordinatesEquiv (n : ℕ) :
    CanonicalSchurMatrixSpace I n ≃L[ℂ]
      Matrix (Fin n) (Fin n) (CanonicalSchurMatrixSpace I 1) :=
  (canonicalSchurMatrixCoordinatesEquiv (I := I) n).trans
    (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
      ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
        (canonicalSchurScalarCoordinatesEquiv (I := I)).symm)))

theorem canonicalSchurMatrixScalarCoordinatesEquiv_apply
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) :
    canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j =
      (canonicalSchurScalarCoordinatesEquiv (I := I)).symm
        (canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j) := rfl

theorem canonicalSchurMatrixScalarCoordinatesEquiv_scalar
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) :
    canonicalSchurScalarCoordinatesEquiv (I := I)
        (canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j) =
      canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j := by
  exact (congrArg (canonicalSchurScalarCoordinatesEquiv (I := I))
    (canonicalSchurMatrixScalarCoordinatesEquiv_apply (I := I) T i j)).trans
      ((canonicalSchurScalarCoordinatesEquiv (I := I)).apply_symm_apply _)

theorem canonicalSchurMatrixScalarCoordinatesEquiv_coefficient
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) (a b : I) :
    kernelOperatorCoefficient (a, (0 : Fin 1)) (b, (0 : Fin 1))
        (operatorSchattenFourCarrierEquiv (canonicalSchurMatrixSpaceLinearEquiv (I := I) 1
          (canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j))).val =
      kernelOperatorCoefficient (a, i) (b, j)
        (operatorSchattenFourCarrierEquiv (canonicalSchurMatrixSpaceLinearEquiv (I := I) n T)).val := by
  calc
    _ = kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv
        (canonicalSchurScalarCoordinatesEquiv (I := I)
          (canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j))).val :=
      (canonicalSchurScalarCoordinatesEquiv_coefficient (I := I)
        (canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j) a b).symm
    _ = kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv
        (canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j)).val :=
      congrArg (fun U : OperatorSchattenFour I =>
        kernelOperatorCoefficient a b (operatorSchattenFourCarrierEquiv (I := I) U).val)
          (canonicalSchurMatrixScalarCoordinatesEquiv_scalar (I := I) T i j)
    _ = _ := canonicalSchurMatrixCoordinatesEquiv_coefficient (I := I) T i j a b

section Schur
variable {G : Type*} [Group G]

/-- The amplified global action is entrywise the scalar Schur action
    under the proved coordinates on the entire carrier. -/
theorem canonicalSchurMatrixCoordinatesEquiv_schur_entry
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) :
    canonicalSchurMatrixCoordinatesEquiv (I := I) n
        (canonicalSchurAmplification w a hne n T) i j =
      operatorSchattenFourSchur w a hne (canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j) := by
  apply (operatorSchattenFourCarrierEquiv (I := I)).injective
  apply Subtype.ext
  apply kernelOperator_ext
  intro u v
  exact (canonicalSchurMatrixCoordinatesEquiv_coefficient (I := I)
    (canonicalSchurAmplification w a hne n T) i j u v).trans
      ((canonicalSchurAmplification_coefficient w a hne n T (u, i) (v, j)).trans
        ((congrArg (fun z : ℂ => a (w u * (w v)⁻¹) * z)
          (canonicalSchurMatrixCoordinatesEquiv_coefficient (I := I) T i j u v).symm).trans
            (operatorSchattenFourSchur_coefficient w a hne
              (canonicalSchurMatrixCoordinatesEquiv (I := I) n T i j) u v).symm))

/-- Scalar action expressed on the common first canonical level. -/
theorem canonicalSchurScalarCoordinatesEquiv_schur
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (T : CanonicalSchurMatrixSpace I 1) :
    canonicalSchurScalarCoordinatesEquiv (I := I) (canonicalSchurAmplification w a hne 1 T) =
      operatorSchattenFourSchur w a hne (canonicalSchurScalarCoordinatesEquiv (I := I) T) :=
  (canonicalSchurScalarCoordinatesEquiv_apply (I := I) (canonicalSchurAmplification w a hne 1 T)).trans
    ((canonicalSchurMatrixCoordinatesEquiv_schur_entry (I := I) w a hne T 0 0).trans
      (congrArg (operatorSchattenFourSchur w a hne) (canonicalSchurScalarCoordinatesEquiv_apply (I := I) T).symm))

/-- Under the same-space coordinates, every level is the entrywise
    amplification of the first-level canonical action. -/
theorem canonicalSchurMatrixScalarCoordinatesEquiv_schur_entry
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurUpperBounds a).Nonempty)
    (T : CanonicalSchurMatrixSpace I n) (i j : Fin n) :
    canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n (canonicalSchurAmplification w a hne n T) i j =
      canonicalSchurAmplification w a hne 1 (canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j) := by
  apply (canonicalSchurScalarCoordinatesEquiv (I := I)).injective
  exact (canonicalSchurMatrixScalarCoordinatesEquiv_scalar (I := I)
    (canonicalSchurAmplification w a hne n T) i j).trans
      ((canonicalSchurMatrixCoordinatesEquiv_schur_entry (I := I) w a hne T i j).trans
        ((congrArg (operatorSchattenFourSchur w a hne)
          (canonicalSchurMatrixScalarCoordinatesEquiv_scalar (I := I) T i j).symm).trans
            (canonicalSchurScalarCoordinatesEquiv_schur (I := I) w a hne
              (canonicalSchurMatrixScalarCoordinatesEquiv (I := I) n T i j)).symm))

end Schur
end Parcet.Recovery
