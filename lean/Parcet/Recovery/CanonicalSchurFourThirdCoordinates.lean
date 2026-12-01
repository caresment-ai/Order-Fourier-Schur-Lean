import Parcet.Recovery.KernelSchattenFourThirdBlockCoordinates
import Parcet.Recovery.CanonicalSchurFourThirdMultiplier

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

noncomputable def canonicalSchurFourThirdMatrixCoordinatesEquiv (n : ℕ) :
    CanonicalSchurFourThirdMatrixSpace I n ≃L[ℂ]
      Matrix (Fin n) (Fin n) (OperatorSchattenFourThird I) :=
  (canonicalSchurFourThirdMatrixSpaceEquiv (I := I) n).trans
    (operatorSchattenFourThirdMatrixCoordinatesEquiv n)

theorem canonicalSchurFourThirdMatrixCoordinatesEquiv_apply
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) :
    canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j =
      operatorSchattenFourThirdMatrixCoordinatesEquiv n (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T) i j := rfl

theorem canonicalSchurFourThirdMatrixCoordinatesEquiv_coefficient
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) (a b : I) :
    kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv
      (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j)).val =
        kernelOperatorCoefficient (a, i) (b, j) (operatorSchattenFourThirdCarrierEquiv
          (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T)).val :=
  (congrArg (fun U : OperatorSchattenFourThird I =>
    kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv (I := I) U).val)
      (canonicalSchurFourThirdMatrixCoordinatesEquiv_apply (I := I) T i j)).trans
        (operatorSchattenFourThirdMatrixCoordinatesEquiv_coefficient (I := I) (n := n)
          (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T) i j a b)

theorem canonicalSchurFourThirdMatrixCoordinatesEquiv_finiteEmbedding
    {A : Type*} [Fintype A] [DecidableEq A] (e : A ↪ I)
    (X : FiniteFourThirdSandwichSpace A n) (i j : Fin n) :
    canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n
        (canonicalSchurFourThirdFiniteEmbedding e n X) i j =
      operatorSchattenFourThirdMatrixEmbedding e
        (fun a b => finiteFourThirdSandwichSpaceLinearEquiv X (a, i) (b, j)) :=
  (canonicalSchurFourThirdMatrixCoordinatesEquiv_apply (I := I) (canonicalSchurFourThirdFiniteEmbedding e n X) i j).trans
    ((congrArg (fun U : OperatorSchattenFourThird (I × Fin n) =>
      operatorSchattenFourThirdMatrixCoordinatesEquiv (I := I) n U i j)
        (canonicalSchurFourThirdFiniteEmbedding_operator e n X)).trans
          (operatorSchattenFourThirdMatrixCoordinatesEquiv_finiteEmbedding e (finiteFourThirdSandwichSpaceLinearEquiv X) i j))

/-- The first canonical level provides the common scalar carrier. -/
noncomputable def canonicalSchurFourThirdScalarCoordinatesEquiv :
    CanonicalSchurFourThirdMatrixSpace I 1 ≃L[ℂ] OperatorSchattenFourThird I :=
  (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) 1).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ (Fin 1 → OperatorSchattenFourThird I)).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ (OperatorSchattenFourThird I)))

theorem canonicalSchurFourThirdScalarCoordinatesEquiv_apply
    (T : CanonicalSchurFourThirdMatrixSpace I 1) :
    canonicalSchurFourThirdScalarCoordinatesEquiv (I := I) T = canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) 1 T 0 0 := rfl

theorem canonicalSchurFourThirdScalarCoordinatesEquiv_coefficient
    (T : CanonicalSchurFourThirdMatrixSpace I 1) (a b : I) :
    kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv
      (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I) T)).val =
        kernelOperatorCoefficient (a, (0 : Fin 1)) (b, (0 : Fin 1))
          (operatorSchattenFourThirdCarrierEquiv
            (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) 1 T)).val :=
  (congrArg (fun U : OperatorSchattenFourThird I =>
    kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv (I := I) U).val)
      (canonicalSchurFourThirdScalarCoordinatesEquiv_apply (I := I) T)).trans
        (canonicalSchurFourThirdMatrixCoordinatesEquiv_coefficient (I := I) T 0 0 a b)

/-- Every global level is literally all matrices over its own first level. -/
noncomputable def canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (n : ℕ) :
    CanonicalSchurFourThirdMatrixSpace I n ≃L[ℂ]
      Matrix (Fin n) (Fin n) (CanonicalSchurFourThirdMatrixSpace I 1) :=
  (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n).trans
    (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
      ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
        (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I)).symm)))

theorem canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_apply
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) :
    canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j =
      (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I)).symm
        (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j) := rfl

theorem canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_scalar
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) :
    canonicalSchurFourThirdScalarCoordinatesEquiv (I := I)
        (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j) =
      canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j := by
  exact (congrArg (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I))
    (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_apply (I := I) T i j)).trans
      ((canonicalSchurFourThirdScalarCoordinatesEquiv (I := I)).apply_symm_apply _)

theorem canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_coefficient
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) (a b : I) :
    kernelOperatorCoefficient (a, (0 : Fin 1)) (b, (0 : Fin 1))
        (operatorSchattenFourThirdCarrierEquiv (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) 1
          (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j))).val =
      kernelOperatorCoefficient (a, i) (b, j)
        (operatorSchattenFourThirdCarrierEquiv (canonicalSchurFourThirdMatrixSpaceLinearEquiv (I := I) n T)).val := by
  calc
    _ = kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv
        (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I)
          (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j))).val :=
      (canonicalSchurFourThirdScalarCoordinatesEquiv_coefficient (I := I)
        (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j) a b).symm
    _ = kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv
        (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j)).val :=
      congrArg (fun U : OperatorSchattenFourThird I =>
        kernelOperatorCoefficient a b (operatorSchattenFourThirdCarrierEquiv (I := I) U).val)
          (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_scalar (I := I) T i j)
    _ = _ := canonicalSchurFourThirdMatrixCoordinatesEquiv_coefficient (I := I) T i j a b

section Schur
variable {G : Type*} [Group G]

/-- The amplified global action is entrywise the scalar Schur action
    under the proved coordinates on the entire carrier. -/
theorem canonicalSchurFourThirdMatrixCoordinatesEquiv_schur_entry
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) :
    canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n
        (canonicalSchurFourThirdAmplification w a hne n T) i j =
      operatorSchattenFourThirdSchur w a hne (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j) := by
  apply (operatorSchattenFourThirdCarrierEquiv (I := I)).injective
  apply Subtype.ext
  apply kernelOperator_ext
  intro u v
  exact (canonicalSchurFourThirdMatrixCoordinatesEquiv_coefficient (I := I)
    (canonicalSchurFourThirdAmplification w a hne n T) i j u v).trans
      ((canonicalSchurFourThirdAmplification_coefficient w a hne n T (u, i) (v, j)).trans
        ((congrArg (fun z : ℂ => a (w u * (w v)⁻¹) * z)
          (canonicalSchurFourThirdMatrixCoordinatesEquiv_coefficient (I := I) T i j u v).symm).trans
            (operatorSchattenFourThirdSchur_coefficient w a hne
              (canonicalSchurFourThirdMatrixCoordinatesEquiv (I := I) n T i j) u v).symm))

/-- Scalar action expressed on the common first canonical level. -/
theorem canonicalSchurFourThirdScalarCoordinatesEquiv_schur
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (T : CanonicalSchurFourThirdMatrixSpace I 1) :
    canonicalSchurFourThirdScalarCoordinatesEquiv (I := I) (canonicalSchurFourThirdAmplification w a hne 1 T) =
      operatorSchattenFourThirdSchur w a hne (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I) T) :=
  (canonicalSchurFourThirdScalarCoordinatesEquiv_apply (I := I) (canonicalSchurFourThirdAmplification w a hne 1 T)).trans
    ((canonicalSchurFourThirdMatrixCoordinatesEquiv_schur_entry (I := I) w a hne T 0 0).trans
      (congrArg (operatorSchattenFourThirdSchur w a hne) (canonicalSchurFourThirdScalarCoordinatesEquiv_apply (I := I) T).symm))

/-- Under the same-space coordinates, every level is the entrywise
    amplification of the first-level canonical action. -/
theorem canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_schur_entry
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (T : CanonicalSchurFourThirdMatrixSpace I n) (i j : Fin n) :
    canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n (canonicalSchurFourThirdAmplification w a hne n T) i j =
      canonicalSchurFourThirdAmplification w a hne 1 (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j) := by
  apply (canonicalSchurFourThirdScalarCoordinatesEquiv (I := I)).injective
  exact (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_scalar (I := I)
    (canonicalSchurFourThirdAmplification w a hne n T) i j).trans
      ((canonicalSchurFourThirdMatrixCoordinatesEquiv_schur_entry (I := I) w a hne T i j).trans
        ((congrArg (operatorSchattenFourThirdSchur w a hne)
          (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv_scalar (I := I) T i j).symm).trans
            (canonicalSchurFourThirdScalarCoordinatesEquiv_schur (I := I) w a hne
              (canonicalSchurFourThirdMatrixScalarCoordinatesEquiv (I := I) n T i j)).symm))

end Schur
end Parcet.Recovery
