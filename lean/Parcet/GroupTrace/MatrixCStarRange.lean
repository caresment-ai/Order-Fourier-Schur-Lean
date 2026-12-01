import Parcet.GroupTrace.MatrixRepresentation
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Closed C-star range of the finite regular block representation

Use the C-star norm on the *domain* provided by `CStarMatrix`, not the
entrywise/default norm on `Matrix`. The faithful block representation from
`MatrixRepresentation` becomes a unital star algebra monomorphism between
concrete C-star algebras, hence an isometry. Completeness then closes the
range in the operator norm of the finite Hilbert sum.

This makes no identification with completed tracial Lp or canonical cb norms.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G] {ι : Type uι} [Fintype ι] [DecidableEq ι]

/- CStarMatrix requires a compatible order on its coefficient C-star algebra.
Use the intrinsic spectral order; this instance is local to this module. -/
local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)

local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

/-- The existing faithful block action, with the *correct* matrix C-star norm
on its domain. The equivalence is algebraic, so no entrywise norm is used. -/
def matrixActionCStarHom :
    CStarMatrix ι ι (groupVonNeumann G) →⋆ₐ[ℂ] MatrixOperator G ι :=
  (matrixActionStarAlgHom (G := G) (ι := ι)).comp
    ((CStarMatrix.ofMatrixStarAlgEquiv
        (n := ι) (A := groupVonNeumann G)).symm :
      CStarMatrix ι ι (groupVonNeumann G) →⋆ₐ[ℂ]
        Matrix ι ι (groupVonNeumann G))

@[simp] theorem matrixActionCStarHom_apply
    (X : CStarMatrix ι ι (groupVonNeumann G)) :
    matrixActionCStarHom X = matrixAction (CStarMatrix.ofMatrix.symm X) := rfl

/-- Faithfulness is inherited from the proven column-probing theorem. -/
theorem matrixActionCStarHom_injective :
    Function.Injective (matrixActionCStarHom (G := G) (ι := ι)) := by
  intro X Y h
  apply (CStarMatrix.ofMatrixStarAlgEquiv
    (n := ι) (A := groupVonNeumann G)).symm.injective
  apply matrixAction_injective
  exact h

/-- A faithful star homomorphism between complex C-star algebras is isometric.
The input norm is that of CStarMatrix, not the default Matrix norm. -/
theorem matrixActionCStarHom_isometry :
    Isometry (matrixActionCStarHom (G := G) (ι := ι)) :=
  NonUnitalStarAlgHom.isometry _
    (matrixActionCStarHom_injective (G := G) (ι := ι))

/-- The original operator norm is exactly the C-star matrix norm. -/
theorem norm_matrixAction_eq_cstarMatrix
    (X : Matrix ι ι (groupVonNeumann G)) :
    ‖matrixAction X‖ = ‖CStarMatrix.ofMatrix X‖ := by
  change ‖matrixActionCStarHom (CStarMatrix.ofMatrix X)‖ =
    ‖CStarMatrix.ofMatrix X‖
  exact NonUnitalStarAlgHom.norm_map _
    (matrixActionCStarHom_injective (G := G) (ι := ι)) _

/-- The domain is complete, hence the isometric image is closed. -/
theorem matrixActionCStarHom_range_closed :
    IsClosed (Set.range (matrixActionCStarHom (G := G) (ι := ι))) :=
  (matrixActionCStarHom_isometry (G := G) (ι := ι)).isClosedEmbedding.isClosed_range

/-- Restate closure for the original algebraic matrix representation. -/
theorem matrixAction_range_closed :
    IsClosed (Set.range (matrixAction (G := G) (ι := ι))) := by
  have hr : Set.range (matrixAction (G := G) (ι := ι)) =
      Set.range (matrixActionCStarHom (G := G) (ι := ι)) := by
    ext T
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨CStarMatrix.ofMatrix X, hX⟩
    · rintro ⟨X, hX⟩
      exact ⟨CStarMatrix.ofMatrix.symm X, hX⟩
  rw [hr]
  exact matrixActionCStarHom_range_closed

/-- The exact star subalgebra of operators represented by finite matrices. -/
def matrixActionRange : StarSubalgebra ℂ (MatrixOperator G ι) :=
  (matrixActionCStarHom (G := G) (ι := ι)).range

instance matrixActionRange_isClosed :
    IsClosed (matrixActionRange (G := G) (ι := ι) : Set (MatrixOperator G ι)) := by
  change IsClosed (Set.range (matrixActionCStarHom (G := G) (ι := ι)))
  exact matrixActionCStarHom_range_closed

/-- The image is a C-star algebra with the inherited *operator* norm. -/
noncomputable instance matrixActionRange_cstarAlgebra :
    CStarAlgebra (matrixActionRange (G := G) (ι := ι)) := inferInstance

/-- The inclusion of a represented matrix in the closed subalgebra. -/
theorem matrixAction_mem_range (X : Matrix ι ι (groupVonNeumann G)) :
    matrixAction X ∈ matrixActionRange (G := G) (ι := ι) := by
  change ∃ Y : CStarMatrix ι ι (groupVonNeumann G),
    matrixActionCStarHom Y = matrixAction X
  exact ⟨CStarMatrix.ofMatrix X, rfl⟩

/-- The C-star matrix algebra is star-algebraically equivalent to the
represented closed image. -/
def matrixActionCStarEquiv :
    CStarMatrix ι ι (groupVonNeumann G) ≃⋆ₐ[ℂ]
      matrixActionRange (G := G) (ι := ι) :=
  StarAlgEquiv.ofInjective (matrixActionCStarHom (G := G) (ι := ι))
    (matrixActionCStarHom_injective (G := G) (ι := ι))

end Parcet.GroupTrace
