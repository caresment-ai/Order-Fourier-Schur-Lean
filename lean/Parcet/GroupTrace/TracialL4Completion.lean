import Parcet.GroupTrace.TracialFourthTriangle
import Mathlib.Analysis.Normed.Module.Completion

/-!
# A genuine tracial L4 normed core and its Banach completion

Use a WithLp-type copy of the *concrete* represented C-star algebra. This
preserves the original C-star operator norm on the old algebra, while the
new copy gets the faithful tracial fourth-root norm, using the Minkowski
and complex homogeneity theorems proved in TracialFourthTriangle.

The normed-space structure comes from Mathlib's NormedSpace.Core
construction; its completion is the canonical uniform-space completion
of this normed core. The embedding is isometric and has dense image.

This does not yet establish an independent equivalence with a separately
defined canonical noncommutative L4 space. Analytical interpolation from
L2/L4 and the cb-norm identification remain separate obligations.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG uι

variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance tracialL4CompletionSpectralOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance tracialL4CompletionStarOrderedRing : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

/-- Copy of the represented algebra with a distinct tracial L4 norm.
The original algebra's C-star operator norm is never overwritten. -/
abbrev representedTracialL4Core (G : Type uG) [Group G]
    (ι : Type uι) [Fintype ι] [DecidableEq ι] :=
  WithLp 4 (matrixActionRange (G := G) (ι := ι))

/-- The fourth-root trace size as a norm *only on the copied carrier*. -/
noncomputable instance representedTracialL4CoreNorm :
    Norm (representedTracialL4Core G ι) where
  norm X := representedTracialFourthRoot
    ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)

omit [DecidableEq G] in
/-- The new norm agrees exactly with the tracial fourth root, not the
operator norm inherited by the original C-star algebra. -/
theorem representedTracialL4Core_norm
    (X : representedTracialL4Core G ι) :
    ‖X‖ = representedTracialFourthRoot
      ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X) := rfl

/-- All four norm axioms, proved on the same represented C-star domain,
without assuming completed L4 or any canonical cb identification. -/
private def representedTracialL4NormCore :
    NormedSpace.Core ℂ (representedTracialL4Core G ι) where
  norm_nonneg X := by
    change 0 ≤ representedTracialFourthRoot
      ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)
    exact representedTracialFourthRoot_nonneg _
  norm_smul c X := by
    change representedTracialFourthRoot
      (c • (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X) =
      ‖c‖ * representedTracialFourthRoot
      ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X)
    exact representedFourthRoot_smul c _
  norm_triangle X Y := by
    change representedTracialFourthRoot
      ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X +
        (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) Y) ≤
      representedTracialFourthRoot
        ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X) +
      representedTracialFourthRoot
        ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) Y)
    exact representedFourthRoot_triangle _ _
  norm_eq_zero_iff X := by
    change representedTracialFourthRoot
      ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X) = 0 ↔
      (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))) X = 0
    exact representedTracialFourthRoot_eq_zero_iff _

/-- A genuine normed additive group for the *L4 copy*, separate from
the original operator-normed C-star group. -/
noncomputable instance representedTracialL4NormedAddCommGroup :
    NormedAddCommGroup (representedTracialL4Core G ι) :=
  NormedAddCommGroup.ofCore (representedTracialL4NormCore (G := G) (ι := ι))

/-- A genuine complex normed space on the tracial L4 core. -/
noncomputable instance representedTracialL4NormedSpace :
    NormedSpace ℂ (representedTracialL4Core G ι) :=
  NormedSpace.ofCore (representedTracialL4NormCore (G := G) (ι := ι))

/-- The metric/Banach completion of the represented L4 normed core. -/
abbrev representedTracialL4Completion :=
  UniformSpace.Completion (representedTracialL4Core G ι)

/-- The completed space really is complete. -/
theorem representedTracialL4Completion_completeSpace :
    CompleteSpace (representedTracialL4Completion (G := G) (ι := ι)) :=
  inferInstance

/-- Canonical inclusion of a bounded represented operator into the
tracial-L4 completion; this is the dense algebraic core. -/
def representedTracialL4Inclusion
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTracialL4Completion (G := G) (ι := ι) :=
  ((WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))).symm T :
    representedTracialL4Completion (G := G) (ι := ι))

/-- The embedding is isometric for the newly defined tracial fourth norm. -/
theorem representedTracialL4Inclusion_norm
    (T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTracialL4Inclusion T‖ =
      representedTracialFourthRoot T := by
  rw [representedTracialL4Inclusion, UniformSpace.Completion.norm_coe]
  rfl

/-- The embedding of bounded operators into the L4 completion has no kernel. -/
theorem representedTracialL4Inclusion_injective :
    Function.Injective (representedTracialL4Inclusion (G := G) (ι := ι)) := by
  intro T U h
  apply (WithLp.equiv 4 (matrixActionRange (G := G) (ι := ι))).symm.injective
  exact (UniformSpace.Completion.coe_injective
    (representedTracialL4Core G ι)) h

/-- Finite-norm represented operators form a dense subspace by the
universal property of the completion, not by an external Lp theorem. -/
theorem representedTracialL4Core_dense :
    DenseRange (fun X : representedTracialL4Core G ι =>
      (X : representedTracialL4Completion (G := G) (ι := ι))) :=
  UniformSpace.Completion.denseRange_coe

end Parcet.GroupTrace
