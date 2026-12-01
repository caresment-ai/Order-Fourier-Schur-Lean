import Parcet.Analysis.MatrixPairingTranspose
import Parcet.GroupTrace.RepresentedScalarSandwich
import Parcet.GroupTrace.TracialFourThirdsBilinearTranspose

/-!
# The actual matrix transpose in represented tracial duality

The literal transpose of the bounded group-operator matrix is represented
in the same concrete matrix algebra. The amplified bilinear coefficient
is exactly the completed trace pairing against this transpose and the
actual scalar sandwich. No transpose isometry or canonical operator-space
identification is asserted.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Analysis

variable {G ι κ : Type*} [Group G] [Fintype ι] [DecidableEq ι]

local instance representedPairingTransposeCoefficientOrder : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder _
local instance representedPairingTransposeCoefficientStarOrder :
    StarOrderedRing (groupVonNeumann G) := CStarAlgebra.spectralOrderedRing _

/-- The represented operator whose bounded group matrix is literally transposed. -/
def representedMatrixTranspose (Y : matrixActionRange (G := G) (ι := ι)) :
    matrixActionRange (G := G) (ι := ι) :=
  (matrixActionCStarEquiv (G := G) (ι := ι))
    (CStarMatrix.ofMatrix ((representedMatrix (G := G) (ι := ι) Y).transpose))

@[simp] theorem representedMatrixTranspose_matrix
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedMatrix (representedMatrixTranspose Y) = (representedMatrix Y).transpose :=
  representedMatrix_matrixActionCStarEquiv_ofMatrix _

@[simp] theorem representedMatrixTranspose_transpose
    (Y : matrixActionRange (G := G) (ι := ι)) :
    representedMatrixTranspose (representedMatrixTranspose Y) = Y := by
  apply representedMatrix_injective
  simp only [representedMatrixTranspose_matrix, Matrix.transpose_transpose]

variable [Fintype κ] [DecidableEq κ]

/-- Literal scalar multiplication agrees with the module sandwich in the pairing adapter. -/
theorem representedScalarSandwich_eq_moduleSandwich
    (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
    (X : matrixActionRange (G := G) (ι := κ)) :
    representedMatrix (representedScalarSandwich a b X) =
      scalarModuleSandwich a b (representedMatrix X) := by
  rw [representedScalarSandwich_matrix, scalarModuleSandwich_eq_mul]
  rfl

/-- The finite amplification of the actual group trace pairing. -/
def representedEntryPairingAmplification
    (X : matrixActionRange (G := G) (ι := κ))
    (Y : matrixActionRange (G := G) (ι := ι)) : Matrix (ι × κ) (ι × κ) ℂ :=
  matrixBilinearAmplification (traceProductBilinear (canonicalTraceLinear (G := G)))
    (representedMatrix X) (representedMatrix Y)

@[simp] theorem representedEntryPairingAmplification_apply
    (X : matrixActionRange (G := G) (ι := κ))
    (Y : matrixActionRange (G := G) (ι := ι)) (u v : ι × κ) :
    representedEntryPairingAmplification X Y u v =
      canonicalTrace (representedMatrix Y u.1 v.1 * representedMatrix X u.2 v.2) := rfl

/-- Exact represented trace adapter. The transpose is in the conclusion,
with no norm-invariance assumption. -/
theorem representedEntryPairingAmplification_scalar_pairing
    (X : matrixActionRange (G := G) (ι := κ))
    (Y : matrixActionRange (G := G) (ι := ι)) (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ,
      star (U u.1 u.2) * representedEntryPairingAmplification X Y u v * V v.1 v.2) =
      representedTrace (representedMatrixTranspose Y *
        representedScalarSandwich (fun i r => star (U i r)) V.transpose X) := by
  rw [representedTrace, representedMatrix_mul, representedMatrixTranspose_matrix,
    representedScalarSandwich_eq_moduleSandwich]
  exact matrixTraceAmplification_scalar_pairing (canonicalTraceLinear (G := G))
    (representedMatrix X) (representedMatrix Y) U V

/-- The same identity holds in the already constructed completed q--L4 pairing. -/
theorem representedEntryPairingAmplification_completed_pairing [DecidableEq G]
    (X : matrixActionRange (G := G) (ι := κ))
    (Y : matrixActionRange (G := G) (ι := ι)) (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ,
      star (U u.1 u.2) * representedEntryPairingAmplification X Y u v * V v.1 v.2) =
      representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion (representedMatrixTranspose Y))
        (representedTracialL4Inclusion
          (representedScalarSandwich (fun i r => star (U i r)) V.transpose X)) := by
  rw [representedTracialFourThirdsTraceMap_inclusion_apply]
  exact representedEntryPairingAmplification_scalar_pairing X Y U V

end Parcet.GroupTrace
