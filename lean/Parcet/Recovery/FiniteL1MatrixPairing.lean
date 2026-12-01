import Parcet.Recovery.FiniteTraceDensity
import Parcet.Recovery.ScalarBlockLiftStructure
import Parcet.Analysis.MatrixPairingTranspose
import Parcet.Analysis.MatrixHilbertSchmidtPairing

/-!
# Literal matrix amplifications of the finite trace-class endpoint

The base index A is distinct from the matrix level. Scalar weights act
only on the latter. The trace and every amplified functional are the
ordinary, independently defined finite matrix-algebra objects.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped BigOperators Matrix.L2OpNorm

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] in
/-- Literal finite base blocks, retaining the original base-first product index. -/
def finiteBaseBlocks (Y : Matrix (A × ι) (A × ι) ℂ) : Matrix ι ι (Matrix A A ℂ) :=
  fun i j a b => Y (a, i) (b, j)

omit [DecidableEq A] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The usual full trace is exactly the iterated matrix trace on the actual blocks. -/
theorem finiteBaseBlocks_trace_pairing (Y Z : Matrix (A × ι) (A × ι) ℂ) :
    Matrix.trace (Y * Z) =
      finiteMatrixTraceCLM (σ := A) (Matrix.trace (finiteBaseBlocks Y * finiteBaseBlocks Z)) := by
  let e : ((A × ι) × (A × ι)) ≃ ((ι × ι) × (A × A)) :=
    { toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
      invFun p := ((p.2.1, p.1.1), (p.2.2, p.1.2))
      left_inv := fun ⟨⟨a, i⟩, ⟨b, j⟩⟩ => rfl
      right_inv := fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ => rfl }
  have h := Fintype.sum_equiv e
    (fun p => Y p.1 p.2 * Z p.2 p.1)
    (fun p => Y (p.2.1, p.1.1) (p.2.2, p.1.2) *
      Z (p.2.2, p.1.2) (p.2.1, p.1.1)) (fun _ => rfl)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum]
  simpa only [finiteMatrixTraceCLM_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, finiteBaseBlocks, Fintype.sum_prod_type] using h

omit [Fintype A] [DecidableEq A] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem finiteBaseBlocks_scalarBlockSandwich
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) (Y : Matrix (A × ι) (A × ι) ℂ) :
    finiteBaseBlocks (scalarBlockSandwich L R Y) =
      scalarModuleSandwich L R (finiteBaseBlocks Y) := by
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro a b
  simp only [finiteBaseBlocks, scalarBlockSandwich, scalarModuleSandwich,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- Scalar rectangular multiplication moves to the other side of the literal trace. -/
theorem scalarBlockSandwich_trace_transpose
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ) :
    Matrix.trace (scalarBlockSandwich L R Y * X) =
      Matrix.trace (Y * scalarBlockSandwich R L X) := by
  simp only [scalarBlockSandwich_eq_lift_mul, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (scalarBlockLift (A := A) L)
    (Y * (scalarBlockLift (A := A) R * X))

/-- The genuine matrix amplification has the opposite trace indices explicit. -/
def finiteL1EntryAmplification
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  matrixBilinearAmplification (traceProductBilinear (finiteMatrixTraceCLM (σ := A)).toLinearMap)
    (finiteBaseBlocks X) (finiteBaseBlocks Y).transpose

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem finiteL1EntryAmplification_apply
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ)
    (u v : ι × κ) :
    finiteL1EntryAmplification Y X u v =
      ∑ a, ∑ b, Y (a, v.1) (b, u.1) * X (b, u.2) (a, v.2) := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Scalar matrix coefficients are exactly the rectangular trace-density tests. -/
theorem finiteL1EntryAmplification_scalar_pairing
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ)
    (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ, star (U u.1 u.2) *
      finiteL1EntryAmplification Y X u v * V v.1 v.2) =
      Matrix.trace (scalarBlockSandwich V.transpose (fun i r => star (U i r)) Y * X) := by
  have h := matrixTraceAmplification_scalar_pairing
    (finiteMatrixTraceCLM (σ := A)).toLinearMap
    (finiteBaseBlocks X) (finiteBaseBlocks Y).transpose U V
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [Matrix.transpose_transpose, ← finiteBaseBlocks_scalarBlockSandwich,
    ← finiteBaseBlocks_trace_pairing] at h
  exact h.trans (scalarBlockSandwich_trace_transpose V.transpose (fun i r => star (U i r)) Y X).symm

/-- An actual amplified operator norm bounds every rectangular Hilbert--Schmidt test. -/
theorem finiteL1TraceSandwich_le_amplification
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : Matrix (A × κ) (A × κ) ℂ)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) :
    ‖Matrix.trace (scalarBlockSandwich L R Y * X)‖ ≤
      ‖finiteL1EntryAmplification Y X‖ * Real.sqrt (frobeniusSq L) * Real.sqrt (frobeniusSq R) := by
  have h := matrix_coefficient_opNorm_bound (finiteL1EntryAmplification Y X)
    (fun i r => star (R i r)) L.transpose
  rw [finiteL1EntryAmplification_scalar_pairing Y X (fun i r => star (R i r)) L.transpose] at h
  simp only [star_star, Matrix.transpose_transpose, frobeniusSq_entrywiseStar,
    frobeniusSq_transpose] at h
  nlinarith [h]

end Parcet.Recovery
