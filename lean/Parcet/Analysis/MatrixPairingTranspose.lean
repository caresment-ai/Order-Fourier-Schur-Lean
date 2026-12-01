import Parcet.Recovery.SchattenFourSpace
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The transpose in an amplified bilinear trace pairing

This is a literal finite-index identity. The operator-space dual matrix
pairs entries in parallel, whereas matrix trace pairs opposite indices.
The transpose is consequently explicit. No norm, operator-space
identification, or isometric transpose assertion is used.
-/

noncomputable section
namespace Parcet.Analysis

open scoped BigOperators

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
variable [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]

/-- Rectangular scalar multiplication on a matrix with entries in a complex module. -/
def scalarModuleSandwich (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ)
    (x : Matrix κ κ E) : Matrix ι ι E :=
  fun i j => ∑ r, ∑ s, (a i r * b s j) • x r s

/-- The literal amplification of an entrywise bilinear functional. -/
def matrixBilinearAmplification (β : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)
    (x : Matrix κ κ E) (y : Matrix ι ι F) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun u v => β (x u.2 v.2) (y u.1 v.1)

/-- A scalar matrix coefficient of the amplified pairing is the parallel
pairing with the actual rectangular scalar sandwich. -/
theorem matrixBilinearAmplification_scalar_pairing
    (β : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (x : Matrix κ κ E) (y : Matrix ι ι F)
    (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ,
      star (U u.1 u.2) * matrixBilinearAmplification β x y u v * V v.1 v.2) =
    ∑ i, ∑ j, β (scalarModuleSandwich (fun i r => star (U i r)) V.transpose x i j)
      (y i j) := by
  simp only [Fintype.sum_prod_type, matrixBilinearAmplification,
    scalarModuleSandwich, Matrix.transpose_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc
    _ = ∑ i, ∑ j, ∑ r, ∑ s, star (U i r) * β (x r s) (y i j) * V j s := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring

section Trace

variable {A : Type*} [Ring A] [Algebra ℂ A]

omit [Fintype ι] in
/-- The module-level sandwich is actual multiplication by scalar matrices. -/
theorem scalarModuleSandwich_eq_mul
    (a : Matrix ι κ ℂ) (b : Matrix κ ι ℂ) (x : Matrix κ κ A) :
    scalarModuleSandwich a b x =
      (a.map (fun c => c • (1 : A))) * x * (b.map (fun c => c • (1 : A))) := by
  rw [Matrix.mul_assoc]
  apply Matrix.ext
  intro i j
  simp only [scalarModuleSandwich, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum,
    mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_smul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm]

/-- The bilinear trace convention, with the first argument on the right. -/
def traceProductBilinear (τ : A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => τ (y * x))
    (fun x₁ x₂ y => by simp only [mul_add, map_add])
    (fun c x y => by simp only [mul_smul_comm, map_smul])
    (fun x y₁ y₂ => by simp only [add_mul, map_add])
    (fun c x y => by simp only [smul_mul_assoc, map_smul])

@[simp] theorem traceProductBilinear_apply (τ : A →ₗ[ℂ] ℂ) (x y : A) :
    traceProductBilinear τ x y = τ (y * x) := rfl

/-- Matrix trace contracts opposite indices, so the parallel entry pairing
is the trace pairing with the literal transpose. -/
theorem matrix_trace_transpose_eq_parallel (τ : A →ₗ[ℂ] ℂ)
    (x y : Matrix ι ι A) :
    τ (Matrix.trace (y.transpose * x)) = ∑ i, ∑ j, τ (y i j * x i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, map_sum]
  exact Finset.sum_comm

/-- Exact adapter from an amplified matrix coefficient to trace with yᵀ. -/
theorem matrixTraceAmplification_scalar_pairing
    (τ : A →ₗ[ℂ] ℂ) (x : Matrix κ κ A) (y : Matrix ι ι A)
    (U V : Matrix ι κ ℂ) :
    (∑ u : ι × κ, ∑ v : ι × κ,
      star (U u.1 u.2) * matrixBilinearAmplification (traceProductBilinear τ) x y u v *
        V v.1 v.2) =
    τ (Matrix.trace (y.transpose *
      scalarModuleSandwich (fun i r => star (U i r)) V.transpose x)) := by
  rw [matrixBilinearAmplification_scalar_pairing,
    matrix_trace_transpose_eq_parallel]
  rfl

end Trace
end Parcet.Analysis
