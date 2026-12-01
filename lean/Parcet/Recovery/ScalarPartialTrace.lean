import Parcet.Recovery.ScalarBlockLiftStructure
import Parcet.Recovery.SchattenSandwichPositiveTests

/-!
# The unnormalized finite scalar partial trace

Summing the diagonal base blocks is a complex-linear, star-preserving
positive map. It intertwines the actual scalar amplifications, preserves
the full trace, and sends the identity to the base dimension times the
scalar identity. Positive definiteness is preserved when the base is
nonempty; no such assertion is made for an empty base.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators Matrix ComplexOrder

section Algebra

variable {A ι κ μ : Type*} [Fintype A]

/-- The unnormalized partial trace over the finite base index. -/
def scalarPartialTrace (X : Matrix (A × ι) (A × κ) ℂ) : Matrix ι κ ℂ :=
  fun i j => ∑ a, X (a, i) (a, j)

@[simp] theorem scalarPartialTrace_apply (X : Matrix (A × ι) (A × κ) ℂ)
    (i : ι) (j : κ) : scalarPartialTrace X i j = ∑ a, X (a, i) (a, j) := rfl

@[simp] theorem scalarPartialTrace_zero :
    scalarPartialTrace (0 : Matrix (A × ι) (A × κ) ℂ) = 0 := by
  ext i j
  simp [scalarPartialTrace]

@[simp] theorem scalarPartialTrace_add (X Y : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTrace (X + Y) = scalarPartialTrace X + scalarPartialTrace Y := by
  ext i j
  simp [scalarPartialTrace, Finset.sum_add_distrib]

@[simp] theorem scalarPartialTrace_smul (c : ℂ) (X : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTrace (c • X) = c • scalarPartialTrace X := by
  ext i j
  simp [scalarPartialTrace, Finset.mul_sum]

/-- The actual complex-linear finite partial trace. -/
def scalarPartialTraceLinearMap :
    Matrix (A × ι) (A × κ) ℂ →ₗ[ℂ] Matrix ι κ ℂ where
  toFun := scalarPartialTrace
  map_add' := scalarPartialTrace_add
  map_smul' := scalarPartialTrace_smul

@[simp] theorem scalarPartialTraceLinearMap_apply (X : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTraceLinearMap X = scalarPartialTrace X := rfl

@[simp] theorem scalarPartialTrace_sub (X Y : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTrace (X - Y) = scalarPartialTrace X - scalarPartialTrace Y :=
  map_sub scalarPartialTraceLinearMap X Y

@[simp] theorem scalarPartialTrace_conjTranspose (X : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTrace X.conjTranspose = (scalarPartialTrace X).conjTranspose := by
  ext i j
  simp [scalarPartialTrace, Matrix.conjTranspose_apply, map_sum]

theorem scalarPartialTrace_isHermitian {X : Matrix (A × ι) (A × ι) ℂ}
    (hX : X.IsHermitian) : (scalarPartialTrace X).IsHermitian := by
  change (scalarPartialTrace X).conjTranspose = scalarPartialTrace X
  rw [← scalarPartialTrace_conjTranspose, hX.eq]

theorem scalarPartialTrace_eq_sum_submatrix (X : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTrace X = ∑ a, X.submatrix (Prod.mk a) (Prod.mk a) := by
  ext i j
  simp [scalarPartialTrace, Matrix.sum_apply, Matrix.submatrix]

@[simp] theorem scalarPartialTrace_of_isEmpty [IsEmpty A]
    (X : Matrix (A × ι) (A × κ) ℂ) : scalarPartialTrace X = 0 := by
  ext i j
  simp [scalarPartialTrace]

@[simp] theorem scalarPartialTrace_scalarBlockLift [DecidableEq A]
    (L : Matrix ι κ ℂ) :
    scalarPartialTrace (scalarBlockLift (A := A) L) = (Fintype.card A : ℂ) • L := by
  ext i j
  simp [scalarPartialTrace]

@[simp] theorem scalarPartialTrace_one [DecidableEq A] [DecidableEq ι] :
    scalarPartialTrace (1 : Matrix (A × ι) (A × ι) ℂ) =
      (Fintype.card A : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [← scalarBlockLift_one, scalarPartialTrace_scalarBlockLift]

theorem scalarPartialTrace_trace [Fintype ι] (X : Matrix (A × ι) (A × ι) ℂ) :
    Matrix.trace (scalarPartialTrace X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag_apply, scalarPartialTrace_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem scalarPartialTrace_lift_mul [Fintype ι] [DecidableEq A]
    (L : Matrix μ ι ℂ) (X : Matrix (A × ι) (A × κ) ℂ) :
    scalarPartialTrace (scalarBlockLift L * X) = L * scalarPartialTrace X := by
  ext i j
  simp [scalarPartialTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    scalarBlockLift_apply, Finset.mul_sum, Finset.sum_ite_irrel]
  exact Finset.sum_comm

theorem scalarPartialTrace_mul_lift [Fintype κ] [DecidableEq A]
    (X : Matrix (A × ι) (A × κ) ℂ) (R : Matrix κ μ ℂ) :
    scalarPartialTrace (X * scalarBlockLift R) = scalarPartialTrace X * R := by
  ext i j
  simp [scalarPartialTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    scalarBlockLift_apply, Finset.sum_mul, Finset.sum_ite_irrel]
  exact Finset.sum_comm

theorem scalarPartialTrace_scalarBlockSandwich [Fintype ι]
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarPartialTrace (scalarBlockSandwich L R X) = L * scalarPartialTrace X * R := by
  classical
  rw [scalarBlockSandwich_eq_lift_mul, scalarPartialTrace_mul_lift,
    scalarPartialTrace_lift_mul]

theorem scalarPartialTrace_trace_lift_mul [Fintype ι] [DecidableEq A]
    (L : Matrix ι ι ℂ) (X : Matrix (A × ι) (A × ι) ℂ) :
    Matrix.trace (scalarBlockLift L * X) = Matrix.trace (L * scalarPartialTrace X) := by
  rw [← scalarPartialTrace_trace, scalarPartialTrace_lift_mul]

end Algebra

section Positivity

variable {A ι : Type*} [Fintype A] [Fintype ι]

theorem matrix_posSemidef_finset_sum {J : Type*} (s : Finset J)
    (f : J → Matrix ι ι ℂ) (hf : ∀ j ∈ s, (f j).PosSemidef) :
    (∑ j ∈ s, f j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero (n := ι) (R := ℂ))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem scalarPartialTrace_posSemidef {X : Matrix (A × ι) (A × ι) ℂ}
    (hX : X.PosSemidef) : (scalarPartialTrace X).PosSemidef := by
  rw [scalarPartialTrace_eq_sum_submatrix]
  exact matrix_posSemidef_finset_sum Finset.univ _ fun a _ => hX.submatrix (Prod.mk a)

/-- Monotonicity stated through positive differences, independently of
any pointwise order instance on matrices. -/
theorem scalarPartialTrace_sub_posSemidef {X Y : Matrix (A × ι) (A × ι) ℂ}
    (hXY : (Y - X).PosSemidef) :
    (scalarPartialTrace Y - scalarPartialTrace X).PosSemidef := by
  simpa only [scalarPartialTrace_sub] using scalarPartialTrace_posSemidef hXY

theorem matrix_posDef_baseSlice {X : Matrix (A × ι) (A × ι) ℂ}
    (hX : X.PosDef) (a : A) : (X.submatrix (Prod.mk a) (Prod.mk a)).PosDef := by
  classical
  refine ⟨hX.isHermitian.submatrix _, fun x hx => ?_⟩
  let v : A × ι → ℂ := fun p => if p.1 = a then x p.2 else 0
  have hv : v ≠ 0 := by
    intro hzero
    exact hx (funext fun i => by simpa [v] using congrFun hzero (a, i))
  simpa [v, Matrix.submatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    apply_ite, ite_mul, Finset.sum_ite_irrel]
    using hX.2 v hv

theorem scalarPartialTrace_posDef [Nonempty A]
    {X : Matrix (A × ι) (A × ι) ℂ} (hX : X.PosDef) :
    (scalarPartialTrace X).PosDef := by
  classical
  let a : A := Classical.choice inferInstance
  rw [scalarPartialTrace_eq_sum_submatrix,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  exact Matrix.PosDef.posSemidef_add
    (matrix_posSemidef_finset_sum _ _ fun b _ => hX.posSemidef.submatrix (Prod.mk b))
    (matrix_posDef_baseSlice hX a)

theorem scalarPartialTrace_regularizedRowGram_sq_posDef
    [DecidableEq A] [DecidableEq ι] [Nonempty A]
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (scalarPartialTrace ((X * X.conjTranspose + (δ : ℂ) • 1) ^ 2)).PosDef :=
  scalarPartialTrace_posDef
    (matrix_posDef_pow (matrix_posDef_add_real_smul_one _
      (Matrix.posSemidef_self_mul_conjTranspose X) δ hδ) 2)

theorem scalarPartialTrace_regularizedColGram_sq_posDef
    [DecidableEq A] [DecidableEq ι] [Nonempty A]
    (X : Matrix (A × ι) (A × ι) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (scalarPartialTrace ((X.conjTranspose * X + (δ : ℂ) • 1) ^ 2)).PosDef :=
  scalarPartialTrace_posDef
    (matrix_posDef_pow (matrix_posDef_add_real_smul_one _
      (Matrix.posSemidef_conjTranspose_mul_self X) δ hδ) 2)

end Positivity

end Parcet.Recovery
