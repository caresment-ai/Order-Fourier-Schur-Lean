import Parcet.Recovery.FiniteRuanStateSpace
import Parcet.Recovery.SchattenSandwichRuanDirectSum
import Parcet.Analysis.CompactAffineAlternative

/-! # The affine cone of finite Ruan tests -/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] (n : ℕ)

/-- All finite test levels, including zero, in one small index universe. -/
structure FiniteRuanStateTest where
  index : Type
  [indexFintype : Fintype index]
  [indexDecidableEq : DecidableEq index]
  left : Matrix (Fin n) index ℂ
  right : Matrix index (Fin n) ℂ
  matrix : Matrix (A × index) (A × index) ℂ
  norm_le : schattenFourSandwichNorm matrix ≤ 1

attribute [instance] FiniteRuanStateTest.indexFintype FiniteRuanStateTest.indexDecidableEq

variable {n}

def finiteRuanFunctionalMatrix
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) :
    Matrix (A × Fin n) (A × Fin n) ℂ →ₗ[ℂ] ℂ :=
  F.toLinearMap.comp (schattenFourSandwichSpaceLinearEquiv (A := A) (ι := Fin n)).symm.toLinearMap

def finiteRuanStateTrace (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun P := (Matrix.trace (P * H)).re
  map_add' P Q := by simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' c P := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul, RingHom.id_apply]

def finiteRuanStateTestAffine
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) (t : FiniteRuanStateTest (A := A) n) :
    (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ᵃ[ℝ] ℝ :=
  ((finiteRuanStateTrace (t.left * t.left.conjTranspose)).comp (LinearMap.fst ℝ _ _) +
    (finiteRuanStateTrace (t.right.conjTranspose * t.right)).comp (LinearMap.snd ℝ _ _)).toAffineMap -
    AffineMap.const ℝ _ (2 * (finiteRuanFunctionalMatrix F
      (scalarBlockSandwich t.left t.right t.matrix)).re)

@[simp] theorem finiteRuanStateTestAffine_apply
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) (t : FiniteRuanStateTest (A := A) n)
    (P Q : Matrix (Fin n) (Fin n) ℂ) :
    finiteRuanStateTestAffine F t (P, Q) =
      (Matrix.trace (P * (t.left * t.left.conjTranspose))).re +
        (Matrix.trace (Q * (t.right.conjTranspose * t.right))).re -
        2 * (finiteRuanFunctionalMatrix F (scalarBlockSandwich t.left t.right t.matrix)).re := rfl

omit [Fintype A] in
theorem scalarBlockSandwich_smul_weights {ι κ : Type*} [Fintype ι]
    (c d : ℂ) (a : Matrix κ ι ℂ) (b : Matrix ι κ ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    scalarBlockSandwich (c • a) (d • b) X = (c * d) • scalarBlockSandwich a b X := by
  ext u v
  simp only [scalarBlockSandwich, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype A] in
theorem scalarBlockSandwich_fromCols_fromRows
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Matrix (Fin n) ι ℂ) (b : Matrix ι (Fin n) ℂ)
    (c : Matrix (Fin n) κ ℂ) (d : Matrix κ (Fin n) ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) (Y : Matrix (A × κ) (A × κ) ℂ) :
    scalarBlockSandwich (Matrix.fromCols a c) (Matrix.fromRows b d) (scalarBlockDirectSum X Y) =
      scalarBlockSandwich a b X + scalarBlockSandwich c d Y := by
  ext u v
  simp [scalarBlockSandwich, Fintype.sum_sum_type, Matrix.fromCols, Matrix.fromRows,
    scalarBlockDirectSum]

def FiniteRuanStateTest.add (t u : FiniteRuanStateTest (A := A) n) :
    FiniteRuanStateTest (A := A) n where
  index := t.index ⊕ u.index
  left := Matrix.fromCols t.left u.left
  right := Matrix.fromRows t.right u.right
  matrix := scalarBlockDirectSum t.matrix u.matrix
  norm_le := (schattenFourSandwichNorm_directSum_le_max _ _).trans (max_le t.norm_le u.norm_le)

theorem finiteRuanStateTestAffine_add
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) (t u : FiniteRuanStateTest (A := A) n) :
    finiteRuanStateTestAffine F (t.add u) = finiteRuanStateTestAffine F t + finiteRuanStateTestAffine F u := by
  ext ⟨P, Q⟩
  change (Matrix.trace (P * ((Matrix.fromCols t.left u.left) *
      (Matrix.fromCols t.left u.left).conjTranspose))).re +
    (Matrix.trace (Q * ((Matrix.fromRows t.right u.right).conjTranspose *
      Matrix.fromRows t.right u.right))).re -
    2 * (finiteRuanFunctionalMatrix F
      (scalarBlockSandwich (Matrix.fromCols t.left u.left) (Matrix.fromRows t.right u.right)
        (scalarBlockDirectSum t.matrix u.matrix))).re = _
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows,
    scalarBlockSandwich_fromCols_fromRows]
  simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, map_add,
    AffineMap.coe_add, Pi.add_apply, finiteRuanStateTestAffine_apply]
  ring

def FiniteRuanStateTest.scale (t : FiniteRuanStateTest (A := A) n) (c : ℝ) :
    FiniteRuanStateTest (A := A) n where
  index := t.index
  left := (Real.sqrt c : ℂ) • t.left
  right := (Real.sqrt c : ℂ) • t.right
  matrix := t.matrix
  norm_le := t.norm_le

theorem finiteRuanStateTestAffine_scale
    (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ)
    (t : FiniteRuanStateTest (A := A) n) (c : ℝ) (hc : 0 ≤ c) :
    finiteRuanStateTestAffine F (t.scale c) = c • finiteRuanStateTestAffine F t := by
  have hs : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hc
  have ha : ((Real.sqrt c : ℂ) • t.left) *
      ((Real.sqrt c : ℂ) • t.left).conjTranspose = (c : ℂ) • (t.left * t.left.conjTranspose) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
  have hb : ((Real.sqrt c : ℂ) • t.right).conjTranspose *
      ((Real.sqrt c : ℂ) • t.right) = (c : ℂ) • (t.right.conjTranspose * t.right) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
  ext ⟨P, Q⟩
  change (Matrix.trace (P * (((Real.sqrt c : ℂ) • t.left) *
      ((Real.sqrt c : ℂ) • t.left).conjTranspose))).re +
    (Matrix.trace (Q * (((Real.sqrt c : ℂ) • t.right).conjTranspose *
      ((Real.sqrt c : ℂ) • t.right)))).re -
    2 * (finiteRuanFunctionalMatrix F
      (scalarBlockSandwich ((Real.sqrt c : ℂ) • t.left) ((Real.sqrt c : ℂ) • t.right)
        t.matrix)).re = _
  rw [ha, hb, scalarBlockSandwich_smul_weights, hs]
  simp only [Matrix.mul_smul, Matrix.trace_smul, map_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    AffineMap.coe_smul, Pi.smul_apply, finiteRuanStateTestAffine_apply]
  ring

def finiteRuanStateTestCone (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) :
    ConvexCone ℝ ((Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ᵃ[ℝ] ℝ) where
  carrier := Set.range (finiteRuanStateTestAffine F)
  smul_mem' _ hc _ hf := by
    obtain ⟨t, rfl⟩ := hf
    exact ⟨t.scale _, finiteRuanStateTestAffine_scale F t _ hc.le⟩
  add_mem' _ hf _ hg := by
    obtain ⟨t, rfl⟩ := hf
    obtain ⟨u, rfl⟩ := hg
    exact ⟨t.add u, finiteRuanStateTestAffine_add F t u⟩

theorem finiteRuanStateTestCone_zero (F : SchattenFourSandwichSpace A (Fin n) →L[ℂ] ℂ) :
    0 ∈ finiteRuanStateTestCone F := by
  let t : FiniteRuanStateTest (A := A) n :=
    { index := Fin 0
      left := 0
      right := 0
      matrix := 0
      norm_le := by simp only [schattenFourSandwichNorm_zero, zero_le_one] }
  refine ⟨t, ?_⟩
  ext ⟨P, Q⟩
  have hz : scalarBlockSandwich t.left t.right t.matrix = 0 := by
    ext u v
    simp [t, scalarBlockSandwich]
  simp [finiteRuanStateTestAffine_apply, hz, t]

end Parcet.Recovery
