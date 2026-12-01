import Parcet.Recovery.SchattenFour

/-!
# Uniform finite-section Schur bounds in Schatten four

Equal-label masks are contractions for the actual fourth-moment norm.
The proof uses the already established generator Gram inequalities, not
a hypothesis about complete boundedness. A group-difference mask is a
special case. A finitely supported symbol therefore has a common bound
on every finite labelled matrix, including repeated labels (amplifications).
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

section Masks

variable {I J B : Type*} [Fintype I] [Fintype J] [DecidableEq B]

def schurRowMask (f : I → B) (b : B) (X : Matrix I J ℂ) : Matrix I J ℂ :=
  fun i j => if f i = b then X i j else 0

def schurColumnMask (g : J → B) (b : B) (X : Matrix I J ℂ) : Matrix I J ℂ :=
  fun i j => if g j = b then X i j else 0

def schurLabelMask (f : I → B) (g : J → B) (X : Matrix I J ℂ) : Matrix I J ℂ :=
  fun i j => if f i = g j then X i j else 0

omit [Fintype I] in
theorem rowGram_schurRowMask (f : I → B) (b : B) (X : Matrix I J ℂ)
    (i j : I) :
    rowGram (schurRowMask f b X) i j =
      if f i = b ∧ f j = b then rowGram X i j else 0 := by
  by_cases hi : f i = b <;> by_cases hj : f j = b <;>
    simp [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply, schurRowMask, hi, hj]

theorem fourthMoment_schurRowMask_le (f : I → B) (b : B) (X : Matrix I J ℂ) :
    fourthMoment (schurRowMask f b X) ≤ fourthMoment X := by
  unfold fourthMoment
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [rowGram_schurRowMask]
  split_ifs
  · exact le_rfl
  · simpa only [Complex.normSq_zero] using Complex.normSq_nonneg (rowGram X i j)

omit [Fintype I] in
theorem rowGram_schurLabelMask (f : I → B) (g : J → B) (X : Matrix I J ℂ)
    (i j : I) :
    rowGram (schurLabelMask f g X) i j =
      if f i = f j then rowGram (schurColumnMask g (f i) X) i j else 0 := by
  by_cases h : f i = f j
  · rw [if_pos h]
    simp only [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
      schurLabelMask, schurColumnMask]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : f i = g t
    · have hj : f j = g t := h.symm.trans ht
      simp only [if_pos ht, if_pos hj, if_pos ht.symm]
    · have hj : f j ≠ g t := fun hj => ht (h.trans hj)
      simp only [if_neg ht, if_neg hj, if_neg (Ne.symm ht)]
  · rw [if_neg h]
    simp only [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply, schurLabelMask]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : f i = g t
    · have hj : f j ≠ g t := fun hj => h (ht.trans hj.symm)
      simp [ht, hj]
    · simp [ht]

section FiniteLabels

variable [Fintype B]

omit [Fintype I] in
theorem generatorRowGram_schurColumns (g : J → B) (X : Matrix I J ℂ) :
    generatorRowGram (fun b => schurColumnMask g b X) = rowGram X := by
  classical
  ext i j
  simp only [generatorRowGram, Matrix.sum_apply, rowGram, Matrix.mul_apply,
    Matrix.conjTranspose_apply, schurColumnMask]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (g t)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem fourthMoment_schurLabelMask (f : I → B) (g : J → B) (X : Matrix I J ℂ) :
    fourthMoment (schurLabelMask f g X) =
      ∑ b, fourthMoment (schurRowMask f b (schurColumnMask g b X)) := by
  classical
  symm
  simp only [fourthMoment, rowGram_schurRowMask, rowGram_schurLabelMask]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : f i = f j
  · rw [if_pos h, Finset.sum_eq_single (f i)]
    · simp [h]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rw [if_neg h, Complex.normSq_zero]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hi : f i = b
    · have hj : f j ≠ b := fun hj => h (hi.trans hj.symm)
      simp [hj]
    · simp [hi]

theorem fourthMoment_schurLabelMask_finite_le (f : I → B) (g : J → B)
    (X : Matrix I J ℂ) :
    fourthMoment (schurLabelMask f g X) ≤ fourthMoment X := by
  rw [fourthMoment_schurLabelMask]
  calc
    (∑ b, fourthMoment (schurRowMask f b (schurColumnMask g b X))) ≤
        ∑ b, fourthMoment (schurColumnMask g b X) := by
      exact Finset.sum_le_sum (fun b _ => fourthMoment_schurRowMask_le f b _)
    _ ≤ generatorB (fun b => schurColumnMask g b X) :=
      generatorU_le_B _
    _ = fourthMoment X := by
      rw [generatorB, generatorRowGram_schurColumns, fourthMoment_eq_frobeniusSq]

end FiniteLabels

/-- No finiteness of the label type is needed: only its finite images occur. -/
theorem schattenFour_schurLabelMask_le (f : I → B) (g : J → B)
    (X : Matrix I J ℂ) : schattenFour (schurLabelMask f g X) ≤ schattenFour X := by
  classical
  let s : Finset B := Finset.univ.image f ∪ Finset.univ.image g
  let f' : I → s := fun i =>
    ⟨f i, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
  let g' : J → s := fun j =>
    ⟨g j, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))⟩
  have he : schurLabelMask f g X = schurLabelMask f' g' X := by
    ext i j
    by_cases h : f i = g j
    · have h' : f' i = g' j := Subtype.ext h
      simp [schurLabelMask, h, h']
    · have h' : f' i ≠ g' j := fun h' => h (congrArg Subtype.val h')
      simp [schurLabelMask, h, h']
  rw [he]
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (fourthMoment_schurLabelMask_finite_le f' g' X))

end Masks

section GroupSymbols

variable {G A : Type*} [Group G] [Fintype A]

/-- Arbitrary finite labelled sections of the group Schur multiplier.
Repeated labels allow arbitrary block matrix amplifications. -/
def finiteSectionSchur (w : A → G) (a : G → ℂ) (X : Matrix A A ℂ) :
    Matrix A A ℂ :=
  fun i j => a (w i * (w j)⁻¹) * X i j

def groupDifferenceMask [DecidableEq G] (w : A → G) (g : G) (X : Matrix A A ℂ) :
    Matrix A A ℂ :=
  schurLabelMask w (fun j => g * w j) X

omit [Fintype A] in
theorem groupDifferenceMask_apply [DecidableEq G] (w : A → G) (g : G)
    (X : Matrix A A ℂ) (i j : A) :
    groupDifferenceMask w g X i j = if w i * (w j)⁻¹ = g then X i j else 0 := by
  have he : w i * (w j)⁻¹ = g ↔ w i = g * w j := by
    constructor
    · intro h
      calc
        w i = (w i * (w j)⁻¹) * w j := by simp [mul_assoc]
        _ = g * w j := by rw [h]
    · intro h
      rw [h]
      simp [mul_assoc]
  simp only [groupDifferenceMask, schurLabelMask, he]

theorem schattenFour_groupDifferenceMask_le [DecidableEq G] (w : A → G)
    (g : G) (X : Matrix A A ℂ) :
    schattenFour (groupDifferenceMask w g X) ≤ schattenFour X :=
  schattenFour_schurLabelMask_le w (fun j => g * w j) X

omit [Fintype A] in
theorem finiteSectionSchur_eq_sum [DecidableEq G] (w : A → G) (a : G → ℂ)
    (s : Finset G) (ha : ∀ g, g ∉ s → a g = 0) (X : Matrix A A ℂ) :
    finiteSectionSchur w a X = ∑ g ∈ s, a g • groupDifferenceMask w g X := by
  classical
  ext i j
  simp only [finiteSectionSchur, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    groupDifferenceMask_apply]
  let d := w i * (w j)⁻¹
  change a d * X i j = ∑ g ∈ s, a g * (if d = g then X i j else 0)
  by_cases hd : d ∈ s
  · rw [Finset.sum_eq_single d]
    · simp
    · intro g _ hg
      simp [Ne.symm hg]
    · exact fun h => (h hd).elim
  · rw [ha d hd, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro g hg
    have hne : d ≠ g := fun h => hd (h.symm ▸ hg)
    simp [hne]

private theorem schattenFour_finset_sum_le {S : Type*} (s : Finset S)
    (F : S → Matrix A A ℂ) :
    schattenFour (∑ t ∈ s, F t) ≤ ∑ t ∈ s, schattenFour (F t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (schattenFour_add_le _ _).trans (add_le_add_left ih _)

/-- A single explicit bound, independent of all matrix and amplification sizes. -/
theorem finiteSectionSchur_l1_bound [DecidableEq G] (w : A → G) (a : G → ℂ)
    (s : Finset G) (ha : ∀ g, g ∉ s → a g = 0) (X : Matrix A A ℂ) :
    schattenFour (finiteSectionSchur w a X) ≤ (∑ g ∈ s, ‖a g‖) * schattenFour X := by
  rw [finiteSectionSchur_eq_sum w a s ha X]
  calc
    schattenFour (∑ g ∈ s, a g • groupDifferenceMask w g X) ≤
        ∑ g ∈ s, schattenFour (a g • groupDifferenceMask w g X) :=
      schattenFour_finset_sum_le _ _
    _ ≤ ∑ g ∈ s, ‖a g‖ * schattenFour X := by
      apply Finset.sum_le_sum
      intro g _
      rw [schattenFour_smul]
      exact mul_le_mul_of_nonneg_left (schattenFour_groupDifferenceMask_le w g X) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

end GroupSymbols

end Parcet.Recovery
