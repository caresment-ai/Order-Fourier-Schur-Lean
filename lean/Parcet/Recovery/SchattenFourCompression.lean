import Parcet.Recovery.SchattenFourSpace
import Parcet.Recovery.SchurFiniteSections

/-!
# Finite Schatten-four compression and zero extension

Restriction along injections is contractive in the concrete Schatten-four
norm. Extension by zero is isometric. These maps also intertwine the
finite-section group Schur multipliers. The results concern actual finite
Schatten spaces; they do not identify an operator-space matrix norm.
-/

noncomputable section

namespace Parcet.Recovery

open scoped BigOperators

section FiniteSums

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem sum_comp_embedding_le (e : A ↪ B) (f : B → ℝ)
    (hf : ∀ b, 0 ≤ f b) : (∑ a, f (e a)) ≤ ∑ b, f b := by
  classical
  calc
    (∑ a, f (e a)) = ∑ b ∈ Finset.univ.image e, f b := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => e.injective h
    _ ≤ ∑ b, f b := Finset.sum_le_univ_sum_of_nonneg hf

private theorem sum_comp_embedding_eq {R : Type*} [AddCommMonoid R]
    (e : A ↪ B) (f : B → R) (hf : ∀ b, (¬ ∃ a, e a = b) → f b = 0) :
    (∑ a, f (e a)) = ∑ b, f b := by
  classical
  calc
    (∑ a, f (e a)) = ∑ b ∈ Finset.univ.image e, f b := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => e.injective h
    _ = ∑ b, f b := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      apply hf
      simpa using hb

end FiniteSums

section Compression

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem fourthMoment_row_restrict_le (e : A ↪ B) (X : Matrix B C ℂ) :
    fourthMoment (fun i j => X (e i) j) ≤ fourthMoment X := by
  have hgram (i j : A) :
      rowGram (fun u v => X (e u) v) i j = rowGram X (e i) (e j) := rfl
  simp only [fourthMoment, hgram]
  calc
    (∑ i : A, ∑ j : A, Complex.normSq (rowGram X (e i) (e j))) ≤
        ∑ i : A, ∑ j : B, Complex.normSq (rowGram X (e i) j) := by
      apply Finset.sum_le_sum
      intro i _
      exact sum_comp_embedding_le e _ (fun j => Complex.normSq_nonneg _)
    _ ≤ ∑ i : B, ∑ j : B, Complex.normSq (rowGram X i j) := by
      apply sum_comp_embedding_le e (fun i => ∑ j : B, Complex.normSq (rowGram X i j))
      intro i
      exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)

theorem schattenFour_row_restrict_le (e : A ↪ B) (X : Matrix B C ℂ) :
    schattenFour (fun i j => X (e i) j) ≤ schattenFour X :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (fourthMoment_row_restrict_le e X))

theorem schattenFour_column_restrict_le (e : C ↪ D) (X : Matrix B D ℂ) :
    schattenFour (fun i j => X i (e j)) ≤ schattenFour X := by
  have h := schattenFour_row_restrict_le e X.conjTranspose
  have he : (fun i j => X.conjTranspose (e i) j) =
      Matrix.conjTranspose (fun i j => X i (e j) : Matrix B C ℂ) := rfl
  rw [he, schattenFour_conjTranspose, schattenFour_conjTranspose] at h
  exact h

/-- Rectangular compression along two finite embeddings loses no constant. -/
theorem schattenFour_submatrix_le (e : A ↪ B) (f : C ↪ D) (X : Matrix B D ℂ) :
    schattenFour (X.submatrix e f) ≤ schattenFour X := by
  exact (schattenFour_row_restrict_le e (fun i j => X i (f j))).trans
    (schattenFour_column_restrict_le f X)

end Compression

section ZeroExtension

variable {A B C D : Type*}

/-- Extend rows by zero along an embedding, without choosing a default row. -/
def schattenRowExtend (e : A ↪ B) (X : Matrix A C ℂ) : Matrix B C ℂ :=
  fun i j => Function.extend e (fun a => X a j) (fun _ => 0) i

@[simp] theorem schattenRowExtend_apply (e : A ↪ B) (X : Matrix A C ℂ)
    (i : A) (j : C) : schattenRowExtend e X (e i) j = X i j :=
  e.injective.extend_apply _ _ i

theorem schattenRowExtend_zero_off (e : A ↪ B) (X : Matrix A C ℂ)
    (i : B) (hi : ¬ ∃ a, e a = i) (j : C) : schattenRowExtend e X i j = 0 :=
  Function.extend_apply' _ _ i hi

/-- Column extension is row extension of the conjugate transpose. -/
def schattenColumnExtend (e : C ↪ D) (X : Matrix A C ℂ) : Matrix A D ℂ :=
  (schattenRowExtend e X.conjTranspose).conjTranspose

@[simp] theorem schattenColumnExtend_apply (e : C ↪ D) (X : Matrix A C ℂ)
    (i : A) (j : C) : schattenColumnExtend e X i (e j) = X i j := by
  simp [schattenColumnExtend, Matrix.conjTranspose_apply]

theorem schattenColumnExtend_zero_off (e : C ↪ D) (X : Matrix A C ℂ)
    (i : A) (j : D) (hj : ¬ ∃ c, e c = j) : schattenColumnExtend e X i j = 0 := by
  simp [schattenColumnExtend, Matrix.conjTranspose_apply, schattenRowExtend_zero_off e _ j hj]

/-- Zero extension into a larger rectangular matrix. -/
def schattenZeroExtend (e : A ↪ B) (f : C ↪ D) (X : Matrix A C ℂ) : Matrix B D ℂ :=
  schattenRowExtend e (schattenColumnExtend f X)

@[simp] theorem schattenZeroExtend_apply (e : A ↪ B) (f : C ↪ D)
    (X : Matrix A C ℂ) (i : A) (j : C) :
    schattenZeroExtend e f X (e i) (f j) = X i j := by
  simp [schattenZeroExtend]

@[simp] theorem schattenZeroExtend_submatrix (e : A ↪ B) (f : C ↪ D)
    (X : Matrix A C ℂ) : (schattenZeroExtend e f X).submatrix e f = X := by
  ext i j
  exact schattenZeroExtend_apply e f X i j

theorem schattenZeroExtend_zero_off_row (e : A ↪ B) (f : C ↪ D)
    (X : Matrix A C ℂ) (i : B) (hi : ¬ ∃ a, e a = i) (j : D) :
    schattenZeroExtend e f X i j = 0 :=
  schattenRowExtend_zero_off e _ i hi j

theorem schattenZeroExtend_zero_off_column (e : A ↪ B) (f : C ↪ D)
    (X : Matrix A C ℂ) (i : B) (j : D) (hj : ¬ ∃ c, f c = j) :
    schattenZeroExtend e f X i j = 0 := by
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    exact (schattenRowExtend_apply e _ a j).trans
      (schattenColumnExtend_zero_off f X a j hj)
  · exact schattenZeroExtend_zero_off_row e f X i hi j

theorem schattenZeroExtend_add (e : A ↪ B) (f : C ↪ D) (X Y : Matrix A C ℂ) :
    schattenZeroExtend e f (X + Y) = schattenZeroExtend e f X + schattenZeroExtend e f Y := by
  ext i j
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ c, f c = j
    · obtain ⟨c, rfl⟩ := hj
      simp
    · simp [schattenZeroExtend_zero_off_column e f _ (e a) j hj]
  · simp [schattenZeroExtend_zero_off_row e f _ i hi j]

theorem schattenZeroExtend_smul (e : A ↪ B) (f : C ↪ D) (c : ℂ) (X : Matrix A C ℂ) :
    schattenZeroExtend e f (c • X) = c • schattenZeroExtend e f X := by
  ext i j
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ d, f d = j
    · obtain ⟨d, rfl⟩ := hj
      simp
    · simp [schattenZeroExtend_zero_off_column e f _ (e a) j hj]
  · simp [schattenZeroExtend_zero_off_row e f _ i hi j]

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem fourthMoment_schattenRowExtend (e : A ↪ B) (X : Matrix A C ℂ) :
    fourthMoment (schattenRowExtend e X) = fourthMoment X := by
  have hgram (i j : A) : rowGram (schattenRowExtend e X) (e i) (e j) =
      rowGram X i j := by
    simp [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hleft (i : B) (hi : ¬ ∃ a, e a = i) (j : B) :
      rowGram (schattenRowExtend e X) i j = 0 := by
    simp [rowGram, Matrix.mul_apply, schattenRowExtend_zero_off e X i hi]
  have hright (i : B) (j : B) (hj : ¬ ∃ a, e a = j) :
      rowGram (schattenRowExtend e X) i j = 0 := by
    simp [rowGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
      schattenRowExtend_zero_off e X j hj]
  symm
  simp only [fourthMoment]
  calc
    (∑ i : A, ∑ j : A, Complex.normSq (rowGram X i j)) =
        ∑ i : A, ∑ j : B, Complex.normSq (rowGram (schattenRowExtend e X) (e i) j) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← hgram]
      apply sum_comp_embedding_eq e (fun j =>
        Complex.normSq (rowGram (schattenRowExtend e X) (e i) j))
      intro j hj
      simp [hright _ j hj]
    _ = ∑ i : B, ∑ j : B, Complex.normSq (rowGram (schattenRowExtend e X) i j) := by
      apply sum_comp_embedding_eq e (fun i =>
        ∑ j : B, Complex.normSq (rowGram (schattenRowExtend e X) i j))
      intro i hi
      simp [hleft i hi]

theorem schattenFour_schattenRowExtend (e : A ↪ B) (X : Matrix A C ℂ) :
    schattenFour (schattenRowExtend e X) = schattenFour X := by
  simp only [schattenFour, fourthMoment_schattenRowExtend]

theorem schattenFour_schattenColumnExtend (e : C ↪ D) (X : Matrix A C ℂ) :
    schattenFour (schattenColumnExtend e X) = schattenFour X := by
  rw [schattenColumnExtend, schattenFour_conjTranspose, schattenFour_schattenRowExtend,
    schattenFour_conjTranspose]

/-- Zero extension preserves exactly the actual Schatten-four norm. -/
theorem schattenFour_schattenZeroExtend (e : A ↪ B) (f : C ↪ D)
    (X : Matrix A C ℂ) : schattenFour (schattenZeroExtend e f X) = schattenFour X := by
  rw [schattenZeroExtend, schattenFour_schattenRowExtend, schattenFour_schattenColumnExtend]

end ZeroExtension

section BundledMaps

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The concrete compression as a complex-linear contraction. -/
def schattenFourCompression (e : A ↪ B) (f : C ↪ D) :
    SchattenFourSpace B D →L[ℂ] SchattenFourSpace A C :=
  LinearMap.mkContinuous
    { toFun := fun X => schattenFourSpaceLinearEquiv.symm
        ((schattenFourSpaceLinearEquiv X).submatrix e f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun X => by
      simpa only [schattenFourSpace_ofMatrix_norm, schattenFourSpace_norm, one_mul] using
        schattenFour_submatrix_le e f (schattenFourSpaceLinearEquiv X))

theorem schattenFourCompression_opNorm_le (e : A ↪ B) (f : C ↪ D) :
    ‖schattenFourCompression e f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  change schattenFour ((schattenFourSpaceLinearEquiv X).submatrix e f) ≤ _
  simpa only [schattenFourSpace_norm, one_mul] using
    schattenFour_submatrix_le e f (schattenFourSpaceLinearEquiv X)

/-- Zero extension as an actual complex-linear isometry of finite Schatten spaces. -/
def schattenFourZeroExtension (e : A ↪ B) (f : C ↪ D) :
    SchattenFourSpace A C →ₗᵢ[ℂ] SchattenFourSpace B D where
  toFun X := schattenFourSpaceLinearEquiv.symm
    (schattenZeroExtend e f (schattenFourSpaceLinearEquiv X))
  map_add' X Y := by
    apply schattenFourSpaceLinearEquiv.injective
    exact schattenZeroExtend_add e f _ _
  map_smul' c X := by
    apply schattenFourSpaceLinearEquiv.injective
    exact schattenZeroExtend_smul e f c _
  norm_map' X := schattenFour_schattenZeroExtend e f _

/-- Compression is a left inverse to the zero-extension isometry. -/
theorem schattenFourCompression_zeroExtension (e : A ↪ B) (f : C ↪ D)
    (X : SchattenFourSpace A C) :
    schattenFourCompression e f (schattenFourZeroExtension e f X) = X := by
  apply schattenFourSpaceLinearEquiv.injective
  exact schattenZeroExtend_submatrix e f _

end BundledMaps

section SchurNaturality

variable {G A B : Type*} [Group G]

theorem finiteSectionSchur_submatrix (e : A ↪ B) (w : B → G) (a : G → ℂ)
    (X : Matrix B B ℂ) :
    (finiteSectionSchur w a X).submatrix e e =
      finiteSectionSchur (fun i => w (e i)) a (X.submatrix e e) := rfl

/-- The zero-extension isometry intertwines the compressed and ambient Schur maps. -/
theorem finiteSectionSchur_zeroExtend (e : A ↪ B) (w : B → G) (a : G → ℂ)
    (X : Matrix A A ℂ) :
    finiteSectionSchur w a (schattenZeroExtend e e X) =
      schattenZeroExtend e e (finiteSectionSchur (fun i => w (e i)) a X) := by
  ext i j
  by_cases hi : ∃ u, e u = i
  · obtain ⟨u, rfl⟩ := hi
    by_cases hj : ∃ v, e v = j
    · obtain ⟨v, rfl⟩ := hj
      simp [finiteSectionSchur]
    · simp [finiteSectionSchur, schattenZeroExtend_zero_off_column e e _ (e u) j hj]
  · simp [finiteSectionSchur, schattenZeroExtend_zero_off_row e e _ i hi j]

variable [Fintype A] [Fintype B]

/-- Any ambient Schur bound restricts to a finite corner with the same constant. -/
theorem finiteSectionSchur_bound_of_embedding (e : A ↪ B) (w : B → G)
    (a : G → ℂ) (D : ℝ)
    (hD : ∀ X : Matrix B B ℂ, schattenFour (finiteSectionSchur w a X) ≤ D * schattenFour X)
    (X : Matrix A A ℂ) :
    schattenFour (finiteSectionSchur (fun i => w (e i)) a X) ≤ D * schattenFour X := by
  have h := hD (schattenZeroExtend e e X)
  rw [finiteSectionSchur_zeroExtend, schattenFour_schattenZeroExtend,
    schattenFour_schattenZeroExtend] at h
  exact h

end SchurNaturality

section ScalarAmplificationNaturality

variable {G A ι κ : Type*} [Group G] [Fintype ι]

/-- Multiplication on the amplification coordinate by scalar matrices.
The group-label coordinate is unchanged. -/
def scalarBlockSandwich (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) : Matrix (A × κ) (A × κ) ℂ :=
  fun u v => ∑ i, ∑ j, L u.2 i * X (u.1, i) (v.1, j) * R j v.2

/-- Actual Schur amplifications commute with scalar left/right matrix actions.
This is the algebraic naturality needed for sandwich descriptions of matrix
norms; no claim about a canonical operator-space norm is made here. -/
theorem finiteSectionSchur_scalarBlockSandwich
    (w : A → G) (a : G → ℂ) (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    (X : Matrix (A × ι) (A × ι) ℂ) :
    finiteSectionSchur (fun u : A × κ => w u.1) a (scalarBlockSandwich L R X) =
      scalarBlockSandwich L R (finiteSectionSchur (fun u : A × ι => w u.1) a X) := by
  ext u v
  simp only [finiteSectionSchur, scalarBlockSandwich, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end ScalarAmplificationNaturality

end Parcet.Recovery
