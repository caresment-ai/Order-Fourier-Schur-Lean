import Parcet.Recovery.SchattenFourCompression
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.Normed.Module.Completion

/-!
# The fourth norm on finitely supported scalar kernels

The core consists of actual finitely supported matrices on an arbitrary index
type. Its norm is the finite Schatten-four norm on the union of the row and
column supports. Zero-extension isometries prove independence of the finite
containing set. The Banach space below is the completion of this concrete core;
no separate realization by compact operators is asserted.
-/

noncomputable section

namespace Parcet.Recovery

variable {I : Type*}

abbrev FiniteKernel (I : Type*) := (I × I) →₀ ℂ

def finiteKernelCoordinates (X : FiniteKernel I) : Finset I := by
  classical
  exact X.support.image Prod.fst ∪ X.support.image Prod.snd

def FiniteKernelSupported (X : FiniteKernel I) (s : Finset I) : Prop :=
  ∀ i j, X (i, j) ≠ 0 → i ∈ s ∧ j ∈ s

theorem finiteKernelSupported_coordinates (X : FiniteKernel I) :
    FiniteKernelSupported X (finiteKernelCoordinates X) := by
  classical
  intro i j hij
  have hmem := Finsupp.mem_support_iff.mpr hij
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩)⟩

theorem FiniteKernelSupported.mono {X : FiniteKernel I} {s t : Finset I}
    (hX : FiniteKernelSupported X s) (hst : s ⊆ t) : FiniteKernelSupported X t := by
  intro i j hij
  exact ⟨hst (hX i j hij).1, hst (hX i j hij).2⟩

theorem FiniteKernelSupported.coordinates_subset {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) : finiteKernelCoordinates X ⊆ s := by
  classical
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hi
    exact (hX j k (Finsupp.mem_support_iff.mp hjk)).1
  · obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hi
    exact (hX j k (Finsupp.mem_support_iff.mp hjk)).2

theorem FiniteKernelSupported.add {X Y : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) (hY : FiniteKernelSupported Y s) :
    FiniteKernelSupported (X + Y) s := by
  intro i j hij
  by_cases hx : X (i, j) = 0
  · exact hY i j (by simpa only [Finsupp.add_apply, hx, zero_add] using hij)
  · exact hX i j hx

theorem FiniteKernelSupported.smul {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) (c : ℂ) : FiniteKernelSupported (c • X) s := by
  intro i j hij
  apply hX i j
  intro hx
  exact hij (by simp [hx])

theorem FiniteKernelSupported.zero_off_row {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) (i j : I) (hi : i ∉ s) : X (i, j) = 0 := by
  by_contra h
  exact hi (hX i j h).1

theorem FiniteKernelSupported.zero_off_column {X : FiniteKernel I} {s : Finset I}
    (hX : FiniteKernelSupported X s) (i j : I) (hj : j ∉ s) : X (i, j) = 0 := by
  by_contra h
  exact hj (hX i j h).2

def finiteKernelMatrix (s : Finset I) (X : FiniteKernel I) : Matrix s s ℂ :=
  fun i j => X (i, j)

def finiteKernelSetEmbedding {s t : Finset I} (hst : s ⊆ t) : s ↪ t where
  toFun i := ⟨i, hst i.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : t => (z : I)) h)

theorem finiteKernelMatrix_zeroExtend {X : FiniteKernel I} {s t : Finset I}
    (hX : FiniteKernelSupported X s) (hst : s ⊆ t) :
    finiteKernelMatrix t X =
      schattenZeroExtend (finiteKernelSetEmbedding hst) (finiteKernelSetEmbedding hst)
        (finiteKernelMatrix s X) := by
  classical
  let e := finiteKernelSetEmbedding hst
  ext i j
  by_cases hi : (i : I) ∈ s
  · by_cases hj : (j : I) ∈ s
    · have heI : e ⟨i, hi⟩ = i := Subtype.ext rfl
      have heJ : e ⟨j, hj⟩ = j := Subtype.ext rfl
      simpa only [heI, heJ] using
        (schattenZeroExtend_apply e e (finiteKernelMatrix s X) ⟨i, hi⟩ ⟨j, hj⟩).symm
    · have hj' : ¬ ∃ z, e z = j := by
        rintro ⟨z, hz⟩
        exact hj (by simpa only [← hz] using z.property)
      exact (hX.zero_off_column i j hj).trans
        (schattenZeroExtend_zero_off_column e e (finiteKernelMatrix s X) i j hj').symm
  · have hi' : ¬ ∃ z, e z = i := by
      rintro ⟨z, hz⟩
      exact hi (by simpa only [← hz] using z.property)
    exact (hX.zero_off_row i j hi).trans
      (schattenZeroExtend_zero_off_row e e (finiteKernelMatrix s X) i hi' j).symm

def finiteKernelFourNorm (X : FiniteKernel I) : ℝ :=
  schattenFour (finiteKernelMatrix (finiteKernelCoordinates X) X)

theorem finiteKernelFourNorm_eq (X : FiniteKernel I) (s : Finset I)
    (hX : FiniteKernelSupported X s) :
    finiteKernelFourNorm X = schattenFour (finiteKernelMatrix s X) := by
  rw [finiteKernelMatrix_zeroExtend (finiteKernelSupported_coordinates X)
    hX.coordinates_subset, schattenFour_schattenZeroExtend]
  rfl

theorem finiteKernelFourNorm_nonneg (X : FiniteKernel I) : 0 ≤ finiteKernelFourNorm X :=
  schattenFour_nonneg _

theorem finiteKernelFourNorm_smul (c : ℂ) (X : FiniteKernel I) :
    finiteKernelFourNorm (c • X) = ‖c‖ * finiteKernelFourNorm X := by
  rw [finiteKernelFourNorm_eq _ (finiteKernelCoordinates X)
    ((finiteKernelSupported_coordinates X).smul c)]
  exact schattenFour_smul c (finiteKernelMatrix (finiteKernelCoordinates X) X)

theorem finiteKernelFourNorm_add_le (X Y : FiniteKernel I) :
    finiteKernelFourNorm (X + Y) ≤ finiteKernelFourNorm X + finiteKernelFourNorm Y := by
  classical
  let s := finiteKernelCoordinates X ∪ finiteKernelCoordinates Y
  have hX : FiniteKernelSupported X s :=
    (finiteKernelSupported_coordinates X).mono Finset.subset_union_left
  have hY : FiniteKernelSupported Y s :=
    (finiteKernelSupported_coordinates Y).mono Finset.subset_union_right
  rw [finiteKernelFourNorm_eq _ s (hX.add hY), finiteKernelFourNorm_eq _ s hX,
    finiteKernelFourNorm_eq _ s hY]
  exact schattenFour_add_le (finiteKernelMatrix s X) (finiteKernelMatrix s Y)

theorem finiteKernelFourNorm_eq_zero_iff (X : FiniteKernel I) :
    finiteKernelFourNorm X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro h
    have hm := (schattenFour_eq_zero_iff _).mp h
    ext p
    by_contra hp
    have hs := finiteKernelSupported_coordinates X p.1 p.2 hp
    exact hp (congrFun (congrFun hm ⟨p.1, hs.1⟩) ⟨p.2, hs.2⟩)
  · rintro rfl
    exact (schattenFour_eq_zero_iff _).mpr rfl

abbrev FiniteKernelSchattenFour (I : Type*) := WithLp 4 (FiniteKernel I)

instance finiteKernelSchattenFourNorm : Norm (FiniteKernelSchattenFour I) where
  norm X := finiteKernelFourNorm ((WithLp.equiv 4 (FiniteKernel I)) X)

private def finiteKernelSchattenFourNormCore : NormedSpace.Core ℂ (FiniteKernelSchattenFour I) where
  norm_nonneg X := finiteKernelFourNorm_nonneg ((WithLp.equiv 4 (FiniteKernel I)) X)
  norm_smul c X := finiteKernelFourNorm_smul c ((WithLp.equiv 4 (FiniteKernel I)) X)
  norm_triangle X Y := finiteKernelFourNorm_add_le
    ((WithLp.equiv 4 (FiniteKernel I)) X) ((WithLp.equiv 4 (FiniteKernel I)) Y)
  norm_eq_zero_iff X := finiteKernelFourNorm_eq_zero_iff ((WithLp.equiv 4 (FiniteKernel I)) X)

instance finiteKernelSchattenFourNormedAddCommGroup : NormedAddCommGroup (FiniteKernelSchattenFour I) :=
  NormedAddCommGroup.ofCore (finiteKernelSchattenFourNormCore (I := I))

instance finiteKernelSchattenFourNormedSpace : NormedSpace ℂ (FiniteKernelSchattenFour I) :=
  NormedSpace.ofCore (finiteKernelSchattenFourNormCore (I := I))

def finiteKernelSchattenFourLinearEquiv : FiniteKernelSchattenFour I ≃ₗ[ℂ] FiniteKernel I where
  toEquiv := WithLp.equiv 4 (FiniteKernel I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteKernelSchattenFour_ofKernel_norm (X : FiniteKernel I) :
    ‖finiteKernelSchattenFourLinearEquiv.symm X‖ = finiteKernelFourNorm X := rfl

abbrev KernelSchattenFourCompletion (I : Type*) := UniformSpace.Completion (FiniteKernelSchattenFour I)

theorem kernelSchattenFourCompletion_complete (I : Type*) :
    CompleteSpace (KernelSchattenFourCompletion I) := inferInstance

def kernelSchattenFourInclusion (X : FiniteKernel I) : KernelSchattenFourCompletion I :=
  (finiteKernelSchattenFourLinearEquiv.symm X : KernelSchattenFourCompletion I)

theorem kernelSchattenFourInclusion_norm (X : FiniteKernel I) :
    ‖kernelSchattenFourInclusion X‖ = finiteKernelFourNorm X := by
  rw [kernelSchattenFourInclusion, UniformSpace.Completion.norm_coe]
  rfl

end Parcet.Recovery
