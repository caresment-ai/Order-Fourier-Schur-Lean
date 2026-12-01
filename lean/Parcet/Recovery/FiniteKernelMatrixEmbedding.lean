import Parcet.Recovery.FiniteKernelSchattenFour
import Parcet.GroupTrace.UniformFiniteSchur

/-!
# Isometric finite matrix embeddings into the kernel completion

An injection of a finite index type into an arbitrary index type sends an
actual finite matrix to its finitely supported zero extension. Its norm is
exactly the original finite Schatten-four norm.
-/

noncomputable section

namespace Parcet.Recovery

variable {I A : Type*} [Fintype A]

def finiteKernelFromMatrix (e : A ↪ I) (X : Matrix A A ℂ) : FiniteKernel I :=
  Finsupp.embDomain (e.prodMap e)
    (Finsupp.equivFunOnFinite.symm (fun p : A × A => X p.1 p.2))

@[simp] theorem finiteKernelFromMatrix_apply (e : A ↪ I) (X : Matrix A A ℂ) (i j : A) :
    finiteKernelFromMatrix e X (e i, e j) = X i j :=
  Finsupp.embDomain_apply (e.prodMap e) _ (i, j)

theorem finiteKernelFromMatrix_zero_off (e : A ↪ I) (X : Matrix A A ℂ)
    (p : I × I) (hp : p ∉ Set.range (e.prodMap e)) :
    finiteKernelFromMatrix e X p = 0 :=
  Finsupp.embDomain_notin_range _ _ p hp

theorem finiteKernelFromMatrix_add (e : A ↪ I) (X Y : Matrix A A ℂ) :
    finiteKernelFromMatrix e (X + Y) = finiteKernelFromMatrix e X + finiteKernelFromMatrix e Y := by
  ext p
  by_cases hp : p ∈ Set.range (e.prodMap e)
  · obtain ⟨⟨i, j⟩, rfl⟩ := hp
    change finiteKernelFromMatrix e (X + Y) (e i, e j) =
      (finiteKernelFromMatrix e X + finiteKernelFromMatrix e Y) (e i, e j)
    simp only [Finsupp.add_apply, finiteKernelFromMatrix_apply, Matrix.add_apply]
  · simp only [Finsupp.add_apply, finiteKernelFromMatrix_zero_off e _ p hp, add_zero]

theorem finiteKernelFromMatrix_smul (e : A ↪ I) (c : ℂ) (X : Matrix A A ℂ) :
    finiteKernelFromMatrix e (c • X) = c • finiteKernelFromMatrix e X := by
  ext p
  by_cases hp : p ∈ Set.range (e.prodMap e)
  · obtain ⟨⟨i, j⟩, rfl⟩ := hp
    change finiteKernelFromMatrix e (c • X) (e i, e j) =
      (c • finiteKernelFromMatrix e X) (e i, e j)
    simp only [Finsupp.smul_apply, finiteKernelFromMatrix_apply, Matrix.smul_apply]
  · simp only [Finsupp.smul_apply, finiteKernelFromMatrix_zero_off e _ p hp, smul_zero]

def finiteKernelMatrixRange (e : A ↪ I) : Finset I := by
  classical
  exact Finset.univ.image e

theorem finiteKernelFromMatrix_supported (e : A ↪ I) (X : Matrix A A ℂ) :
    FiniteKernelSupported (finiteKernelFromMatrix e X) (finiteKernelMatrixRange e) := by
  classical
  intro i j hij
  have hp : (i, j) ∈ Set.range (e.prodMap e) := by
    by_contra hp
    exact hij (finiteKernelFromMatrix_zero_off e X (i, j) hp)
  obtain ⟨⟨k, l⟩, hkl⟩ := hp
  cases hkl
  exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩⟩

def finiteKernelMatrixRangeEquiv (e : A ↪ I) : A ≃ finiteKernelMatrixRange e := by
  classical
  refine Equiv.ofBijective
    (fun i => ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact e.injective (congrArg Subtype.val hij)
  · intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    exact ⟨j, Subtype.ext hj⟩

theorem finiteKernelFromMatrix_fourNorm (e : A ↪ I) (X : Matrix A A ℂ) :
    finiteKernelFourNorm (finiteKernelFromMatrix e X) = schattenFour X := by
  classical
  rw [finiteKernelFourNorm_eq _ (finiteKernelMatrixRange e) (finiteKernelFromMatrix_supported e X)]
  have he := schattenFour_equiv_reindex (finiteKernelMatrixRangeEquiv e)
    (finiteKernelMatrix (finiteKernelMatrixRange e) (finiteKernelFromMatrix e X))
  have hm : (fun i j =>
      finiteKernelMatrix (finiteKernelMatrixRange e) (finiteKernelFromMatrix e X)
        (finiteKernelMatrixRangeEquiv e i) (finiteKernelMatrixRangeEquiv e j)) = X := by
    ext i j
    exact finiteKernelFromMatrix_apply e X i j
  rw [hm] at he
  exact he.symm

def finiteKernelSchattenFourEmbedding (e : A ↪ I) :
    SchattenFourSpace A A →ₗᵢ[ℂ] FiniteKernelSchattenFour I where
  toFun X := finiteKernelSchattenFourLinearEquiv.symm
    (finiteKernelFromMatrix e (schattenFourSpaceLinearEquiv X))
  map_add' X Y := by
    apply finiteKernelSchattenFourLinearEquiv.injective
    exact finiteKernelFromMatrix_add e _ _
  map_smul' c X := by
    apply finiteKernelSchattenFourLinearEquiv.injective
    exact finiteKernelFromMatrix_smul e c _
  norm_map' X := finiteKernelFromMatrix_fourNorm e (schattenFourSpaceLinearEquiv X)

def kernelSchattenFourFiniteEmbedding (e : A ↪ I) :
    SchattenFourSpace A A →ₗᵢ[ℂ] KernelSchattenFourCompletion I :=
  UniformSpace.Completion.toComplₗᵢ.comp (finiteKernelSchattenFourEmbedding e)

theorem kernelSchattenFourInclusion_fromMatrix_norm (e : A ↪ I) (X : Matrix A A ℂ) :
    ‖kernelSchattenFourInclusion (finiteKernelFromMatrix e X)‖ = schattenFour X := by
  rw [kernelSchattenFourInclusion_norm, finiteKernelFromMatrix_fourNorm]

end Parcet.Recovery
