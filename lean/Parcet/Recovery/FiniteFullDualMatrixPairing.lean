import Parcet.Recovery.FiniteL1MatrixPairing
import Parcet.Recovery.SchattenEightThirdBasic
import Parcet.Recovery.SchattenFourSandwich

/-!
# The full finite S4 dual with its literal bilinear density coordinates

The independently proved fractional S4/3 norm is the norm of the
bilinear trace functional, and every functional has a unique density.
Matrices of such functionals are genuine finite base blocks. The final
entry formula explicitly identifies transposed density coordinates with
the opposite amplification already used in the finite endpoint theory.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis
open scoped Matrix.L2OpNorm

variable {A ι κ : Type*} [Fintype A] [DecidableEq A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Literal bilinear trace on the entire finite S4 space. -/
def finiteSchattenFourBilinearFunctional (Y : Matrix A A ℂ) :
    NormedSpace.Dual ℂ (SchattenFourSpace A A) :=
  schattenFourTraceFunctional Y.conjTranspose

omit [DecidableEq A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem finiteSchattenFourBilinearFunctional_apply
    (Y : Matrix A A ℂ) (X : SchattenFourSpace A A) :
    finiteSchattenFourBilinearFunctional Y X = Matrix.trace (Y * schattenFourSpaceLinearEquiv X) := by
  rw [finiteSchattenFourBilinearFunctional, schattenFourTraceFunctional_apply,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.trace_mul_comm _ _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem finiteSchattenFourBilinearFunctional_norm (Y : Matrix A A ℂ) :
    ‖finiteSchattenFourBilinearFunctional Y‖ = schattenFourThird Y := by
  rw [finiteSchattenFourBilinearFunctional, schattenFourTraceFunctional_conjTranspose_norm,
    schattenFourTraceFunctional_norm]

/-- The bilinear density map is complex-linear. -/
def finiteSchattenFourBilinearLinear :
    Matrix A A ℂ →ₗ[ℂ] NormedSpace.Dual ℂ (SchattenFourSpace A A) where
  toFun := finiteSchattenFourBilinearFunctional
  map_add' Y Z := by
    ext X
    simp only [finiteSchattenFourBilinearFunctional_apply, Matrix.add_mul, Matrix.trace_add,
      ContinuousLinearMap.add_apply]
  map_smul' c Y := by
    ext X
    simp only [finiteSchattenFourBilinearFunctional_apply, Matrix.smul_mul, Matrix.trace_smul,
      ContinuousLinearMap.smul_apply, RingHom.id_apply]

omit [DecidableEq A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem finiteSchattenFourBilinearFunctional_bijective :
    Function.Bijective (finiteSchattenFourBilinearFunctional (A := A)) := by
  constructor
  · intro Y Z h
    have hstar := schattenFourTraceFunctional_injective h
    simpa only [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hstar
  · intro f
    obtain ⟨Y, hY⟩ := schattenFourTraceFunctional_surjective f
    refine ⟨Y.conjTranspose, ?_⟩
    simpa only [finiteSchattenFourBilinearFunctional, Matrix.conjTranspose_conjTranspose] using hY

/-- Every full finite functional is an actual bilinear matrix density. -/
def finiteSchattenFourBilinearEquiv :
    Matrix A A ℂ ≃ₗ[ℂ] NormedSpace.Dual ℂ (SchattenFourSpace A A) :=
  LinearEquiv.ofBijective finiteSchattenFourBilinearLinear finiteSchattenFourBilinearFunctional_bijective

omit [DecidableEq A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem finiteSchattenFourBilinearEquiv_apply (Y : Matrix A A ℂ) :
    finiteSchattenFourBilinearEquiv Y = finiteSchattenFourBilinearFunctional Y := rfl

/-- Full scalar Banach duality for the genuine finite S4/3 norm. -/
def finiteSchattenFourFullDualEquiv :
    SchattenFourThirdSpace A ≃ₗᵢ[ℂ] NormedSpace.Dual ℂ (SchattenFourSpace A A) where
  toLinearEquiv := schattenFourThirdSpaceLinearEquiv.trans finiteSchattenFourBilinearEquiv
  norm_map' Y := schattenFourTraceFunctional_conjTranspose_norm (schattenFourThirdSpaceLinearEquiv Y)

/-- The literal rearrangement of the base-first block indices. -/
def finiteBaseBlocksLinearEquiv :
    Matrix (A × ι) (A × ι) ℂ ≃ₗ[ℂ] Matrix ι ι (Matrix A A ℂ) where
  toFun := finiteBaseBlocks
  invFun Y u v := Y u.2 v.2 u.1 v.1
  left_inv _Y := rfl
  right_inv _Y := rfl
  map_add' _Y _Z := rfl
  map_smul' _c _Y := rfl

/-- Coordinates onto matrices over the entire scalar S4 dual. -/
def finiteSchattenFourFullDualCoordinates :
    Matrix (A × ι) (A × ι) ℂ ≃ₗ[ℂ]
      Matrix ι ι (NormedSpace.Dual ℂ (SchattenFourSpace A A)) :=
  finiteBaseBlocksLinearEquiv.trans
    (LinearEquiv.piCongrRight (fun _ : ι =>
      LinearEquiv.piCongrRight (fun _ : ι => finiteSchattenFourBilinearEquiv)))

omit [DecidableEq A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem finiteSchattenFourFullDualCoordinates_entry
    (Y : Matrix (A × ι) (A × ι) ℂ) (i j : ι) :
    finiteSchattenFourFullDualCoordinates Y i j =
      finiteSchattenFourBilinearFunctional (finiteBaseBlocks Y i j) := rfl

/-- One finite base block as an actual scalar S4 element. -/
def finiteSchattenFourEntryLinear (i j : κ) :
    SchattenFourSandwichSpace A κ →ₗ[ℂ] SchattenFourSpace A A where
  toFun X := schattenFourSpaceLinearEquiv.symm
    (finiteBaseBlocks (schattenFourSandwichSpaceLinearEquiv X) i j)
  map_add' _X _Y := rfl
  map_smul' _c _X := rfl

def finiteSchattenFourEntry (i j : κ) :
    SchattenFourSandwichSpace A κ →L[ℂ] SchattenFourSpace A A :=
  (finiteSchattenFourEntryLinear (A := A) i j).toContinuousLinearMap

/-- Ordinary entrywise amplification of an arbitrary full-dual matrix. -/
def finiteFullDualAmplification
    (Y : Matrix ι ι (NormedSpace.Dual ℂ (SchattenFourSpace A A))) :
    SchattenFourSandwichSpace A κ →L[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X u v := Y u.1 v.1 (finiteSchattenFourEntry u.2 v.2 X)
  map_add' X Z := by
    ext u v
    simp only [map_add, Matrix.add_apply]
  map_smul' c X := by
    ext u v
    simp only [map_smul, Matrix.smul_apply, RingHom.id_apply]
  cont := continuous_matrix fun u v =>
    (Y u.1 v.1).continuous.comp (finiteSchattenFourEntry u.2 v.2).continuous

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- Transposed density coordinates give exactly the pre-existing opposite trace map. -/
theorem finiteFullDualAmplification_transposed_coordinates
    (Y : Matrix (A × ι) (A × ι) ℂ) (X : SchattenFourSandwichSpace A κ) :
    finiteFullDualAmplification (κ := κ) (finiteSchattenFourFullDualCoordinates Y).transpose X =
      finiteL1EntryAmplification Y (schattenFourSandwichSpaceLinearEquiv X) := by
  ext u v
  change finiteSchattenFourBilinearFunctional (finiteBaseBlocks Y v.1 u.1)
    (finiteSchattenFourEntry u.2 v.2 X) = _
  rw [finiteSchattenFourBilinearFunctional_apply]
  rfl

end Parcet.Recovery
