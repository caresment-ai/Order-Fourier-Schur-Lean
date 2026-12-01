import Parcet.Recovery.CanonicalSchurFourThirdNormComparison
import Parcet.Recovery.CanonicalSchurFourThirdIntertwining
import Parcet.Recovery.FiniteSchurCanonicalDuality

/-!
# Exact canonical cb norm of the actual global Schur multiplier at q=4/3

Complete finite matrix duality gives the reverse bound on each finite
corner. Actual Schatten norm recovery from these corners then proves
equality on the entire global operator carrier at every matrix level.
The resulting cb norm is the supremum of actual canonical map norms.
-/

noncomputable section
namespace Parcet.Recovery

attribute [local instance] Classical.propDecidable

variable {I A G : Type*} [Group G] [Fintype A] [DecidableEq A]

theorem finiteSectionSchur_fourThird_bound_by_canonical (e : A ↪ I)
    (w : I → G) (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty)
    (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ) :
    schattenFourThird (finiteSectionSchur (fun u : A × Fin n => w (e u.1)) a X) ≤
      ‖canonicalSchurFourThirdAmplification w a hne n‖ * schattenFourThird X := by
  have hlocal : ‖localSchurFourThirdAmplification (fun i => w (e i)) a (Fin n)‖ ≤
      ‖canonicalSchurFourThirdAmplification w a hne n‖ := by
    rw [← finiteSectionSchurFourThirdSandwich_opNorm_eq_schattenFourThird]
    exact finiteSectionSchurFourThirdSandwich_opNorm_le_canonical e w a hne n
  have h := (localSchurFourThirdAmplification (fun i => w (e i)) a (Fin n)).le_opNorm
    ((schattenFourThirdSpaceLinearEquiv (A := A × Fin n)).symm X)
  rw [schattenFourThirdSpace_norm_formula, schattenFourThirdSpace_norm_formula] at h
  exact h.trans (mul_le_mul_of_nonneg_right hlocal (schattenFourThird_nonneg X))

omit [Fintype A] [DecidableEq A] in
theorem operatorSchattenFourThirdSchur_opNorm_le_canonical (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    ‖operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne‖ ≤
      ‖canonicalSchurFourThirdAmplification w a hne n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  apply operatorSchattenFourThird_norm_le_of_base_corners n
  intro s
  rw [operatorSchattenFourThirdSchur_finiteMatrix]
  exact (finiteSectionSchur_fourThird_bound_by_canonical
    (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ I) w a hne n _).trans
      (mul_le_mul_of_nonneg_left (operatorSchattenFourThirdFiniteMatrix_norm_le _ T) (norm_nonneg _))

omit [Fintype A] [DecidableEq A] in
/-- Equality of actual map norms, while the vector norms remain distinct. -/
theorem canonicalSchurFourThirdAmplification_opNorm_eq (w : I → G) (a : G → ℂ)
    (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) (n : ℕ) :
    ‖canonicalSchurFourThirdAmplification w a hne n‖ =
      ‖operatorSchattenFourThirdSchur (fun u : I × Fin n => w u.1) a hne‖ :=
  le_antisymm (canonicalSchurFourThirdAmplification_opNorm_le w a hne n)
    (operatorSchattenFourThirdSchur_opNorm_le_canonical w a hne n)

omit [Fintype A] [DecidableEq A] in
theorem canonicalSchurFourThirdCbNorm_eq_operatorSchattenFourThirdSchurAmplifiedNorm
    (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    canonicalSchurFourThirdCbNorm a hne = operatorSchattenFourThirdSchurAmplifiedNorm a hne := by
  unfold canonicalSchurFourThirdCbNorm operatorSchattenFourThirdSchurAmplifiedNorm
  simp only [canonicalSchurFourThirdAmplification_opNorm_eq,
    operatorSchattenFourThirdSchurAmplification, id_eq]

omit [Fintype A] [DecidableEq A] in
/-- The independent canonical cb norm is exactly the existing finite-test norm. -/
theorem canonicalSchurFourThirdCbNorm_eq_finiteSchurFourThirdTestNorm
    (a : G → ℂ) (hne : (finiteSchurFourThirdUpperBounds a).Nonempty) :
    canonicalSchurFourThirdCbNorm a hne = finiteSchurFourThirdTestNorm a := by
  rw [canonicalSchurFourThirdCbNorm_eq_operatorSchattenFourThirdSchurAmplifiedNorm,
    operatorSchattenFourThirdSchurAmplifiedNorm_eq_finiteSchurFourThirdTestNorm]

end Parcet.Recovery
