import Parcet.Analysis.IntegratedPairingLimit

noncomputable section
namespace Parcet.GroupTrace

open scoped BigOperators

universe uG uι
variable {G : Type uG} [Group G] [DecidableEq G]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

local instance : PartialOrder (groupVonNeumann G) :=
  CStarAlgebra.spectralOrder (groupVonNeumann G)
local instance : StarOrderedRing (groupVonNeumann G) :=
  CStarAlgebra.spectralOrderedRing (groupVonNeumann G)

set_option synthInstance.maxHeartbeats 200000

omit [DecidableEq G] in
/-- Recover the actual block operator from its represented matrix. -/
theorem representedMatrix_action_eq
    (T : matrixActionRange (G := G) (ι := ι)) :
    matrixAction (representedMatrix T) = (T : MatrixOperator G ι) := by
  change matrixActionCStarHom (CStarMatrix.ofMatrix (representedMatrix T)) = _
  simp only [representedMatrix]
  exact (matrixActionCStarEquiv (G := G) (ι := ι)).apply_symm_apply T
    |> congrArg Subtype.val

/-- Every diagonal vector state is bounded by the actual block operator norm. -/
theorem representedTrace_diagonal_bound
    (T : matrixActionRange (G := G) (ι := ι)) (i : ι) :
    ‖canonicalTrace (representedMatrix T i i)‖ ≤ ‖T‖ := by
  let ξ : GroupHilbert G := lp.single 2 (1 : G) (1 : ℂ)
  let v : MatrixHilbert G ι := matrixHilbertSingle i ξ
  have hξ : ‖ξ‖ = 1 := by
    dsimp [ξ]
    rw [lp.norm_single (by norm_num)]
    exact norm_one
  have hv : ‖v‖ = 1 := by
    simpa only [v, norm_matrixHilbertSingle] using hξ
  have he : canonicalTrace (representedMatrix T i i) =
      @inner ℂ _ _ v ((T : MatrixOperator G ι) v) := by
    rw [← representedMatrix_action_eq T]
    rw [canonicalTrace_eq_inner]
    change @inner ℂ _ _ ξ
      ((representedMatrix T i i : GroupOperator G) ξ) =
      @inner ℂ _ _ (matrixHilbertSingle i ξ)
        (matrixAction (representedMatrix T) (matrixHilbertSingle i ξ))
    rw [matrixHilbertSingle_inner_left, matrixAction_single_apply]
  rw [he]
  calc
    _ ≤ ‖v‖ * ‖(T : MatrixOperator G ι) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖(T : MatrixOperator G ι)‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((T : MatrixOperator G ι).le_opNorm v) (norm_nonneg _)
    _ = ‖T‖ := by rw [hv, one_mul, mul_one]; rfl

/-- The trace is a finite sum of bounded vector states, with its
unnormalized mass equal to the matrix size. -/
theorem representedTrace_norm_bound
    (T : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTrace T‖ ≤ (Fintype.card ι : ℝ) * ‖T‖ := by
  rw [representedTrace, matrixTrace_eq_sum]
  calc
    ‖∑ i, canonicalTrace (representedMatrix T i i)‖ ≤
        ∑ i, ‖canonicalTrace (representedMatrix T i i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖T‖ :=
      Finset.sum_le_sum (fun i _ => representedTrace_diagonal_bound T i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Continuous linear trace on the actual represented C-star algebra. -/
def representedTraceCLM :
    matrixActionRange (G := G) (ι := ι) →L[ℂ] ℂ :=
  (representedTraceLinear (G := G) (ι := ι)).mkContinuous
    (Fintype.card ι : ℝ) representedTrace_norm_bound

@[simp] theorem representedTraceCLM_apply
    (T : matrixActionRange (G := G) (ι := ι)) :
    representedTraceCLM T = representedTrace T := rfl

theorem representedTraceCLM_positive
    (T : matrixActionRange (G := G) (ι := ι)) :
    0 ≤ (representedTraceCLM (star T * T)).re := by
  rw [representedTraceCLM_apply, representedTrace_star_mul_self, Complex.ofReal_re]
  exact matrixCoefficientEnergy_nonneg _

set_option maxHeartbeats 2000000 in
theorem representedTraceCLM_cauchy_schwarz
    (T U : matrixActionRange (G := G) (ι := ι)) :
    ‖representedTraceCLM (G := G) (ι := ι) (T * U)‖ ≤
      Real.sqrt (representedTraceCLM (G := G) (ι := ι) (star T * T)).re *
      Real.sqrt (representedTraceCLM (G := G) (ι := ι) (star U * U)).re := by
  simp only [representedTraceCLM_apply]
  exact representedTrace_pairing_cauchy_schwarz (G := G) (ι := ι) T U

end Parcet.GroupTrace
