import Parcet.Recovery.FiniteFourthOptimizationBound
import Parcet.Analysis.PositiveSquareRoot

/-!
# Actual optimized finite weights and both partial-trace margins

The scalar weights act only on the amplification index. Their existence,
positivity, normalization, common moment constant and vanishing error are
all consequences of the real compact optimization already proved.
-/

noncomputable section
namespace Parcet.Recovery

open Parcet.Analysis Parcet.GroupTrace
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] finiteMatrixCStarAlgebra
attribute [local instance] finiteFourthObjectiveOrder finiteFourthObjectiveStarOrder
  finiteFourthObjectiveSemigroup finiteFourthObjectiveNonUnitalSemiring
  finiteFourthObjectiveMonoid finiteFourthObjectiveStarMul

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

/-- Positive eighth-unit scalar weights give both actual finite fourth
margins and a common constant tending to the sandwich fourth power. -/
theorem exists_finiteFourth_optimized_weights [Nonempty ι]
    (Y : Matrix (A × ι) (A × ι) ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : Matrix ι ι ℂ, ∃ lam : ℝ,
      a.PosDef ∧ b.PosDef ∧ schattenEight a = 1 ∧ schattenEight b = 1 ∧
      0 < lam ∧
      (scalarPartialTrace
        ((scalarBlockSandwich (A := A) a b Y *
          star (scalarBlockSandwich (A := A) a b Y)) ^ 2) ≤ lam • a ^ 8) ∧
      (scalarPartialTrace
        ((star (scalarBlockSandwich (A := A) a b Y) *
          scalarBlockSandwich (A := A) a b Y) ^ 2) ≤ lam • b ^ 8) ∧
      lam ≤ schattenFourSandwichNorm Y ^ 4 +
        (ε / 2) * ‖finiteMatrixTraceCLM (σ := ι)‖ ^ 2 := by
  obtain ⟨C, hC, D, hD, hCpd, hDpd, hmax⟩ := exists_finiteFourth_regularized_max Y ε hε
  obtain ⟨heqL, heqR⟩ := finiteFourth_regularized_stationary_matrices
    Y C D ε hC hD hCpd hDpd hmax
  obtain ⟨hL, hR⟩ := finiteFourth_regularized_gradient_le Y C D ε hC hD hε.le heqL heqR
  obtain ⟨hmL, hmR⟩ := finiteFourthSandwich_margins_le Y C D hC.1.sqrt hD.1.sqrt
    (finiteFourthRegularizedLambda Y C D ε)
    hC.1.posSemidef_sqrt.isHermitian hD.1.posSemidef_sqrt.isHermitian
    hC.1.sqrt_mul_self hD.1.sqrt_mul_self hL hR
  exact ⟨hC.1.sqrt, hD.1.sqrt, finiteFourthRegularizedLambda Y C D ε,
    posSemidef_sqrt_posDef hC.1 hCpd, posSemidef_sqrt_posDef hD.1 hDpd,
    finitePositiveFourthSphere_schattenEight_sqrt hC,
    finitePositiveFourthSphere_schattenEight_sqrt hD,
    finiteFourthRegularizedLambda_pos Y C D ε hC hD hε, hmL, hmR,
    finiteFourthRegularizedLambda_le_sandwich Y hC hD ε hε.le⟩

end Parcet.Recovery
