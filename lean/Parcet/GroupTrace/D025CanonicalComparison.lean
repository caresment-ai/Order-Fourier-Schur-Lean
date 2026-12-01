import Parcet.GroupTrace.TracialCalderonFourier
import Parcet.Analysis.CalderonVanishingNorm
import Parcet.GroupTrace.TracialCalderonCoordinates
import Parcet.GroupTrace.TracialCalderonFullDual
import Parcet.GroupTrace.TraceDensityCanonicalEndpoint
import Parcet.Recovery.CanonicalSchurFourThirdEquality
import Parcet.Recovery.CanonicalSchurCoordinates
import Parcet.Recovery.CanonicalSchurFourThirdCoordinates

/-!
# D025 on the independent canonical matrix spaces

The p=4 Fourier norm is the supremum of genuine map norms on the full
independent Calderón quotients. The q=4/3 Fourier norm is the supremum
on the full scalar dual matrices; their norm is proved equal to the cb
supremum evaluated on those entire Calderón spaces. The bilinear trace
realization uses the opposite predual convention explicitly.

The Schur terms act on the complete global Schatten operator carriers
with the canonical finite-corner matrix norms. Their cb norms are proved
equal to the existing finite-test norms. Finite support supplies all
boundedness data. The final theorem has no interpolation, dual-range,
matrix-norm-compatibility, or Schur-boundedness assumption.

The independent quotient norm also agrees with the convention requiring
both endpoint boundaries to vanish at infinity, by
`calderonInterpolation_norm_lt_iff_vanishing`.
-/

noncomputable section
namespace Parcet.GroupTrace

open Parcet.Recovery

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Finite support constructs the bounded global canonical q Schur action. -/
noncomputable def freeBallCanonicalSchurFourThirdCbNorm (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) : ℝ :=
  canonicalSchurFourThirdCbNorm a (by
    rw [finiteSchurFourThirdUpperBounds_eq]
    exact ⟨finiteSchurTestNorm a, finiteSchurTestNorm_freeBall_mem N a ha⟩)

theorem freeBallCanonicalSchurFourThirdCbNorm_eq (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallCanonicalSchurFourThirdCbNorm N a ha = finiteSchurFourThirdTestNorm a :=
  canonicalSchurFourThirdCbNorm_eq_finiteSchurFourThirdTestNorm a _

/-- The full-dual matrix norm is the actual canonical norm by
`representedFullDualMatrixSpace_norm_eq_calderon`. -/
theorem d025_canonical_fourThird_comparison (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    representedFullDualFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) *
        freeBallCanonicalSchurFourThirdCbNorm N a ha := by
  rw [freeBallCanonicalSchurFourThirdCbNorm_eq]
  exact representedFullDualFourierCbNorm_le_globalSchur N a ha

/-- The two canonical global Schur cb norms agree by the proved full matrix duality. -/
theorem freeBallCanonicalSchurCbNorm_duality (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    freeBallCanonicalSchurFourThirdCbNorm N a ha = freeBallCanonicalSchurCbNorm N a ha := by
  rw [freeBallCanonicalSchurFourThirdCbNorm_eq, freeBallCanonicalSchurCbNorm_eq,
    finiteSchurFourThirdTestNorm_eq]

/-- D025 for p=4 and p=4/3, on the actual independent canonical matrix spaces. -/
theorem d025_canonical_comparison (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    (canonicalFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallCanonicalSchurCbNorm N a ha) ∧
    (representedFullDualFourierCbNorm N a ha ≤
      Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) * freeBallCanonicalSchurFourThirdCbNorm N a ha) :=
  ⟨d025_canonical_four_comparison N a ha, d025_canonical_fourThird_comparison N a ha⟩

end Parcet.GroupTrace
