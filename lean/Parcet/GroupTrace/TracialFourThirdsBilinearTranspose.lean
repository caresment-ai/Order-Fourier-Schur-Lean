import Parcet.GroupTrace.TracialBilinearNorming
import Parcet.GroupTrace.RepresentedScalarSandwich

/-!
# Fourier transposition for the actual bilinear completed trace pairing

Adjoint reverses the group Fourier index. Consequently the transpose under
the bilinear pairing `τ(Y * X)` has symbol `g ↦ a(g⁻¹)`. This differs from
the conjugated symbol arising from the sesquilinear pairing `τ(Y* * X)`.

The identities below hold on the actual completed tracial spaces. They do
not identify the Banach transpose with an operator-space adjoint or assert
that a partial matrix transpose is isometric.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Analysis Parcet.Recovery

section Coefficients

variable {G ι κ : Type*} [Group G]

/-- Adjoint exchanges matrix indices as well as inverting the group index. -/
theorem matrixFourierCoefficient_conjTranspose
    (X : Matrix ι κ (groupVonNeumann G)) (g : G) :
    matrixFourierCoefficient X.conjTranspose g =
      (matrixFourierCoefficient X g⁻¹).conjTranspose := by
  ext i j
  exact fourierCoefficient_star (X j i) g

theorem matrixFourierCoefficient_star
    (X : Matrix ι ι (groupVonNeumann G)) (g : G) :
    matrixFourierCoefficient (star X) g =
      (matrixFourierCoefficient X g⁻¹).conjTranspose :=
  matrixFourierCoefficient_conjTranspose X g

end Coefficients

section MatrixPairing

variable {G ι κ : Type*} [Group G] [Fintype ι] [Fintype κ]

/-- Trace duality exchanges the two matrix indices. This is an algebraic
identity, and does not assert norm invariance of partial transposition. -/
theorem matrixTrace_mul_eq_sum_entries
    (Y : Matrix ι κ (groupVonNeumann G)) (X : Matrix κ ι (groupVonNeumann G)) :
    matrixTrace (Y * X) = ∑ i, ∑ j, canonicalTrace (Y i j * X j i) := by
  rw [matrixTrace_eq_sum]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact map_sum (canonicalTraceLinear (G := G)) (fun j => Y i j * X j i) Finset.univ

variable [DecidableEq G] [DecidableEq ι]

/-- The completed trace embedding restricts to the actual crossed-index
matrix pairing, rather than a silently substituted parallel pairing. -/
theorem representedTracialFourThirdsTraceMap_inclusion_matrix_pairing
    (Y X : matrixActionRange (G := G) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := G) (ι := ι)
        (representedTracialFourThirdsInclusion Y) (representedTracialL4Inclusion X) =
      ∑ i, ∑ j, canonicalTrace
        (representedMatrix Y i j * representedMatrix X j i) := by
  rw [representedTracialFourThirdsTraceMap_inclusion_apply, representedTrace,
    representedMatrix_mul, matrixTrace_mul_eq_sum_entries]

end MatrixPairing

section FourierTranspose

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] in
/-- Word balls are invariant under inversion. -/
theorem freeBallSymbol_inverse_support
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ∀ g, N < g.toWord.length → a g⁻¹ = 0 := by
  intro g hg
  apply ha g⁻¹
  simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hg

/-- The supported Fourier action has its literal adjoint covariance. -/
theorem representedFreeSymbolOutput_star
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    star (representedFreeSymbolOutput N a Y) =
      representedFreeSymbolOutput N (fun g => star (a g⁻¹)) (star Y) := by
  have hb : ∀ g, N < g.toWord.length → star (a g⁻¹) = 0 := by
    intro g hg
    rw [freeBallSymbol_inverse_support N a ha g hg, star_zero]
  apply representedMatrix_injective
  apply matrixFourierCoefficient_ext
  intro g
  rw [representedMatrix_star, matrixFourierCoefficient_star,
    representedFreeSymbolOutput_coefficient N a ha Y,
    representedFreeSymbolOutput_coefficient N (fun g => star (a g⁻¹)) hb (star Y),
    representedMatrix_star, matrixFourierCoefficient_star, Matrix.conjTranspose_smul]

/-- Inverting the symbol and then taking adjoint produces the conjugate symbol. -/
theorem representedFreeSymbolOutput_inverse_star
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    star (representedFreeSymbolOutput N (fun g => a g⁻¹) Y) =
      representedFreeSymbolOutput N (fun g => star (a g)) (star Y) := by
  simpa only [inv_inv] using representedFreeSymbolOutput_star N (fun g => a g⁻¹)
    (freeBallSymbol_inverse_support N a ha) Y

/-- The bounded bilinear trace identity has the inverted, unconjugated symbol. -/
theorem representedFreeSymbolOutput_bilinear_trace_transpose
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (Y X : matrixActionRange (G := FreeGroup α) (ι := ι)) :
    representedTrace (Y * representedFreeSymbolOutput N a X) =
      representedTrace (representedFreeSymbolOutput N (fun g => a g⁻¹) Y * X) := by
  have h := representedFreeSymbolOutput_trace_adjoint N a ha (star Y) X
  rw [star_star, ← representedFreeSymbolOutput_inverse_star N a ha Y, star_star] at h
  exact h

/-- The actual q inclusion intertwines its inverted-symbol Fourier map with
the Banach transpose of the L4 map, on all completed inputs. -/
theorem representedTracialFourThirdsTraceMap_symbol_transpose
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι)) :
    banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha)
        (representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι) y) =
      representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι)
        (representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
          (freeBallSymbol_inverse_support N a ha) y) := by
  have h :
      (banachTranspose (representedTracialL4SymbolLocal (ι := ι) N a ha)).comp
          (representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι)) =
        (representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι)).comp
          (representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
            (freeBallSymbol_inverse_support N a ha)) := by
    apply representedTracialFourThirds_continuousLinearMap_ext
    intro Y
    simp only [ContinuousLinearMap.comp_apply,
      representedTracialFourThirdsTraceMap_inclusion,
      representedTracialL4SymbolLocal_transpose_traceFunctional,
      representedTracialFourThirdsSymbol_inclusion,
      representedFreeSymbolOutput_inverse_star N a ha Y]
  exact congrArg (fun f => f y) h

/-- Completed bilinear trace transposition, with both variables arbitrary. -/
theorem representedTracialFourThirdsTraceMap_symbol_pairing
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0)
    (y : representedTracialFourThirdsCompletion (G := FreeGroup α) (ι := ι))
    (x : representedTracialL4Completion (G := FreeGroup α) (ι := ι)) :
    representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι) y
        (representedTracialL4SymbolLocal (ι := ι) N a ha x) =
      representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι)
        (representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
          (freeBallSymbol_inverse_support N a ha) y) x := by
  exact congrArg (fun f => f x)
    (representedTracialFourThirdsTraceMap_symbol_transpose N a ha y)

/-- The two norming embeddings give exact Banach norm duality with the
inverted symbol. Surjectivity of either embedding is not needed. -/
theorem representedTracialFourThirdsSymbol_inverse_opNorm_eq_L4
    (N : ℕ) (a : FreeGroup α → ℂ)
    (ha : ∀ g, N < g.toWord.length → a g = 0) :
    ‖representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
        (freeBallSymbol_inverse_support N a ha)‖ =
      ‖representedTracialL4SymbolLocal (ι := ι) N a ha‖ := by
  let T := representedTracialL4SymbolLocal (ι := ι) N a ha
  let Q := representedTracialFourThirdsSymbol (ι := ι) N (fun g => a g⁻¹)
    (freeBallSymbol_inverse_support N a ha)
  change ‖Q‖ = ‖T‖
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound Q (norm_nonneg T)
    intro y
    calc
      ‖Q y‖ = ‖representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι)
          (Q y)‖ := (representedTracialFourThirdsTraceMap_norm (Q y)).symm
      _ = ‖banachTranspose T
          (representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι) y)‖ :=
        congrArg norm (representedTracialFourThirdsTraceMap_symbol_transpose N a ha y).symm
      _ ≤ ‖banachTranspose T‖ *
          ‖representedTracialFourThirdsTraceMap (G := FreeGroup α) (ι := ι) y‖ :=
        (banachTranspose T).le_opNorm _
      _ = ‖T‖ * ‖y‖ := by
        rw [banachTranspose_opNorm, representedTracialFourThirdsTraceMap_norm]
  · apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg Q)
    intro x
    have h : representedTracialL4BilinearTraceMap (G := FreeGroup α) (ι := ι) (T x) =
        banachTranspose Q
          (representedTracialL4BilinearTraceMap (G := FreeGroup α) (ι := ι) x) := by
      ext y
      exact representedTracialFourThirdsTraceMap_symbol_pairing N a ha y x
    calc
      ‖T x‖ = ‖representedTracialL4BilinearTraceMap (G := FreeGroup α) (ι := ι)
          (T x)‖ := (representedTracialL4BilinearTraceMap_norm (T x)).symm
      _ = ‖banachTranspose Q
          (representedTracialL4BilinearTraceMap (G := FreeGroup α) (ι := ι) x)‖ :=
        congrArg norm h
      _ ≤ ‖banachTranspose Q‖ *
          ‖representedTracialL4BilinearTraceMap (G := FreeGroup α) (ι := ι) x‖ :=
        (banachTranspose Q).le_opNorm _
      _ = ‖Q‖ * ‖x‖ := by
        rw [banachTranspose_opNorm, representedTracialL4BilinearTraceMap_norm]

end FourierTranspose

end Parcet.GroupTrace
