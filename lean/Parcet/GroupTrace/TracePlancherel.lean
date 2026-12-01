import Parcet.GroupTrace.Regular

/-!
# Group coefficients, the canonical trace, and the Hilbert identity

The first four trace/coefficient proofs are adapted from OpenAI's Apache-2.0
`openai/math`, revision `4eaee87548250b2682affda7d05d947c05554bae`,
`lean/OAI/Analysis/FreeGroupFactor/NormalExtension.lean`. See
`lean/third_party/openai-math/README.md` for provenance and the retained license.

All coefficients are complex. The group is arbitrary, with no finiteness or
amenability assumption. The coefficient vector is an actual element of ell2,
and the trace identities are proved on the concrete double commutant.
This file does not construct the completed tracial L4 space or its cb norm.
-/

noncomputable section

namespace Parcet.GroupTrace

universe uG

open scoped ENNReal BigOperators ComplexConjugate

abbrev deltaOne {G : Type uG} [Group G] : GroupHilbert G := by
  classical
  exact lp.single 2 1 1

theorem deltaOne_eq {G : Type uG} [Group G] [DecidableEq G] :
    (deltaOne : GroupHilbert G) = lp.single 2 1 1 := by
  ext x
  simp [deltaOne, lp.single_apply, Pi.single_apply]

theorem groupVN_matrix {G : Type uG} [Group G] [DecidableEq G]
    (T : groupVonNeumann G) (x y : G) :
    ((T : GroupOperator G) (lp.single 2 y 1)) x =
      ((T : GroupOperator G) deltaOne) (x * y⁻¹) := by
  have hr : rightRegular y⁻¹ deltaOne = lp.single 2 y 1 := by
    ext b
    simp [deltaOne, lp.single_apply, Pi.single_apply, mul_inv_eq_one]
  rw [← hr]
  have hc := congrArg (fun f : GroupOperator G => f deltaOne)
    (groupVN_commute_right T y⁻¹)
  simpa only [ContinuousLinearMap.mul_apply, rightRegular_apply] using
    congrArg (fun v : GroupHilbert G => v x) hc.symm

theorem groupVN_star_coefficient {G : Type uG} [Group G] [DecidableEq G]
    (T : groupVonNeumann G) (x : G) :
    ((star T : GroupOperator G) deltaOne) x =
      conj (((T : GroupOperator G) deltaOne) x⁻¹) := by
  calc
    ((star T : GroupOperator G) deltaOne) x =
        @inner ℂ _ _ (lp.single 2 x (1 : ℂ)) ((star T : GroupOperator G) deltaOne) := by
      simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    _ = @inner ℂ _ _ ((T : GroupOperator G) (lp.single 2 x 1)) deltaOne := by
      exact ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = conj (((T : GroupOperator G) (lp.single 2 x 1)) 1) := by
      simp only [deltaOne, lp.inner_single_right, RCLike.inner_apply, one_mul]
    _ = _ := by rw [groupVN_matrix]; simp

theorem canonicalTrace_star_mul_inner {G : Type uG} [Group G] [DecidableEq G]
    (T U : groupVonNeumann G) :
    canonicalTrace (star T * U) = @inner ℂ _ _
      ((T : GroupOperator G) deltaOne) ((U : GroupOperator G) deltaOne) := by
  classical
  rw [canonicalTrace_eq_inner, ← deltaOne_eq]
  change @inner ℂ _ _ deltaOne (star (T : GroupOperator G) ((U : GroupOperator G) deltaOne)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem canonicalTrace_mul {G : Type uG} [Group G] [DecidableEq G]
    (T U : groupVonNeumann G) : canonicalTrace (T * U) = canonicalTrace (U * T) := by
  have he (T U : groupVonNeumann G) :
      canonicalTrace (T * U) = ∑' x : G,
        ((T : GroupOperator G) deltaOne) x⁻¹ * ((U : GroupOperator G) deltaOne) x := by
    rw [← star_star T, canonicalTrace_star_mul_inner]
    change (∑' x, @inner ℂ _ _ (((star T : GroupOperator G) deltaOne) x)
      (((U : GroupOperator G) deltaOne) x)) = _
    apply tsum_congr
    intro x
    rw [groupVN_star_coefficient]
    simp [RCLike.inner_apply, mul_comm]
  rw [he, he]
  simpa only [Equiv.inv_apply, inv_inv, mul_comm] using
    ((Equiv.inv G).tsum_eq (fun x =>
      ((T : GroupOperator G) deltaOne) x⁻¹ * ((U : GroupOperator G) deltaOne) x)).symm

/-- The actual square-summable Fourier coefficient vector of a group operator. -/
def coefficientVector {G : Type uG} [Group G] :
    groupVonNeumann G →ₗ[ℂ] GroupHilbert G where
  toFun T := (T : GroupOperator G) deltaOne
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coefficientVector_apply {G : Type uG} [Group G]
    (T : groupVonNeumann G) : coefficientVector T = (T : GroupOperator G) deltaOne := rfl

/-- Coefficients are obtained from the concrete regular representation. -/
def fourierCoefficient {G : Type uG} [Group G]
    (T : groupVonNeumann G) (g : G) : ℂ := coefficientVector T g

/-- Evaluation of a Fourier coefficient as a complex linear map. -/
def fourierCoefficientLinear {G : Type uG} [Group G] (g : G) :
    groupVonNeumann G →ₗ[ℂ] ℂ where
  toFun T := fourierCoefficient T g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fourierCoefficientLinear_apply {G : Type uG} [Group G]
    (g : G) (T : groupVonNeumann G) :
    fourierCoefficientLinear g T = fourierCoefficient T g := rfl

@[simp] theorem fourierCoefficient_zero {G : Type uG} [Group G] (g : G) :
    fourierCoefficient (0 : groupVonNeumann G) g = 0 :=
  map_zero (fourierCoefficientLinear g)

@[simp] theorem fourierCoefficient_add {G : Type uG} [Group G]
    (T U : groupVonNeumann G) (g : G) :
    fourierCoefficient (T + U) g = fourierCoefficient T g + fourierCoefficient U g :=
  map_add (fourierCoefficientLinear g) T U

@[simp] theorem fourierCoefficient_smul {G : Type uG} [Group G]
    (c : ℂ) (T : groupVonNeumann G) (g : G) :
    fourierCoefficient (c • T) g = c * fourierCoefficient T g :=
  map_smul (fourierCoefficientLinear g) c T

@[simp] theorem fourierCoefficient_sum {G : Type uG} [Group G] {α : Type*}
    (s : Finset α) (T : α → groupVonNeumann G) (g : G) :
    fourierCoefficient (∑ i ∈ s, T i) g = ∑ i ∈ s, fourierCoefficient (T i) g :=
  map_sum (fourierCoefficientLinear g) T s

@[simp] theorem groupUnitary_one {G : Type uG} [Group G] :
    groupUnitary (1 : G) = 1 := by
  apply Subtype.ext
  exact leftRegular_one

theorem groupUnitary_mul {G : Type uG} [Group G] (g h : G) :
    groupUnitary (g * h) = groupUnitary g * groupUnitary h := by
  apply Subtype.ext
  exact leftRegular_mul g h

@[simp] theorem groupUnitary_star {G : Type uG} [Group G] (g : G) :
    star (groupUnitary g) = groupUnitary g⁻¹ := by
  apply Subtype.ext
  exact leftRegular_star g

@[simp] theorem fourierCoefficient_groupUnitary {G : Type uG} [Group G]
    [DecidableEq G] (g h : G) :
    fourierCoefficient (groupUnitary g) h = if g = h then 1 else 0 := by
  classical
  simp [fourierCoefficient, coefficientVector, groupUnitary, deltaOne,
    lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]

theorem canonicalTrace_eq_fourierCoefficient_one {G : Type uG} [Group G]
    (T : groupVonNeumann G) : canonicalTrace T = fourierCoefficient T 1 := rfl

theorem canonicalTrace_star {G : Type uG} [Group G]
    (T : groupVonNeumann G) : canonicalTrace (star T) = conj (canonicalTrace T) := by
  classical
  simpa only [canonicalTrace_eq_fourierCoefficient_one, fourierCoefficient,
    coefficientVector_apply, inv_one] using groupVN_star_coefficient T 1

theorem norm_coefficientVector_le {G : Type uG} [Group G]
    (T : groupVonNeumann G) : ‖coefficientVector T‖ ≤ ‖T‖ := by
  classical
  have hδ : ‖(deltaOne : GroupHilbert G)‖ = 1 := by
    rw [deltaOne_eq, lp.norm_single (by norm_num)]
    exact norm_one
  calc
    ‖coefficientVector T‖ ≤ ‖(T : GroupOperator G)‖ * ‖(deltaOne : GroupHilbert G)‖ :=
      (T : GroupOperator G).le_opNorm (deltaOne : GroupHilbert G)
    _ = ‖T‖ := by rw [hδ, mul_one]; rfl

/-- The coefficient map is continuous for the operator norm on the domain. -/
def coefficientVectorCLM {G : Type uG} [Group G] :
    groupVonNeumann G →L[ℂ] GroupHilbert G :=
  (coefficientVector (G := G)).mkContinuous 1 (fun T => by
    simpa only [one_mul] using norm_coefficientVector_le T)

theorem coefficientVector_injective {G : Type uG} [Group G] :
    Function.Injective (coefficientVector (G := G)) := by
  classical
  intro T U h
  apply sub_eq_zero.mp
  apply groupVN_separating
  have hz : coefficientVector (T - U) = 0 := by
    rw [map_sub, h, sub_self]
  simpa only [coefficientVector_apply, deltaOne_eq] using hz

theorem fourierCoefficient_ext {G : Type uG} [Group G]
    {T U : groupVonNeumann G}
    (h : ∀ g, fourierCoefficient T g = fourierCoefficient U g) : T = U := by
  apply coefficientVector_injective
  ext g
  exact h g

theorem fourierCoefficient_star {G : Type uG} [Group G]
    (T : groupVonNeumann G) (g : G) :
    fourierCoefficient (star T) g = conj (fourierCoefficient T g⁻¹) := by
  classical
  exact groupVN_star_coefficient T g

theorem canonicalTrace_star_mul_eq_tsum {G : Type uG} [Group G]
    (T U : groupVonNeumann G) :
    canonicalTrace (star T * U) =
      ∑' g : G, conj (fourierCoefficient T g) * fourierCoefficient U g := by
  classical
  rw [canonicalTrace_star_mul_inner, lp.inner_eq_tsum]
  apply tsum_congr
  intro g
  simp only [fourierCoefficient, coefficientVector_apply, RCLike.inner_apply, mul_comm]

theorem summable_fourierCoefficient_inner {G : Type uG} [Group G]
    (T U : groupVonNeumann G) :
    Summable (fun g : G => conj (fourierCoefficient T g) * fourierCoefficient U g) := by
  simpa only [fourierCoefficient, RCLike.inner_apply, mul_comm] using
    lp.summable_inner (𝕜 := ℂ) (coefficientVector T) (coefficientVector U)

theorem coefficientVector_norm_sq {G : Type uG} [Group G]
    (T : groupVonNeumann G) :
    ‖coefficientVector T‖ ^ 2 = ∑' g : G, ‖fourierCoefficient T g‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, fourierCoefficient] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (coefficientVector T)

theorem summable_fourierCoefficient_norm_sq {G : Type uG} [Group G]
    (T : groupVonNeumann G) : Summable (fun g : G => ‖fourierCoefficient T g‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, fourierCoefficient] using
    (lp.memℓp (coefficientVector T)).summable (by norm_num)

/-- Plancherel on the concrete bounded group algebra; no Lp completion is assumed. -/
theorem canonicalTrace_star_mul_self_eq_tsum {G : Type uG} [Group G]
    (T : groupVonNeumann G) :
    (canonicalTrace (star T * T)).re =
      ∑' g : G, ‖fourierCoefficient T g‖ ^ 2 := by
  classical
  rw [canonicalTrace_star_mul_inner]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((T : GroupOperator G) deltaOne)).symm.trans
    (coefficientVector_norm_sq T)

/-- The fourth tracial moment of a bounded operator, with no completion implicit. -/
def tracialFourthMoment {G : Type uG} [Group G] (T : groupVonNeumann G) : ℝ :=
  (canonicalTrace ((T * star T) * (T * star T))).re

/-- The fourth moment is the squared ell2 energy of the actual Gram coefficients. -/
theorem tracialFourthMoment_eq_tsum {G : Type uG} [Group G]
    (T : groupVonNeumann G) :
    tracialFourthMoment T = ∑' g : G, ‖fourierCoefficient (T * star T) g‖ ^ 2 := by
  simpa only [tracialFourthMoment, star_mul, star_star] using
    canonicalTrace_star_mul_self_eq_tsum (T * star T)

theorem tracialFourthMoment_nonneg {G : Type uG} [Group G]
    (T : groupVonNeumann G) : 0 ≤ tracialFourthMoment T := by
  rw [tracialFourthMoment_eq_tsum]
  exact tsum_nonneg (fun _ => sq_nonneg _)

end Parcet.GroupTrace
