import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# A compact affine alternative

A cone of continuous affine functions on a compact convex set has a common
nonnegative point whenever each member has a nonnegative value somewhere.
The proof uses finite-dimensional separation and compactness, with no
representation theorem for measures or operator spaces.
-/

noncomputable section
namespace Parcet.Analysis

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affineCone_sum_mem (K : ConvexCone ℝ (E →ᵃ[ℝ] ℝ))
    (h0 : (0 : E →ᵃ[ℝ] ℝ) ∈ K) {J : Type*} (s : Finset J)
    (f : J → E →ᵃ[ℝ] ℝ) (hf : ∀ i ∈ s, f i ∈ K) : ∑ i ∈ s, f i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi hs =>
    rw [Finset.sum_insert hi]
    exact K.add_mem (hf i (Finset.mem_insert_self i s))
      (hs (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A finite linear functional is its sum against the coordinate weights. -/
private theorem real_pi_functional_sum {J : Type*} [Fintype J] [DecidableEq J]
    (f : (J → ℝ) →L[ℝ] ℝ) (z : J → ℝ) :
    f z = ∑ i, f (Pi.single i (1 : ℝ)) * z i := by
  classical
  have hz : z = ∑ i, z i • (Pi.single i (1 : ℝ) : J → ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hz]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem exists_nonneg_on_compact_convex_of_affine_cone
    (C : Set E) (hC : IsCompact C) (hconv : Convex ℝ C)
    (K : ConvexCone ℝ (E →ᵃ[ℝ] ℝ)) (h0 : (0 : E →ᵃ[ℝ] ℝ) ∈ K)
    (hcont : ∀ f ∈ K, Continuous f)
    (hpoint : ∀ f ∈ K, ∃ x ∈ C, 0 ≤ f x) :
    ∃ x ∈ C, ∀ f ∈ K, 0 ≤ f x := by
  classical
  have hfinite (u : Finset K) :
      (C ∩ ⋂ f ∈ u, {x : E | 0 ≤ (f : E →ᵃ[ℝ] ℝ) x}).Nonempty := by
    by_contra hempty
    let g : E →ᵃ[ℝ] (u → ℝ) := AffineMap.pi (fun f : u => f.val.val)
    have hg : Continuous g := continuous_pi (fun f => hcont f.val.val f.val.property)
    have hdis : Disjoint (g '' C) (Ici (0 : u → ℝ)) := by
      apply Set.disjoint_left.mpr
      rintro y ⟨x, hx, rfl⟩ hy
      apply hempty
      refine ⟨x, hx, ?_⟩
      simp only [mem_iInter, mem_setOf_eq]
      intro f hf
      exact hy ⟨f, hf⟩
    obtain ⟨l, r, t, hl, hrt, ht⟩ := geometric_hahn_banach_compact_closed
      (hconv.affine_image g) (hC.image hg) (convex_Ici (0 : u → ℝ)) isClosed_Ici hdis
    have ht0 : t < 0 := by
      simpa only [map_zero] using ht 0 (by change (0 : u → ℝ) ≤ 0; exact le_rfl)
    have hlnonneg (z : u → ℝ) (hz : 0 ≤ z) : 0 ≤ l z := by
      by_contra hneg
      have hn : l z < 0 := by linarith
      let c : ℝ := t / l z + 1
      have hc : 0 ≤ c := by
        dsimp only [c]
        exact add_nonneg (div_nonneg_of_nonpos ht0.le hn.le) zero_le_one
      have hz' : (0 : u → ℝ) ≤ c • z := by
        intro i
        exact mul_nonneg hc (hz i)
      have h := ht (c • z) hz'
      rw [map_smul, smul_eq_mul] at h
      have he : c * l z = t + l z := by
        dsimp only [c]
        rw [add_mul, div_mul_cancel₀ _ (ne_of_lt hn), one_mul]
      rw [he] at h
      linarith
    let w : u → ℝ := fun i => l (Pi.single i 1)
    have hw (i : u) : 0 ≤ w i := hlnonneg _ (by
      intro j
      simp only [Pi.single_apply]
      split_ifs <;> norm_num)
    let f : E →ᵃ[ℝ] ℝ := ∑ i : u, w i • i.val.val
    have hf : f ∈ K := by
      apply affineCone_sum_mem K h0
      intro i _
      rcases (hw i).eq_or_lt with hi | hi
      · rw [← hi, zero_smul]
        exact h0
      · exact K.smul_mem hi i.val.property
    obtain ⟨x, hx, hfx⟩ := hpoint f hf
    have he : f x = l (g x) := by
      rw [real_pi_functional_sum]
      let ev : (E →ᵃ[ℝ] ℝ) →+ ℝ :=
        { toFun := fun h => h x
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change ev (∑ i : u, w i • i.val.val) = _
      rw [map_sum]
      rfl
    have hlt := hl (g x) ⟨x, hx, rfl⟩
    rw [he] at hfx
    linarith
  obtain ⟨x, hxC, hx⟩ := hC.inter_iInter_nonempty
    (fun f : K => {x : E | 0 ≤ (f : E →ᵃ[ℝ] ℝ) x})
    (fun f => isClosed_le continuous_const (hcont f.val f.property)) hfinite
  refine ⟨x, hxC, ?_⟩
  intro f hf
  exact Set.mem_iInter.mp hx ⟨f, hf⟩

end Parcet.Analysis
