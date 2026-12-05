module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.PlanarGeometry

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting Lemma, Convex Hull Geometry, CCW Ordering, and `d_conv` Lower Bound

Continuation of the geometric foundation for `arXiv:2307.00853`:
* **Lemma 1.2 (`lem:split`)**: independent-subset splitting for `UntangleR`, `UntangleI`,
  `UntangleRI`, line-potential-zero splitting, and uncrossable-segment removal;
* convex hull separation (`exists_strict_separating_normal`) and interiority in general position;
* counterclockwise cyclic ordering of finite convex-position point sets
  (`exists_convex_ccw_order`, `segCross_convex_iff`, `isInConvexPosition_and_general_of_ccw`);
* moment-curve lower bound `n / 2 ≤ d n` for any `IsConvexUntangleBoundR d`.

## Main results

* `Papers.arxiv_2307_00853.untangleR_add_of_indep` (Lemma 1.2 / `lem:split`, R)
* `Papers.arxiv_2307_00853.untangleI_add_of_indep` (Lemma 1.2 / `lem:split`, I)
* `Papers.arxiv_2307_00853.untangleRI_add_of_indep` (Lemma 1.2 / `lem:split`, RI)
* `Papers.arxiv_2307_00853.exists_convex_ccw_order`
* `Papers.arxiv_2307_00853.half_le_of_isConvexUntangleBoundR`
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### Lemma 1.2 (`lem:split`): Independent Subsets, Line Splitting, and Uncrossable Removal -/

/-- Two finite vertex sets `P₁, P₂` are mutually uncrossing if no segment with endpoints in `P₁`
crosses any segment with endpoints in `P₂`. -/
def IndepSubsets (P₁ P₂ : Finset Point) : Prop :=
  ∀ a ∈ P₁, ∀ b ∈ P₁, ∀ c ∈ P₂, ∀ d ∈ P₂, ¬ SegCross s(a, b) s(c, d)

/-- Symmetry of `IndepSubsets`. -/
theorem IndepSubsets.symm {P₁ P₂ : Finset Point} (h : IndepSubsets P₁ P₂) :
    IndepSubsets P₂ P₁ :=
  fun a ha b hb c hc d hd hcr ↦ h c hc d hd a ha b hb hcr.symm

/-- Valid segments on mutually uncrossing vertex sets never cross each other. -/
theorem IndepSubsets.not_segCross {P₁ P₂ : Finset Point} (h : IndepSubsets P₁ P₂)
    {S₁ S₂ : Multiset (Sym2 Point)}
    (hv₁ : IsValidMultigraph P₁ S₁) (hv₂ : IsValidMultigraph P₂ S₂)
    {s₁ s₂ : Sym2 Point} (hs₁ : s₁ ∈ S₁) (hs₂ : s₂ ∈ S₂) :
    ¬ SegCross s₁ s₂ := by
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  exact h a (hv₁.mem_endpoints hs₁ (by simp)) b (hv₁.mem_endpoints hs₁ (by simp))
    c (hv₂.mem_endpoints hs₂ (by simp)) d (hv₂.mem_endpoints hs₂ (by simp))

/-- If `S₁` and `S₂` are crossing-free and live on mutually uncrossing vertex sets, then `S₁ + S₂`
is crossing-free. -/
theorem crossingFree_add_of_indep {P₁ P₂ : Finset Point} (hind : IndepSubsets P₁ P₂)
    {S₁ S₂ : Multiset (Sym2 Point)}
    (hv₁ : IsValidMultigraph P₁ S₁) (hv₂ : IsValidMultigraph P₂ S₂)
    (hcf₁ : CrossingFree S₁) (hcf₂ : CrossingFree S₂) :
    CrossingFree (S₁ + S₂) := by
  rw [crossingFree_iff]
  intro s₁ hs₁ s₂ hs₂
  rcases Multiset.mem_add.mp hs₁ with h1 | h1 <;> rcases Multiset.mem_add.mp hs₂ with h2 | h2
  · exact crossingFree_iff.mp hcf₁ s₁ h1 s₂ h2
  · exact hind.not_segCross hv₁ hv₂ h1 h2
  · exact fun hc ↦ hind.not_segCross hv₁ hv₂ h2 h1 hc.symm
  · exact crossingFree_iff.mp hcf₂ s₁ h1 s₂ h2

/-- Adding untouched segments `U` to a `ReachableR` sequence preserves validity and shifts the
target predicate. -/
theorem ReachableR.add_right {Q : Multiset (Sym2 Point) → Prop}
    {S U : Multiset (Sym2 Point)} {k : ℕ} (h : ReachableR Q S k) :
    ReachableR (fun W ↦ ∃ S', W = S' + U ∧ Q S') (S + U) k := by
  induction h with
  | done hQ => exact ReachableR.done ⟨_, rfl, hQ⟩
  | @step S R s₁ s₂ k hS hcr _ ih =>
    refine ReachableR.step (R := R + U) (s₁ := s₁) (s₂ := s₂) (by rw [hS]; simp) hcr
      (fun t₁ t₂ hf ↦ ?_)
    simpa [Multiset.cons_add] using ih t₁ t₂ hf

/-- Adding untouched segments `U` to a `ReachableRI` sequence shifts the target predicate. -/
theorem ReachableRI.add_right {Q : Multiset (Sym2 Point) → Prop}
    {S U : Multiset (Sym2 Point)} {k : ℕ} (h : ReachableRI Q S k) :
    ReachableRI (fun W ↦ ∃ S', W = S' + U ∧ Q S') (S + U) k := by
  induction h with
  | done hQ => exact ReachableRI.done ⟨_, rfl, hQ⟩
  | step hflip _ ih => exact ReachableRI.step (hflip.add_right U) ih

/-- `ReachableR` preserves `IsValidMultigraph P`. -/
theorem ReachableR.and_valid {P : Finset Point} {Q : Multiset (Sym2 Point) → Prop}
    {S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P S) (h : ReachableR Q S k) :
    ReachableR (fun S' ↦ Q S' ∧ IsValidMultigraph P S') S k := by
  induction h with
  | done hQ => exact ReachableR.done ⟨hQ, hv⟩
  | @step S R s₁ s₂ k hS hcr _ ih =>
    refine ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ?_)
    have hv' : IsValidMultigraph P (t₁ ::ₘ t₂ ::ₘ R) := by
      rw [hS] at hv; exact hf.validMultigraph hv
    exact ih t₁ t₂ hf hv'

/-- `ReachableRI` preserves `IsValidMultigraph P`. -/
theorem ReachableRI.and_valid {P : Finset Point} {Q : Multiset (Sym2 Point) → Prop}
    {S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P S) (h : ReachableRI Q S k) :
    ReachableRI (fun S' ↦ Q S' ∧ IsValidMultigraph P S') S k := by
  induction h with
  | done hQ => exact ReachableRI.done ⟨hQ, hv⟩
  | step hflip _ ih => exact ReachableRI.step hflip (ih (hflip.validMultigraph hv))

/-- **Lemma 1.2 (`lem:split`, removal choice)**: Independent valid multigraphs `S₁, S₂` on mutually
uncrossing vertex sets can be untangled independently in `k₁ + k₂` flips. -/
theorem untangleR_add_of_indep {P₁ P₂ : Finset Point} (hind : IndepSubsets P₁ P₂)
    {S₁ S₂ : Multiset (Sym2 Point)} {k₁ k₂ : ℕ}
    (hv₁ : IsValidMultigraph P₁ S₁) (hv₂ : IsValidMultigraph P₂ S₂)
    (h₁ : UntangleR S₁ k₁) (h₂ : UntangleR S₂ k₂) :
    UntangleR (S₁ + S₂) (k₁ + k₂) := by
  have hphase1 := (h₁.and_valid hv₁).add_right (U := S₂)
  refine hphase1.trans (fun W hW ↦ ?_)
  rcases hW with ⟨S₁', rfl, hcf₁', hv₁'⟩
  rw [add_comm]
  refine ((h₂.and_valid hv₂).add_right (U := S₁')).mono_pred (fun W' hW' ↦ ?_)
  rcases hW' with ⟨S₂', rfl, hcf₂', hv₂'⟩
  rw [add_comm]
  exact crossingFree_add_of_indep hind hv₁' hv₂' hcf₁' hcf₂'

/-- **Lemma 1.2 (`lem:split`, removal & insertion choices)**: Independent valid multigraphs `S₁, S₂`
can be untangled in `k₁ + k₂` RI-flips. -/
theorem untangleRI_add_of_indep {P₁ P₂ : Finset Point} (hind : IndepSubsets P₁ P₂)
    {S₁ S₂ : Multiset (Sym2 Point)} {k₁ k₂ : ℕ}
    (hv₁ : IsValidMultigraph P₁ S₁) (hv₂ : IsValidMultigraph P₂ S₂)
    (h₁ : UntangleRI S₁ k₁) (h₂ : UntangleRI S₂ k₂) :
    UntangleRI (S₁ + S₂) (k₁ + k₂) := by
  have hphase1 := (h₁.and_valid hv₁).add_right (U := S₂)
  refine hphase1.trans (fun W hW ↦ ?_)
  rcases hW with ⟨S₁', rfl, hcf₁', hv₁'⟩
  rw [add_comm]
  refine ((h₂.and_valid hv₂).add_right (U := S₁')).mono_pred (fun W' hW' ↦ ?_)
  rcases hW' with ⟨S₂', rfl, hcf₂', hv₂'⟩
  rw [add_comm]
  exact crossingFree_add_of_indep hind hv₁' hv₂' hcf₁' hcf₂'

/-- **Lemma 1.2 (`lem:split`, insertion choice)**: Independent valid multigraphs `S₁, S₂` can be
untangled in `k₁ + k₂` insertion-choice flips. -/
theorem untangleI_add_of_indep {P₁ P₂ : Finset Point} (hind : IndepSubsets P₁ P₂)
    {S₁ S₂ : Multiset (Sym2 Point)} {k₁ k₂ : ℕ}
    (hv₁ : IsValidMultigraph P₁ S₁) (hv₂ : IsValidMultigraph P₂ S₂)
    (h₁ : UntangleI S₁ k₁) (h₂ : UntangleI S₂ k₂) :
    UntangleI (S₁ + S₂) (k₁ + k₂) := by
  classical
  -- Induct on `m = k₁ + k₂`.
  suffices ∀ m k₁ k₂ S₁ S₂, k₁ + k₂ = m →
      IsValidMultigraph P₁ S₁ → IsValidMultigraph P₂ S₂ →
      UntangleI S₁ k₁ → UntangleI S₂ k₂ → UntangleI (S₁ + S₂) m from
    this (k₁ + k₂) k₁ k₂ S₁ S₂ rfl hv₁ hv₂ h₁ h₂
  intro m
  induction m with
  | zero =>
    intro k₁ k₂ S₁ S₂ hm hv₁ hv₂ h₁ h₂
    have hk₁ : k₁ = 0 := by omega
    have hk₂ : k₂ = 0 := by omega
    subst hk₁; subst hk₂
    exact reachableI_zero_iff.mpr
      (crossingFree_add_of_indep hind hv₁ hv₂
        (reachableI_zero_iff.mp h₁) (reachableI_zero_iff.mp h₂))
  | succ m ih =>
    intro k₁ k₂ S₁ S₂ hm hv₁ hv₂ h₁ h₂
    refine ReachableI.step (fun R s₁ s₂ hEq hcr ↦ ?_)
    have hs₁_mem : s₁ ∈ S₁ + S₂ := by rw [hEq]; simp
    have hs₂_mem : s₂ ∈ S₁ + S₂ := by rw [hEq]; simp
    have hcase : (s₁ ∈ S₁ ∧ s₂ ∈ S₁) ∨ (s₁ ∈ S₂ ∧ s₂ ∈ S₂) := by
      rcases Multiset.mem_add.mp hs₁_mem with h1a | h1b <;>
        rcases Multiset.mem_add.mp hs₂_mem with h2a | h2b
      · exact Or.inl ⟨h1a, h2a⟩
      · exact absurd hcr (hind.not_segCross hv₁ hv₂ h1a h2b)
      · exact absurd hcr.symm (hind.not_segCross hv₁ hv₂ h2a h1b)
      · exact Or.inr ⟨h1b, h2b⟩
    rcases hcase with ⟨h1a, h2a⟩ | ⟨h1b, h2b⟩
    · have hne : s₁ ≠ s₂ := hcr.ne
      have h2a' : s₂ ∈ S₁.erase s₁ := (Multiset.mem_erase_of_ne hne.symm).mpr h2a
      set R₁ := (S₁.erase s₁).erase s₂
      have hS₁ : S₁ = s₁ ::ₘ s₂ ::ₘ R₁ := by
        rw [Multiset.cons_erase h2a', Multiset.cons_erase h1a]
      have hR_eq : R = R₁ + S₂ := by
        have h1' : s₁ ::ₘ s₂ ::ₘ R = s₁ ::ₘ s₂ ::ₘ (R₁ + S₂) := by
          rw [← hEq, hS₁]; simp
        exact (Multiset.cons_inj_right s₂).mp ((Multiset.cons_inj_right s₁).mp h1')
      have hnotcf₁ : ¬ CrossingFree S₁ := fun hcf ↦ crossingFree_iff.mp hcf s₁ h1a s₂ h2a hcr
      cases k₁ with
      | zero => exact absurd (reachableI_zero_iff.mp h₁) hnotcf₁
      | succ k₁' =>
        rcases reachableI_succ_iff.mp h₁ with hcf | hstep
        · exact absurd hcf hnotcf₁
        · obtain ⟨t₁, t₂, hf, hnext⟩ := hstep R₁ s₁ s₂ hS₁ hcr
          refine ⟨t₁, t₂, hf, ?_⟩
          have hv₁' : IsValidMultigraph P₁ (t₁ ::ₘ t₂ ::ₘ R₁) := by
            rw [hS₁] at hv₁; exact hf.validMultigraph hv₁
          have heq' : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ R₁) + S₂ := by
            rw [hR_eq]; simp
          rw [heq']
          exact ih k₁' k₂ (t₁ ::ₘ t₂ ::ₘ R₁) S₂ (by omega) hv₁' hv₂ hnext h₂
    · have hne : s₁ ≠ s₂ := hcr.ne
      have h2b' : s₂ ∈ S₂.erase s₁ := (Multiset.mem_erase_of_ne hne.symm).mpr h2b
      set R₂ := (S₂.erase s₁).erase s₂
      have hS₂ : S₂ = s₁ ::ₘ s₂ ::ₘ R₂ := by
        rw [Multiset.cons_erase h2b', Multiset.cons_erase h1b]
      have hR_eq : R = S₁ + R₂ := by
        have h1' : s₁ ::ₘ s₂ ::ₘ R = s₁ ::ₘ s₂ ::ₘ (S₁ + R₂) := by
          rw [← hEq, hS₂]; simp
        exact (Multiset.cons_inj_right s₂).mp ((Multiset.cons_inj_right s₁).mp h1')
      have hnotcf₂ : ¬ CrossingFree S₂ := fun hcf ↦ crossingFree_iff.mp hcf s₁ h1b s₂ h2b hcr
      cases k₂ with
      | zero => exact absurd (reachableI_zero_iff.mp h₂) hnotcf₂
      | succ k₂' =>
        rcases reachableI_succ_iff.mp h₂ with hcf | hstep
        · exact absurd hcf hnotcf₂
        · obtain ⟨t₁, t₂, hf, hnext⟩ := hstep R₂ s₁ s₂ hS₂ hcr
          refine ⟨t₁, t₂, hf, ?_⟩
          have hv₂' : IsValidMultigraph P₂ (t₁ ::ₘ t₂ ::ₘ R₂) := by
            rw [hS₂] at hv₂; exact hf.validMultigraph hv₂
          have heq' : t₁ ::ₘ t₂ ::ₘ R = S₁ + (t₁ ::ₘ t₂ ::ₘ R₂) := by
            rw [hR_eq]; simp
          rw [heq']
          exact ih k₁ k₂' S₁ (t₁ ::ₘ t₂ ::ₘ R₂) (by omega) hv₁ hv₂' h₁ hnext

/-- Two closed half-planes bounded by a line `L` determine mutually uncrossing vertex sets. -/
theorem indepSubsets_of_line {v : Point} (hv : v ≠ 0) (c : ℝ) {P₁ P₂ : Finset Point}
    (h₁ : ∀ p ∈ P₁, inner ℝ v p ≤ c) (h₂ : ∀ p ∈ P₂, c ≤ inner ℝ v p) :
    IndepSubsets P₁ P₂ := by
  intro a ha b hb c' hc' d hd hcr
  have hcr' : ProperCross a b c' d := (segCross_mk ..).mp hcr
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hx_eq⟩ := hcr'.exists_inter_params
  set fa := inner ℝ v a - c
  set fb := inner ℝ v b - c
  set fc := inner ℝ v c' - c
  set fd := inner ℝ v d - c
  have hfa : fa ≤ 0 := sub_nonpos.mpr (h₁ a ha)
  have hfb : fb ≤ 0 := sub_nonpos.mpr (h₁ b hb)
  have hfc : 0 ≤ fc := sub_nonneg.mpr (h₂ c' hc')
  have hfd : 0 ≤ fd := sub_nonneg.mpr (h₂ d hd)
  have hfx : (1 - t) * fa + t * fb = (1 - u) * fc + u * fd := by
    have := congrArg (fun x : Point ↦ inner ℝ v x - c) hx_eq
    simp only [inner_add_right, real_inner_smul_right] at this
    linarith
  have hfa0 : fa = 0 := by nlinarith
  have hfb0 : fb = 0 := by nlinarith
  have hfc0 : fc = 0 := by nlinarith
  have hzero : orient a b c' = 0 := by
    have ha_eq : inner ℝ v a = c := by linarith
    have hb_eq : inner ℝ v b = c := by linarith
    have hc_eq : inner ℝ v c' = c := by linarith
    have hab_ort : inner ℝ v (b - a) = 0 := by rw [inner_sub_right, hb_eq, ha_eq, sub_self]
    have hac_ort : inner ℝ v (c' - a) = 0 := by rw [inner_sub_right, hc_eq, ha_eq, sub_self]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.sub_apply, Fin.isValue] at hab_ort hac_ort
    rw [orient_eq]
    have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hv; ext i; fin_cases i <;> [exact h0.1; exact h0.2]
    rcases hv_or with h0 | h1
    · have : v 0 * ((b 0 - a 0) * (c' 1 - a 1) - (b 1 - a 1) * (c' 0 - a 0)) = 0 := by
        linear_combination (c' 1 - a 1) * hab_ort - (b 1 - a 1) * hac_ort
      exact (mul_eq_zero.mp this).resolve_left h0
    · have : v 1 * ((b 0 - a 0) * (c' 1 - a 1) - (b 1 - a 1) * (c' 0 - a 0)) = 0 := by
        linear_combination (b 0 - a 0) * hac_ort - (c' 0 - a 0) * hab_ort
      exact (mul_eq_zero.mp this).resolve_left h1
  have := hcr'.left_lt
  rw [hzero, zero_mul] at this
  exact lt_irrefl 0 this

/-- **Line-Splitting Corollary of Lemma 1.2**: If `linePotential L S = 0`, then `S` splits into
`S₁ + S₂` on the two closed half-planes bounded by `L` with mutually uncrossing vertex sets
`P₁, P₂ ⊆ P`. -/
theorem split_of_linePotential_zero {P : Finset Point} {S : Multiset (Sym2 Point)}
    {L : AffineSubspace ℝ Point} (hv : IsValidMultigraph P S) (hL : IsLine L)
    (h0 : linePotential L S = 0) :
    ∃ (v : Point) (c : ℝ) (P₁ P₂ : Finset Point) (S₁ S₂ : Multiset (Sym2 Point)),
      v ≠ 0 ∧ (∀ x, x ∈ L ↔ inner ℝ v x = c) ∧
      P₁ = P.filter (fun p ↦ inner ℝ v p ≤ c) ∧
      P₂ = P.filter (fun p ↦ c ≤ inner ℝ v p) ∧
      IndepSubsets P₁ P₂ ∧ S = S₁ + S₂ ∧
      IsValidMultigraph P₁ S₁ ∧ IsValidMultigraph P₂ S₂ ∧
      (∀ s ∈ S₁, ∀ p ∈ s, inner ℝ v p ≤ c) ∧
      (∀ s ∈ S₂, ∀ p ∈ s, c ≤ inner ℝ v p) ∧
      (∀ s ∈ S₂, ∃ p ∈ s, c < inner ℝ v p) := by
  classical
  obtain ⟨v, hv_ne, c, hnorm⟩ := hL.exists_normal
  let P₁ := P.filter (fun p ↦ inner ℝ v p ≤ c)
  let P₂ := P.filter (fun p ↦ c ≤ inner ℝ v p)
  let S₁ := S.filter (fun s ↦ ∀ p ∈ s, inner ℝ v p ≤ c)
  let S₂ := S.filter (fun s ↦ ¬ ∀ p ∈ s, inner ℝ v p ≤ c)
  have hsplit : S = S₁ + S₂ := (Multiset.filter_add_not _ S).symm
  have hind : IndepSubsets P₁ P₂ :=
    indepSubsets_of_line hv_ne c
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hS₂_ge : ∀ s ∈ S₂, ∀ p ∈ s, c ≤ inner ℝ v p := by
    intro s hs p hp
    have hsS : s ∈ S := (Multiset.mem_filter.mp hs).1
    have hnotle : ¬ ∀ q ∈ s, inner ℝ v q ≤ c := (Multiset.mem_filter.mp hs).2
    push Not at hnotle
    obtain ⟨q, hqs, hqgt⟩ := hnotle
    induction s using Sym2.ind with | _ a b =>
    have hno_cross : ¬ LineCrossSeg L s(a, b) :=
      linePotential_eq_zero_iff.mp h0 s(a, b) hsS
    rw [lineCrossSeg_iff_of_normal hnorm] at hno_cross
    push Not at hno_cross
    simp only [Sym2.mem_iff] at hp hqs
    rcases hqs with rfl | rfl <;> rcases hp with rfl | rfl <;> nlinarith
  refine ⟨v, c, P₁, P₂, S₁, S₂, hv_ne, hnorm, rfl, rfl, hind, hsplit, ?_, ?_, ?_, hS₂_ge, ?_⟩
  · rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
      fun s hs ↦ ?_⟩
    have hsS := (Multiset.mem_filter.mp hs).1
    have hle := (Multiset.mem_filter.mp hs).2
    exact ⟨hv.not_isDiag hsS,
      fun p hp ↦ Finset.mem_filter.mpr ⟨hv.mem_endpoints hsS hp, hle p hp⟩⟩
  · rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
      fun s hs ↦ ?_⟩
    have hsS := (Multiset.mem_filter.mp hs).1
    exact ⟨hv.not_isDiag hsS,
      fun p hp ↦ Finset.mem_filter.mpr ⟨hv.mem_endpoints hsS hp, hS₂_ge s hs p hp⟩⟩
  · exact fun s hs ↦ (Multiset.mem_filter.mp hs).2
  · intro s hs
    have hnot := (Multiset.mem_filter.mp hs).2
    push Not at hnot
    exact hnot

private theorem crossingFree_add_of_uncrossable_mem {P : Finset Point}
    {U S' : Multiset (Sym2 Point)} (hv' : IsValidMultigraph P S') (hcf' : CrossingFree S')
    (hU : ∀ s ∈ U, IsUncrossable P s) (hUcf : CrossingFree U) :
    CrossingFree (S' + U) := by
  rw [crossingFree_iff]
  intro x hx y hy
  rcases Multiset.mem_add.mp hx with hx' | hx' <;> rcases Multiset.mem_add.mp hy with hy' | hy'
  · exact crossingFree_iff.mp hcf' x hx' y hy'
  · induction x using Sym2.ind with | _ a b =>
    exact fun hc ↦ isUncrossable_iff.mp (hU y hy') a (hv'.mem_endpoints hx' (by simp))
      b (hv'.mem_endpoints hx' (by simp)) hc.symm
  · induction y using Sym2.ind with | _ a b =>
    exact isUncrossable_iff.mp (hU x hx') a (hv'.mem_endpoints hy' (by simp))
      b (hv'.mem_endpoints hy' (by simp))
  · exact crossingFree_iff.mp hUcf x hx' y hy'

/-- Removing an uncrossable segment `s` from `S` does not affect removal-choice untangling. -/
theorem untangleR_cons_of_uncrossable {P : Finset Point} {s : Sym2 Point}
    {S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P S) (hunc : IsUncrossable P s) (h : UntangleR S k) :
    UntangleR (s ::ₘ S) k := by
  have h1 := (h.and_valid hv).add_right (U := {s})
  rw [show S + {s} = s ::ₘ S by rw [add_comm, Multiset.singleton_add]] at h1
  refine h1.mono_pred (by
    rintro _ ⟨_, rfl, hcf', hv'⟩
    exact crossingFree_add_of_uncrossable_mem hv' hcf'
      (fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; exact hunc) (crossingFree_singleton s))

/-- Removing an uncrossable segment `s` from `S` does not affect RI untangling. -/
theorem untangleRI_cons_of_uncrossable {P : Finset Point} {s : Sym2 Point}
    {S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P S) (hunc : IsUncrossable P s) (h : UntangleRI S k) :
    UntangleRI (s ::ₘ S) k := by
  have h1 := (h.and_valid hv).add_right (U := {s})
  rw [show S + {s} = s ::ₘ S by rw [add_comm, Multiset.singleton_add]] at h1
  refine h1.mono_pred (by
    rintro _ ⟨_, rfl, hcf', hv'⟩
    exact crossingFree_add_of_uncrossable_mem hv' hcf'
      (fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; exact hunc) (crossingFree_singleton s))

/-- Removing a multiset `U` of uncrossable segments from `S` does not affect `UntangleR`. -/
theorem untangleR_add_of_uncrossable {P : Finset Point} {U S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P S) (hU : ∀ s ∈ U, IsUncrossable P s)
    (hUcf : CrossingFree U) (h : UntangleR S k) :
    UntangleR (U + S) k := by
  have h1 := (h.and_valid hv).add_right (U := U)
  rw [add_comm] at h1
  refine h1.mono_pred (by
    rintro _ ⟨_, rfl, hcf', hv'⟩
    exact crossingFree_add_of_uncrossable_mem hv' hcf' hU hUcf)

/-- Removing a multiset `U` of uncrossable segments from `S` does not affect `UntangleRI`. -/
theorem untangleRI_add_of_uncrossable {P : Finset Point} {U S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P S) (hU : ∀ s ∈ U, IsUncrossable P s)
    (hUcf : CrossingFree U) (h : UntangleRI S k) :
    UntangleRI (U + S) k := by
  have h1 := (h.and_valid hv).add_right (U := U)
  rw [add_comm] at h1
  refine h1.mono_pred (by
    rintro _ ⟨_, rfl, hcf', hv'⟩
    exact crossingFree_add_of_uncrossable_mem hv' hcf' hU hUcf)

/-! ### Convex Hull Separation and Interiority in General Position -/

/-- A point outside `convexHull ℝ C` admits a strict separating normal vector (even when `C = ∅`).
-/
theorem exists_strict_separating_normal {C : Finset Point} {q : Point}
    (hq : q ∉ convexHull ℝ (C : Set Point)) :
    ∃ v : Point, v ≠ 0 ∧ ∃ c : ℝ, inner ℝ v q < c ∧ ∀ p ∈ C, c < inner ℝ v p := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · let v : Point := WithLp.toLp 2 ![1, 0]
    refine ⟨v, ?_, inner ℝ v q + 1, by linarith, by simp⟩
    intro h0
    have : v 0 = 0 := by rw [h0]; rfl
    simp [v] at this
  · have hcomp : IsCompact (convexHull ℝ (C : Set Point)) :=
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) C.finite_toSet
    have hconv : Convex ℝ (convexHull ℝ (C : Set Point)) := convex_convexHull ℝ _
    obtain ⟨f, u, hfq, hfu⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed hq
    let v : Point := (InnerProductSpace.toDual ℝ Point).symm f
    have hfv : ∀ x : Point, f x = inner ℝ v x := fun x ↦ by
      simp [v, InnerProductSpace.toDual_symm_apply]
    have hv_ne : v ≠ 0 := by
      intro h0
      have hp_mem := subset_convexHull ℝ (C : Set Point) (Finset.mem_coe.mpr hp₀)
      have h1 : inner ℝ v q < u := hfv q ▸ hfq
      have h2 : u < inner ℝ v p₀ := hfv p₀ ▸ hfu p₀ hp_mem
      rw [h0, inner_zero_left] at h1 h2
      linarith
    exact ⟨v, hv_ne, u, by rwa [← hfv], fun p hp ↦ by
      rw [← hfv]; exact hfu p (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))⟩

/-- If `∀ p ∈ C, inner ℝ v p ≥ c`, then every `x ∈ convexHull ℝ C` satisfies `inner ℝ v x ≥ c`. -/
theorem inner_ge_of_mem_convexHull {C : Set Point} {v : Point} {c : ℝ}
    (h : ∀ p ∈ C, c ≤ inner ℝ v p) {x : Point} (hx : x ∈ convexHull ℝ C) :
    c ≤ inner ℝ v x := by
  have hconv : Convex ℝ {y : Point | c ≤ inner ℝ v y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change c ≤ inner ℝ v y₁ at hy₁
    change c ≤ inner ℝ v y₂ at hy₂
    change c ≤ inner ℝ v (a • y₁ + b • y₂)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hcab : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  exact convexHull_min (fun p hp ↦ h p hp) hconv hx

/-- Strict half-plane monotonicity for `convexHull`. -/
theorem inner_gt_of_mem_convexHull {C : Set Point} {v : Point} {c : ℝ}
    (h : ∀ p ∈ C, c < inner ℝ v p) {x : Point} (hx : x ∈ convexHull ℝ C) :
    c < inner ℝ v x := by
  have hconv : Convex ℝ {y : Point | c < inner ℝ v y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change c < inner ℝ v y₁ at hy₁
    change c < inner ℝ v y₂ at hy₂
    change c < inner ℝ v (a • y₁ + b • y₂)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hcab : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  exact convexHull_min (fun p hp ↦ h p hp) hconv hx

/-- In affine general position, any point `q ∈ P \ C` lying in `convexHull ℝ C` automatically lies
in the topological interior of `convexHull ℝ C` (and strictly inside some triangle of `C`). -/
theorem exists_triangle_containing_of_mem_convexHull {P C : Finset Point} {q : Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    (hCP : C ⊆ P) (hqP : q ∈ P) (hqC : q ∉ C)
    (hqconv : q ∈ convexHull ℝ (C : Set Point)) :
    ∃ a b c : Point, a ∈ C ∧ b ∈ C ∧ c ∈ C ∧
      0 < orient a b c ∧ 0 < orient q b c ∧ 0 < orient a q c ∧ 0 < orient a b q := by
  rw [convexHull_eq_union] at hqconv
  simp only [Set.mem_iUnion] at hqconv
  obtain ⟨t, htC, hind, hq_t⟩ := hqconv
  have htcard_le : t.card ≤ 3 := by
    have hpos : 0 < t.card := by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · simp at hq_t
      · exact hne.card_pos
    have hfr := (affineIndependent_iff_finrank_vectorSpan_eq ℝ ((↑) : t → Point)
      (n := t.card - 1) (by rw [Fintype.card_coe]; omega)).mp hind
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Point))) ≤
        Module.finrank ℝ Point := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at hle
    omega
  rw [Finset.convexHull_eq] at hq_t
  obtain ⟨w, hw0, hwsum, hqw⟩ := hq_t
  classical
  let t' := t.filter (fun x ↦ 0 < w x)
  have ht'sub : t' ⊆ t := Finset.filter_subset _ _
  have ht'C : t' ⊆ C := fun x hx ↦ htC (ht'sub hx)
  have hsum' : ∑ x ∈ t', w x = 1 := by
    rw [← hwsum]
    refine Finset.sum_subset ht'sub (fun x hxt hxnot ↦ ?_)
    have hle : w x ≤ 0 := by
      simp only [t', Finset.mem_filter, hxt, true_and, not_lt] at hxnot
      exact hxnot
    linarith [hw0 x hxt]
  have hqw' : t'.centerMass w id = q := by
    rw [← hqw, Finset.centerMass_eq_of_sum_1 _ _ hwsum, Finset.centerMass_eq_of_sum_1 _ _ hsum']
    refine Finset.sum_subset ht'sub (fun x hxt hxnot ↦ ?_)
    have hle : w x ≤ 0 := by
      simp only [t', Finset.mem_filter, hxt, true_and, not_lt] at hxnot
      exact hxnot
    have h0 : w x = 0 := le_antisymm hle (hw0 x hxt)
    simp [h0]
  have ht'card_le : t'.card ≤ 3 := (Finset.card_le_card ht'sub).trans htcard_le
  have ht'card_eq : t'.card = 3 := by
    have h0 : t'.card ≠ 0 := by
      intro hc
      have he : t' = ∅ := Finset.card_eq_zero.mp hc
      rw [he, Finset.sum_empty] at hsum'
      norm_num at hsum'
    have h1 : t'.card ≠ 1 := by
      intro hc
      obtain ⟨a, ht'eq⟩ := Finset.card_eq_one.mp hc
      rw [ht'eq, Finset.sum_singleton] at hsum'
      rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [ht'eq, Finset.sum_singleton]; exact hsum'),
        ht'eq, Finset.sum_singleton, hsum', one_smul, id_eq] at hqw'
      subst hqw'
      exact hqC (ht'C (by rw [ht'eq]; simp))
    have h2 : t'.card ≠ 2 := by
      intro hc
      obtain ⟨a, b, hab, ht'eq⟩ := Finset.card_eq_two.mp hc
      have haC : a ∈ C := ht'C (by rw [ht'eq]; simp)
      have hbC : b ∈ C := ht'C (by rw [ht'eq]; simp)
      have hqa : q ≠ a := fun h ↦ hqC (h ▸ haC)
      have hqb : q ≠ b := fun h ↦ hqC (h ▸ hbC)
      rw [ht'eq, Finset.sum_pair hab] at hsum'
      rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [ht'eq, Finset.sum_pair hab]; exact hsum'),
        ht'eq, Finset.sum_pair hab] at hqw'
      have h0or : orient a b q = 0 := by
        rw [← hqw', id_eq, id_eq, orient_comb₂ a b a b hsum', orient_self_left,
          orient_self_right]; ring
      exact orient_ne_zero_of_inAffineGeneralPosition hgen
        (Finset.mem_coe.mpr (hCP haC)) (Finset.mem_coe.mpr (hCP hbC))
        (Finset.mem_coe.mpr hqP) hab hqa.symm hqb.symm h0or
    omega
  obtain ⟨a, b, c, hab, hac, hbc, ht'eq⟩ := Finset.card_eq_three.mp ht'card_eq
  have haC : a ∈ C := ht'C (by rw [ht'eq]; simp)
  have hbC : b ∈ C := ht'C (by rw [ht'eq]; simp)
  have hcC : c ∈ C := ht'C (by rw [ht'eq]; simp)
  have hwa : 0 < w a := (Finset.mem_filter.mp (by rw [ht'eq]; simp : a ∈ t')).2
  have hwb : 0 < w b := (Finset.mem_filter.mp (by rw [ht'eq]; simp : b ∈ t')).2
  have hwc : 0 < w c := (Finset.mem_filter.mp (by rw [ht'eq]; simp : c ∈ t')).2
  have hsum3 : w a + w b + w c = 1 := by
    rw [ht'eq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hsum'
    linarith
  have hq3 : w a • a + w b • b + w c • c = q := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum', ht'eq,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, id_eq, id_eq, id_eq] at hqw'
    rw [add_assoc]; exact hqw'
  have hne : orient a b c ≠ 0 :=
    orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr (hCP haC)) (Finset.mem_coe.mpr (hCP hbC))
      (Finset.mem_coe.mpr (hCP hcC)) hab hac hbc
  have hor_qbc : orient q b c = w a * orient a b c := by
    rw [← hq3]
    simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hwc_eq : w c = 1 - w a - w b := by linarith
    rw [hwc_eq]; ring
  have hor_aqc : orient a q c = w b * orient a b c := by
    rw [← hq3]
    simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hwc_eq : w c = 1 - w a - w b := by linarith
    rw [hwc_eq]; ring
  have hor_abq : orient a b q = w c * orient a b c := by
    rw [← hq3]
    simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hwc_eq : w c = 1 - w a - w b := by linarith
    rw [hwc_eq]; ring
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨a, c, b, haC, hcC, hbC, ?_, ?_, ?_, ?_⟩
    · rw [orient_swap_right]; linarith
    · rw [orient_swap_right, hor_qbc]; nlinarith
    · rw [orient_swap_right, hor_abq]; nlinarith
    · rw [orient_swap_right, hor_aqc]; nlinarith
  · exact ⟨a, b, c, haC, hbC, hcC, hpos, by rw [hor_qbc]; positivity,
      by rw [hor_aqc]; positivity, by rw [hor_abq]; positivity⟩

/-- Corollary: under general position, `q ∈ P \ C` and `q ∈ convexHull ℝ C` implies
`q ∈ interior (convexHull ℝ C)`. -/
theorem mem_interior_convexHull_of_mem_convexHull {P C : Finset Point} {q : Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    (hCP : C ⊆ P) (hqP : q ∈ P) (hqC : q ∉ C)
    (hqconv : q ∈ convexHull ℝ (C : Set Point)) :
    q ∈ interior (convexHull ℝ (C : Set Point)) := by
  obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, h3⟩ :=
    exists_triangle_containing_of_mem_convexHull hgen hCP hqP hqC hqconv
  have hsub : convexHull ℝ ({a, b, c} : Set Point) ⊆ convexHull ℝ (C : Set Point) :=
    convexHull_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›)
  exact interior_mono hsub (mem_interior_convexHull_triple_of_orient_pos h0 h1 h2 h3)

/-- In convex position, no point of `C` lies in the interior of the convex hull of any subset of
`C`. -/
theorem notMem_interior_convexHull_of_isInConvexPosition {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {A : Set Point} (hAC : A ⊆ (C : Set Point))
    {p : Point} (hp : p ∈ C) :
    p ∉ interior (convexHull ℝ A) := by
  intro hint
  have hnot := (EuclideanGeometry.isInConvexPosition_iff.mp hconv) p hp
  obtain ⟨v, hv_ne, c, hfp, hfx⟩ := exists_strict_separating_normal (C := C.erase p)
    (by simpa [Finset.coe_erase] using hnot)
  have hge : ∀ x ∈ convexHull ℝ (C : Set Point), inner ℝ v p ≤ inner ℝ v x := fun x hx ↦
    inner_ge_of_mem_convexHull (fun z hz ↦ by
      have hz' : z ∈ C := Finset.mem_coe.mp hz
      by_cases hzp : z = p
      · rw [hzp]
      · exact le_of_lt (lt_trans hfp (hfx z (Finset.mem_erase.mpr ⟨hzp, hz'⟩)))) hx
  have hp_intC : p ∈ interior (convexHull ℝ (C : Set Point)) :=
    interior_mono (convexHull_mono hAC) hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_intC
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set δ := ε / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hε (by positivity)
  set y := p - δ • v
  have hy_ball : y ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - p = -(δ • v) := by simp [y]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
    linarith
  have hy_ge := hge y (interior_subset (hball hy_ball))
  have hy_lt : inner ℝ v y < inner ℝ v p := by
    rw [show y = p - δ • v from rfl, inner_sub_right, real_inner_smul_right]
    have hvv : 0 < inner ℝ v v := real_inner_self_pos.mpr hv_ne
    nlinarith
  linarith

/-! ### Counterclockwise Cyclic Ordering of Finite Convex Position Point Sets -/

/-- Helper lemma: sorting a nonempty `Finset` by a total transitive relation yields a minimum. -/
private theorem exists_min_of_total_trans {α : Type*} (r : α → α → Prop)
    (htotal : ∀ a b, r a b ∨ r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {s : Finset α} (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, r m x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s' ha ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, by simp, fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]
        exact (htotal a a).elim id id⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs'
      rcases htotal a m with ham | hma
      · refine ⟨a, by simp, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (htotal x x).elim id id
        · exact htrans a m x ham (hmin x hx')
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hma
        · exact hmin x hx'

/-- Enumerating a `Finset` in strictly increasing order with respect to an irreflexive, transitive,
trichotomous relation on its elements. -/
private theorem exists_sorted_enum_of_strict_total {α : Type*} [DecidableEq α] (r : α → α → Prop)
    (s : Finset α)
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c)
    (htrich : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a)
    (hirrefl : ∀ a ∈ s, ¬ r a a) :
    ∃ e : Fin s.card → α,
      Function.Injective e ∧ Finset.univ.image e = s ∧
      ∀ i j : Fin s.card, i < j → r (e i) (e j) := by
  classical
  -- Induct on `n = s.card`.
  suffices ∀ n (s : Finset α), s.card = n →
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a) →
      (∀ a ∈ s, ¬ r a a) →
      ∃ e : Fin n → α, Function.Injective e ∧ Finset.univ.image e = s ∧
        ∀ i j : Fin n, i < j → r (e i) (e j) by
    exact this s.card s rfl htrans htrich hirrefl
  intro n
  induction n with
  | zero =>
    intro s hs _ _ _
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs0
    exact ⟨Fin.elim0, fun i _ _ ↦ i.elim0, by simp, fun i _ _ ↦ i.elim0⟩
  | succ n ih =>
    intro s hs htrans htrich hirrefl
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    -- Minimum under `r' a b := a = b ∨ r a b` on subtype `s`.
    have hex_min : ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r m x := by
      let r' : {a // a ∈ s} → {a // a ∈ s} → Prop := fun a b ↦ a.1 = b.1 ∨ r a.1 b.1
      have htot : ∀ a b, r' a b ∨ r' b a := fun a b ↦ by
        by_cases h : a.1 = b.1
        · exact Or.inl (Or.inl h)
        · rcases htrich a.1 a.2 b.1 b.2 h with hab | hba
          · exact Or.inl (Or.inr hab)
          · exact Or.inr (Or.inr hba)
      have htr : ∀ a b c, r' a b → r' b c → r' a c := fun a b c h1 h2 ↦ by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.symm ▸ h2)
        · exact Or.inr (h2 ▸ h1)
        · exact Or.inr (htrans a.1 a.2 b.1 b.2 c.1 c.2 h1 h2)
      obtain ⟨m, _, hmin⟩ := exists_min_of_total_trans r' htot htr
        (s := s.attach) (Finset.attach_nonempty_iff.mpr hne)
      refine ⟨m.1, m.2, fun x hx hxm ↦ ?_⟩
      rcases hmin ⟨x, hx⟩ (Finset.mem_attach s ⟨x, hx⟩) with heq | hlt
      · exact absurd heq.symm hxm
      · exact hlt
    obtain ⟨m, hm, hmin⟩ := hex_min
    let s' := s.erase m
    have hs'card : s'.card = n := by rw [Finset.card_erase_of_mem hm, hs]; omega
    obtain ⟨e', hinj', himg', hord'⟩ := ih s' hs'card
      (fun a ha b hb c hc ↦ htrans a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        c (Finset.mem_of_mem_erase hc))
      (fun a ha b hb ↦ htrich a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      (fun a ha ↦ hirrefl a (Finset.mem_of_mem_erase ha))
    let e : Fin (n + 1) → α := Fin.cons m e'
    have he'_mem : ∀ j : Fin n, e' j ∈ s' := fun j ↦ by
      rw [← himg']; exact Finset.mem_image_of_mem e' (Finset.mem_univ j)
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [e, Fin.cons_zero, Fin.cons_succ] at hij
          have hm_mem : m ∈ s' := hij ▸ he'_mem j
          exact absurd hm_mem (Finset.notMem_erase m s)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [e, Fin.cons_zero, Fin.cons_succ] at hij
          have hm_mem : m ∈ s' := hij.symm ▸ he'_mem i
          exact absurd hm_mem (Finset.notMem_erase m s)
        | succ j =>
          simp only [e, Fin.cons_succ] at hij
          exact congrArg Fin.succ (hinj' hij)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact hm
        | succ i => exact Finset.mem_of_mem_erase (he'_mem i)
      · intro hx
        by_cases hxm : x = m
        · exact ⟨0, hxm.symm⟩
        · have hx' : x ∈ s' := Finset.mem_erase.mpr ⟨hxm, hx⟩
          rw [← himg', Finset.mem_image] at hx'
          obtain ⟨j, _, rfl⟩ := hx'
          exact ⟨j.succ, rfl⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j =>
          simp only [e, Fin.cons_zero, Fin.cons_succ]
          have hmem := he'_mem j
          exact hmin (e' j) (Finset.mem_of_mem_erase hmem) (Finset.ne_of_mem_erase hmem)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          simp only [e, Fin.cons_succ]
          exact hord' i j (Fin.succ_lt_succ_iff.mp hij)

/-- Any finite set `C` in convex position and affine general position admits a counterclockwise
cyclic enumeration `e : Fin C.card → Point` such that `0 < orient (e i) (e j) (e k)` for all
`i < j < k`. -/
theorem exists_convex_ccw_order {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hgen : EuclideanSpace.InAffineGeneralPosition (C : Set Point)) :
    ∃ e : Fin C.card → Point,
      Function.Injective e ∧ Finset.univ.image e = C ∧
      ∀ i j k : Fin C.card, i < j → j < k → 0 < orient (e i) (e j) (e k) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Fin.elim0, fun i _ _ ↦ i.elim0, by ext x; simp, fun i _ _ _ _ ↦ i.elim0⟩
  let lexLE (p q : Point) : Prop := p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1)
  have hlex_total : ∀ p q : Point, lexLE p q ∨ lexLE q p := fun p q ↦ by
    rcases lt_trichotomy (p 0) (q 0) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (p 1) (q 1) with h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
    · exact Or.inr (Or.inl h)
  have hlex_trans : ∀ p q r : Point, lexLE p q → lexLE q r → lexLE p r := fun p q r h1 h2 ↦ by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2a ▸ h1)
    · exact Or.inl (h1a.symm ▸ h2)
    · exact Or.inr ⟨h1a.trans h2a, h1b.trans h2b⟩
  obtain ⟨p₀, hp₀C, hp₀_min⟩ := exists_min_of_total_trans lexLE hlex_total hlex_trans hne
  let S := C.erase p₀
  have hdx_nonneg : ∀ p ∈ S, 0 ≤ p 0 - p₀ 0 := fun p hp ↦ by
    rcases hp₀_min p (Finset.mem_of_mem_erase hp) with h | ⟨heq, _⟩ <;> linarith
  have hdy_pos_of_dx_zero : ∀ p ∈ S, p 0 - p₀ 0 = 0 → 0 < p 1 - p₀ 1 := fun p hp hdx ↦ by
    have hpne : p ≠ p₀ := Finset.ne_of_mem_erase hp
    rcases hp₀_min p (Finset.mem_of_mem_erase hp) with h | ⟨heq, hle⟩
    · linarith
    · rcases eq_or_lt_of_le hle with heq1 | hlt1
      · exfalso; apply hpne; ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
      · linarith
  have hang_trans : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      0 < orient p₀ p q → 0 < orient p₀ q r → 0 < orient p₀ p r := by
    intro p hp q hq r hr hpq hqr
    rw [orient_eq] at hpq hqr ⊢
    have hxp : 0 ≤ p 0 - p₀ 0 := hdx_nonneg p hp
    have hxq : 0 ≤ q 0 - p₀ 0 := hdx_nonneg q hq
    have hxr : 0 ≤ r 0 - p₀ 0 := hdx_nonneg r hr
    have hxq_pos : 0 < q 0 - p₀ 0 := by
      rcases eq_or_lt_of_le hxq with h0 | hpos
      · have hyq : 0 < q 1 - p₀ 1 := hdy_pos_of_dx_zero q hq h0.symm
        rw [← h0, zero_mul, zero_sub] at hqr
        nlinarith
      · exact hpos
    have hxp_pos : 0 < p 0 - p₀ 0 := by
      rcases eq_or_lt_of_le hxp with h0 | hpos
      · have hyp : 0 < p 1 - p₀ 1 := hdy_pos_of_dx_zero p hp h0.symm
        rw [← h0, zero_mul, zero_sub] at hpq
        nlinarith
      · exact hpos
    have hid : (q 0 - p₀ 0) * ((p 0 - p₀ 0) * (r 1 - p₀ 1) - (p 1 - p₀ 1) * (r 0 - p₀ 0)) =
        (p 0 - p₀ 0) * ((q 0 - p₀ 0) * (r 1 - p₀ 1) - (q 1 - p₀ 1) * (r 0 - p₀ 0)) +
        (r 0 - p₀ 0) * ((p 0 - p₀ 0) * (q 1 - p₀ 1) - (p 1 - p₀ 1) * (q 0 - p₀ 0)) := by ring
    nlinarith
  have hang_trich : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      0 < orient p₀ p q ∨ 0 < orient p₀ q p := by
    intro p hp q hq hpq
    have hne0 := orient_ne_zero_of_inAffineGeneralPosition hgen
      (Finset.mem_coe.mpr hp₀C) (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hp))
      (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hq))
      (Finset.ne_of_mem_erase hp).symm (Finset.ne_of_mem_erase hq).symm hpq
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · right; rw [orient_swap_right]; linarith
    · left; exact hpos
  have hang_irrefl : ∀ p ∈ S, ¬ (0 < orient p₀ p p) := fun p _ ↦ by
    rw [orient_self_right]; exact lt_irrefl 0
  obtain ⟨f, hfinj, hfimg, hford⟩ :=
    exists_sorted_enum_of_strict_total (fun p q ↦ 0 < orient p₀ p q) S
      hang_trans hang_trich hang_irrefl
  have hcard_eq : C.card = S.card + 1 := (Finset.card_erase_add_one hp₀C).symm
  let e : Fin C.card → Point := fun i ↦ Fin.cons (α := fun _ ↦ Point) p₀ f (i.cast hcard_eq)
  have hf_mem : ∀ j : Fin S.card, f j ∈ S := fun j ↦ by
    rw [← hfimg]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i j hij
    have hcast : i.cast hcard_eq = j.cast hcard_eq := by
      generalize hi : i.cast hcard_eq = i' at hij ⊢
      generalize hj : j.cast hcard_eq = j' at hij ⊢
      cases i' using Fin.cases with
      | zero =>
        cases j' using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [e, hi, hj, Fin.cons_zero, Fin.cons_succ] at hij
          have hm : p₀ ∈ C.erase p₀ := by have := hf_mem j'; rwa [← hij] at this
          exact absurd hm (Finset.notMem_erase p₀ C)
      | succ i' =>
        cases j' using Fin.cases with
        | zero =>
          simp only [e, hi, hj, Fin.cons_zero, Fin.cons_succ] at hij
          have hm : p₀ ∈ C.erase p₀ := by have := hf_mem i'; rwa [hij] at this
          exact absurd hm (Finset.notMem_erase p₀ C)
        | succ j' =>
          simp only [e, hi, hj, Fin.cons_succ] at hij
          exact congrArg Fin.succ (hfinj hij)
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [e]
      generalize i.cast hcard_eq = i'
      cases i' using Fin.cases with
      | zero => exact hp₀C
      | succ j => exact Finset.mem_of_mem_erase (hf_mem j)
    · intro hx
      by_cases hxp : x = p₀
      · refine ⟨Fin.cast hcard_eq.symm 0, ?_⟩
        simp [e, hxp]
      · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxp, hx⟩
        rw [← hfimg, Finset.mem_image] at hxS
        obtain ⟨j, _, rfl⟩ := hxS
        refine ⟨Fin.cast hcard_eq.symm j.succ, ?_⟩
        simp [e]
  · intro i j k hij hjk
    have hij' : i.cast hcard_eq < j.cast hcard_eq := hij
    have hjk' : j.cast hcard_eq < k.cast hcard_eq := hjk
    dsimp [e]
    generalize i.cast hcard_eq = i' at hij' ⊢
    generalize j.cast hcard_eq = j' at hij' hjk' ⊢
    generalize k.cast hcard_eq = k' at hjk' ⊢
    cases i' using Fin.cases with
    | zero =>
      cases j' using Fin.cases with
      | zero => exact absurd hij' (lt_irrefl _)
      | succ j' =>
        cases k' using Fin.cases with
        | zero => exact absurd hjk' (Fin.not_lt_zero _)
        | succ k' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hford j' k' (Fin.succ_lt_succ_iff.mp hjk')
    | succ i' =>
      cases j' using Fin.cases with
      | zero => exact absurd hij' (Fin.not_lt_zero _)
      | succ j' =>
        cases k' using Fin.cases with
        | zero => exact absurd hjk' (Fin.not_lt_zero _)
        | succ k' =>
          simp only [Fin.cons_succ]
          have hij'' : i' < j' := Fin.succ_lt_succ_iff.mp hij'
          have hjk'' : j' < k' := Fin.succ_lt_succ_iff.mp hjk'
          have hik'' : i' < k' := hij''.trans hjk''
          have h1 : 0 < orient p₀ (f i') (f j') := hford i' j' hij''
          have h2 : 0 < orient p₀ (f j') (f k') := hford j' k' hjk''
          have h3 : 0 < orient p₀ (f i') (f k') := hford i' k' hik''
          have hne0 := orient_ne_zero_of_inAffineGeneralPosition hgen
            (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hf_mem i')))
            (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hf_mem j')))
            (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hf_mem k')))
            (fun h ↦ hij''.ne (hfinj h))
            (fun h ↦ hik''.ne (hfinj h))
            (fun h ↦ hjk''.ne (hfinj h))
          rcases lt_or_gt_of_ne hne0 with hneg | hpos
          · exfalso
            have hq_mem : f j' ∈ convexHull ℝ ({p₀, f i', f k'} : Set Point) :=
              mem_convexHull_triple_of_orient_nonneg h3
                (by rw [orient_swap_left]; linarith) h2.le h1.le
            have hsub : ({p₀, f i', f k'} : Set Point) ⊆ (C : Set Point) \ {f j'} := by
              intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              refine ⟨?_, ?_⟩
              · rcases hx with rfl | rfl | rfl
                · exact Finset.mem_coe.mpr hp₀C
                · exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hf_mem i'))
                · exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hf_mem k'))
              · simp only [Set.mem_singleton_iff]
                rcases hx with rfl | rfl | rfl
                · exact (Finset.ne_of_mem_erase (hf_mem j')).symm
                · exact fun h ↦ hij''.ne (hfinj h)
                · exact fun h ↦ hjk''.ne' (hfinj h)
            exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv (f j')
              (Finset.mem_of_mem_erase (hf_mem j'))) (convexHull_mono hsub hq_mem)
          · exact hpos

/-- Crossing characterization for chords of a CCW-ordered convex polygon. -/
theorem segCross_convex_iff {m : ℕ} {e : Fin m → Point}
    (hccw : ∀ i j k : Fin m, i < j → j < k → 0 < orient (e i) (e j) (e k))
    {a b c d : Fin m} (hab : a < b) (hcd : c < d) :
    SegCross s(e a, e b) s(e c, e d) ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  have hor_lt : ∀ i j k : Fin m, i < j → j < k → 0 < orient (e i) (e j) (e k) := hccw
  constructor
  · intro hcr
    have hcr' : ProperCross (e a) (e b) (e c) (e d) := (segCross_mk ..).mp hcr
    have h1 := hcr'.left_lt
    have h2 := hcr'.right_lt
    have hne_ac : a ≠ c := fun h ↦ by
      subst h; rw [orient_self_left, zero_mul] at h1; exact lt_irrefl 0 h1
    have hne_ad : a ≠ d := fun h ↦ by
      subst h; rw [orient_self_left, mul_zero] at h1; exact lt_irrefl 0 h1
    have hne_bc : b ≠ c := fun h ↦ by
      subst h; rw [orient_self_right, zero_mul] at h1; exact lt_irrefl 0 h1
    have hne_bd : b ≠ d := fun h ↦ by
      subst h; rw [orient_self_right, mul_zero] at h1; exact lt_irrefl 0 h1
    have hsign : ∀ x : Fin m, x ≠ a → x ≠ b →
        ((a < x ∧ x < b) → orient (e a) (e b) (e x) < 0) ∧
        ((x < a ∨ b < x) → 0 < orient (e a) (e b) (e x)) := by
      intro x hxa hxb
      refine ⟨fun ⟨hax, hxb'⟩ ↦ ?_, fun h ↦ ?_⟩
      · have := hor_lt a x b hax hxb'
        rw [orient_swap_right]; linarith
      · rcases h with hxa' | hbx
        · have := hor_lt x a b hxa' hab
          have heq : orient (e a) (e b) (e x) = orient (e x) (e a) (e b) := by
            simp only [orient_eq]; ring
          linarith
        · exact hor_lt a b x hab hbx
    rcases lt_or_gt_of_ne hne_ac with hac | hca
    · left
      refine ⟨hac, ?_, ?_⟩
      · by_contra hnot
        have hbc : b < c := lt_of_le_of_ne (not_lt.mp hnot) hne_bc
        have hbd : b < d := hbc.trans hcd
        have hcpos : 0 < orient (e a) (e b) (e c) :=
          (hsign c hne_ac.symm hne_bc.symm).2 (Or.inr hbc)
        have hdpos : 0 < orient (e a) (e b) (e d) :=
          (hsign d hne_ad.symm hne_bd.symm).2 (Or.inr hbd)
        nlinarith
      · by_contra hnot
        have hdb : d < b := lt_of_le_of_ne (not_lt.mp hnot) hne_bd.symm
        have hcb : c < b := hcd.trans hdb
        have hcneg : orient (e a) (e b) (e c) < 0 :=
          (hsign c hne_ac.symm hne_bc.symm).1 ⟨hac, hcb⟩
        have hdneg : orient (e a) (e b) (e d) < 0 :=
          (hsign d hne_ad.symm hne_bd.symm).1 ⟨hac.trans hcd, hdb⟩
        nlinarith
    · right
      refine ⟨hca, ?_, ?_⟩
      · by_contra hnot
        have hda : d < a := lt_of_le_of_ne (not_lt.mp hnot) hne_ad.symm
        have hcpos : 0 < orient (e a) (e b) (e c) :=
          (hsign c hne_ac.symm hne_bc.symm).2 (Or.inl hca)
        have hdpos : 0 < orient (e a) (e b) (e d) :=
          (hsign d hne_ad.symm hne_bd.symm).2 (Or.inl hda)
        nlinarith
      · by_contra hnot
        have hbd : b < d := lt_of_le_of_ne (not_lt.mp hnot) hne_bd
        have h1a : orient (e c) (e d) (e a) < 0 := by
          have := hor_lt c a d hca (hab.trans hbd)
          rw [orient_swap_right]; linarith
        have h1b : orient (e c) (e d) (e b) < 0 := by
          have := hor_lt c b d (hca.trans hab) hbd
          rw [orient_swap_right]; linarith
        nlinarith
  · intro hord
    rw [segCross_mk, properCross_iff]
    rcases hord with ⟨hac, hcb, hbd⟩ | ⟨hca, had, hdb⟩
    · have h1 : orient (e a) (e b) (e c) < 0 := by
        have := hor_lt a c b hac hcb; rw [orient_swap_right]; linarith
      have h2 : 0 < orient (e a) (e b) (e d) := hor_lt a b d hab hbd
      have h3 : 0 < orient (e c) (e d) (e a) := by
        have := hor_lt a c d hac (hcb.trans hbd)
        have heq : orient (e c) (e d) (e a) = orient (e a) (e c) (e d) := by
          simp only [orient_eq]; ring
        linarith
      have h4 : orient (e c) (e d) (e b) < 0 := by
        have := hor_lt c b d hcb hbd; rw [orient_swap_right]; linarith
      exact ⟨by nlinarith, by nlinarith⟩
    · have h1 : 0 < orient (e a) (e b) (e c) := by
        have := hor_lt c a b hca hab
        have heq : orient (e a) (e b) (e c) = orient (e c) (e a) (e b) := by
          simp only [orient_eq]; ring
        linarith
      have h2 : orient (e a) (e b) (e d) < 0 := by
        have := hor_lt a d b had hdb; rw [orient_swap_right]; linarith
      have h3 : orient (e c) (e d) (e a) < 0 := by
        have := hor_lt c a d hca had; rw [orient_swap_right]; linarith
      have h4 : 0 < orient (e c) (e d) (e b) := hor_lt c d b hcd hdb
      exact ⟨by nlinarith, by nlinarith⟩

/-- Converse: any sequence `e : Fin m → Point` with `∀ i < j < k, 0 < orient (e i) (e j) (e k)`
determines a point set in convex position and affine general position. -/
theorem isInConvexPosition_and_general_of_ccw {m : ℕ} {e : Fin m → Point}
    (hinj : Function.Injective e)
    (hccw : ∀ i j k : Fin m, i < j → j < k → 0 < orient (e i) (e j) (e k)) :
    EuclideanGeometry.IsInConvexPosition (Finset.univ.image e) ∧
      EuclideanSpace.InAffineGeneralPosition
        ((Finset.univ.image e : Finset Point) : Set Point) := by
  classical
  have hgen : EuclideanSpace.InAffineGeneralPosition
      ((Finset.univ.image e : Finset Point) : Set Point) := by
    rw [EuclideanSpace.inAffineGeneralPosition_iff_not_exists_hyperplane]
    rintro ⟨v, hv, c, T, hTsub, hTcard, hTinner⟩
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hTcard
    have ha : a ∈ Finset.univ.image e := Finset.mem_coe.mp (hTsub (by simp))
    have hb : b ∈ Finset.univ.image e := Finset.mem_coe.mp (hTsub (by simp))
    have hd : d ∈ Finset.univ.image e := Finset.mem_coe.mp (hTsub (by simp))
    obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨id', _, rfl⟩ := Finset.mem_image.mp hd
    have hne_or : orient (e ia) (e ib) (e id') ≠ 0 := by
      have hiab : ia ≠ ib := fun h ↦ hab (congrArg e h)
      have hiad : ia ≠ id' := fun h ↦ had (congrArg e h)
      have hibd : ib ≠ id' := fun h ↦ hbd (congrArg e h)
      rcases lt_or_gt_of_ne hiab with h1 | h1 <;> rcases lt_or_gt_of_ne hibd with h2 | h2
      · exact (hccw ia ib id' h1 h2).ne'
      · rcases lt_or_gt_of_ne hiad with h3 | h3
        · have := hccw ia id' ib h3 h2
          have heq : orient (e ia) (e ib) (e id') = -orient (e ia) (e id') (e ib) := by
            simp only [orient_eq]; ring
          linarith
        · have := hccw id' ia ib h3 h1
          have heq : orient (e ia) (e ib) (e id') = orient (e id') (e ia) (e ib) := by
            simp only [orient_eq]; ring
          linarith
      · rcases lt_or_gt_of_ne hiad with h3 | h3
        · have := hccw ib ia id' h1 h3
          have heq : orient (e ia) (e ib) (e id') = -orient (e ib) (e ia) (e id') := by
            simp only [orient_eq]; ring
          linarith
        · have := hccw ib id' ia h2 h3
          have heq : orient (e ia) (e ib) (e id') = orient (e ib) (e id') (e ia) := by
            simp only [orient_eq]; ring
          linarith
      · have := hccw id' ib ia h2 h1
        have heq : orient (e ia) (e ib) (e id') = -orient (e id') (e ib) (e ia) := by
          simp only [orient_eq]; ring
        linarith
    -- Yet `e ia, e ib, e id'` all satisfy `inner ℝ v x = c`, forcing `orient = 0`.
    have hia := hTinner (e ia) (by simp)
    have hib := hTinner (e ib) (by simp)
    have hid := hTinner (e id') (by simp)
    have hab_ort : inner ℝ v (e ib - e ia) = 0 := by rw [inner_sub_right, hib, hia, sub_self]
    have had_ort : inner ℝ v (e id' - e ia) = 0 := by rw [inner_sub_right, hid, hia, sub_self]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.sub_apply, Fin.isValue] at hab_ort had_ort
    apply hne_or
    rw [orient_eq]
    have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hv; ext i; fin_cases i <;> [exact h0.1; exact h0.2]
    rcases hv_or with h0 | h1
    · have : v 0 * ((e ib 0 - e ia 0) * (e id' 1 - e ia 1) -
          (e ib 1 - e ia 1) * (e id' 0 - e ia 0)) = 0 := by
        linear_combination (e id' 1 - e ia 1) * hab_ort - (e ib 1 - e ia 1) * had_ort
      exact (mul_eq_zero.mp this).resolve_left h0
    · have : v 1 * ((e ib 0 - e ia 0) * (e id' 1 - e ia 1) -
          (e ib 1 - e ia 1) * (e id' 0 - e ia 0)) = 0 := by
        linear_combination (e ib 0 - e ia 0) * had_ort - (e id' 0 - e ia 0) * hab_ort
      exact (mul_eq_zero.mp this).resolve_left h1
  refine ⟨?_, hgen⟩
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  -- Separate `e i` from all other points using a line through `e i` (or neighbors).
  -- If `m ≤ 2`, `(C \ {e i})` has `≤ 1` point, impossible since `e` is injective.
  by_cases hm : m ≤ 2
  · intro hmem
    rw [convexHull_eq_union] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨t, ht, _, hxt⟩ := hmem
    have ht_le : t.card ≤ 1 := by
      have hsub : t ⊆ (Finset.univ.image e).erase (e i) := by
        intro y hy
        have hy' := ht hy
        exact Finset.mem_erase.mpr ⟨hy'.2, Finset.mem_coe.mp hy'.1⟩
      have hcard_img : (Finset.univ.image e).card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ i)),
        hcard_img] at this
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.coe_empty, convexHull_empty] at hxt; exact hxt
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc1
      rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
      subst hxt
      exact (ht (by simp)).2 rfl
  · push Not at hm
    let prev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hprev_val : (i.val = 0 → prev.val = m - 1) ∧ (i.val ≠ 0 → prev.val = i.val - 1) := by
      refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
      · change (i.val + m - 1) % m = m - 1
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · change (i.val + m - 1) % m = i.val - 1
        have hrew : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hnext_val :
        (i.val = m - 1 → next.val = 0) ∧ (i.val ≠ m - 1 → next.val = i.val + 1) := by
      refine ⟨fun hm1 ↦ ?_, fun hne ↦ ?_⟩
      · change (i.val + 1) % m = 0
        rw [hm1, show m - 1 + 1 = m by omega, Nat.mod_self]
      · change (i.val + 1) % m = i.val + 1
        exact Nat.mod_eq_of_lt (by omega)
    have hi_neg : orient (e prev) (e next) (e i) < 0 := by
      by_cases hi0 : i.val = 0
      · have hpv : prev.val = m - 1 := hprev_val.1 hi0
        have hnv : next.val = 1 := by have := hnext_val.2 (by omega); omega
        have h1 : i < next := Fin.lt_def.mpr (by omega)
        have h2 : next < prev := Fin.lt_def.mpr (by omega)
        have := hccw i next prev h1 h2
        have heq : orient (e prev) (e next) (e i) = -orient (e i) (e next) (e prev) := by
          simp only [orient_eq]; ring
        linarith
      · by_cases him : i.val = m - 1
        · have hpv : prev.val = m - 2 := by have := hprev_val.2 hi0; omega
          have hnv : next.val = 0 := hnext_val.1 him
          have h1 : next < prev := Fin.lt_def.mpr (by omega)
          have h2 : prev < i := Fin.lt_def.mpr (by omega)
          have := hccw next prev i h1 h2
          have heq : orient (e prev) (e next) (e i) = -orient (e next) (e prev) (e i) := by
            simp only [orient_eq]; ring
          linarith
        · have hpv : prev.val = i.val - 1 := hprev_val.2 hi0
          have hnv : next.val = i.val + 1 := hnext_val.2 him
          have h1 : prev < i := Fin.lt_def.mpr (by omega)
          have h2 : i < next := Fin.lt_def.mpr (by omega)
          have := hccw prev i next h1 h2
          have heq : orient (e prev) (e next) (e i) = -orient (e prev) (e i) (e next) := by
            simp only [orient_eq]; ring
          linarith
    have hj_nonneg : ∀ j : Fin m, j ≠ i → 0 ≤ orient (e prev) (e next) (e j) := by
      intro j hji
      by_cases hjp : j = prev
      · subst hjp; rw [orient_self_left]
      by_cases hjn : j = next
      · subst hjn; rw [orient_self_right]
      by_cases hi0 : i.val = 0
      · have hpv : prev.val = m - 1 := hprev_val.1 hi0
        have hnv : next.val = 1 := by have := hnext_val.2 (by omega); omega
        have hjv_lo : 1 < j.val := by
          have h1 : j.val ≠ 0 := fun h ↦ hji (Fin.ext (by omega))
          have h2 : j.val ≠ 1 := fun h ↦ hjn (Fin.ext (by omega))
          omega
        have hjv_hi : j.val < m - 1 := by
          have h3 : j.val ≠ m - 1 := fun h ↦ hjp (Fin.ext (by omega))
          omega
        have := hccw next j prev (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
        have heq : orient (e prev) (e next) (e j) = orient (e next) (e j) (e prev) := by
          simp only [orient_eq]; ring
        linarith
      · by_cases him : i.val = m - 1
        · have hpv : prev.val = m - 2 := by have := hprev_val.2 hi0; omega
          have hnv : next.val = 0 := hnext_val.1 him
          have hjv_lo : 0 < j.val := by
            have h1 : j.val ≠ 0 := fun h ↦ hjn (Fin.ext (by omega))
            omega
          have hjv_hi : j.val < m - 2 := by
            have h2 : j.val ≠ m - 1 := fun h ↦ hji (Fin.ext (by omega))
            have h3 : j.val ≠ m - 2 := fun h ↦ hjp (Fin.ext (by omega))
            omega
          have := hccw next j prev (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          have heq : orient (e prev) (e next) (e j) = orient (e next) (e j) (e prev) := by
            simp only [orient_eq]; ring
          linarith
        · have hpv : prev.val = i.val - 1 := hprev_val.2 hi0
          have hnv : next.val = i.val + 1 := hnext_val.2 him
          have hne_p : j.val ≠ i.val - 1 := fun h ↦ hjp (Fin.ext (by omega))
          have hne_i : j.val ≠ i.val := fun h ↦ hji (Fin.ext (by omega))
          have hne_n : j.val ≠ i.val + 1 := fun h ↦ hjn (Fin.ext (by omega))
          rcases lt_or_gt_of_ne hne_p with hlt | hgt
          · have := hccw j prev next (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
            have heq : orient (e prev) (e next) (e j) = orient (e j) (e prev) (e next) := by
              simp only [orient_eq]; ring
            linarith
          · have hgt' : next < j := Fin.lt_def.mpr (by omega)
            exact (hccw prev next j (Fin.lt_def.mpr (by omega)) hgt').le
    intro hmem
    have hge := inner_ge_of_mem_convexHull (v := edgeNormal (e prev) (e next))
      (c := inner ℝ (edgeNormal (e prev) (e next)) (e prev)) (fun y hy ↦ by
        obtain ⟨hyC, hyne⟩ := hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyC)
        have hji : j ≠ i := fun h ↦ hyne (congrArg e h)
        have := inner_edgeNormal (e prev) (e next) (e j)
        linarith [hj_nonneg j hji]) hmem
    have := inner_edgeNormal (e prev) (e next) (e i)
    linarith

/-! ### Moment Curve Lower Bound on `d_conv` -/

/-- Any convex untangling bound `d : ℕ → ℕ` under removal choice satisfies `n / 2 ≤ d n` for all
`n : ℕ`. -/
theorem half_le_of_isConvexUntangleBoundR {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d) (n : ℕ) :
    n / 2 ≤ d n := by
  classical
  set k := n / 2
  by_cases hk : k = 0
  · omega
  -- Place `4 * k` points on the parabola `p i = (i, i^2)`.
  let p : Fin (4 * k) → Point := fun i ↦ WithLp.toLp 2 ![(i.val : ℝ), ((i.val : ℝ) ^ 2)]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have h0 := congrArg (fun x : Point ↦ x 0) hij
    simp only [p, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective h0)
  have hp_ccw : ∀ i j l : Fin (4 * k), i < j → j < l → 0 < orient (p i) (p j) (p l) := by
    intro i j l hij hjl
    rw [orient_eq]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have h2 : (j.val : ℝ) < (l.val : ℝ) := Nat.cast_lt.mpr hjl
    have hfac : ((j.val : ℝ) - (i.val : ℝ)) * ((l.val : ℝ) ^ 2 - (i.val : ℝ) ^ 2) -
        ((j.val : ℝ) ^ 2 - (i.val : ℝ) ^ 2) * ((l.val : ℝ) - (i.val : ℝ)) =
        ((j.val : ℝ) - (i.val : ℝ)) * ((l.val : ℝ) - (i.val : ℝ)) *
          ((l.val : ℝ) - (j.val : ℝ)) := by ring
    rw [hfac]
    have ha : 0 < (j.val : ℝ) - (i.val : ℝ) := by linarith
    have hb : 0 < (l.val : ℝ) - (i.val : ℝ) := by linarith
    have hc : 0 < (l.val : ℝ) - (j.val : ℝ) := by linarith
    positivity
  obtain ⟨hconv, hgen⟩ := isInConvexPosition_and_general_of_ccw hp_inj hp_ccw
  let C : Finset Point := Finset.univ.image p
  let segA : Fin k → Sym2 Point := fun m ↦
    s(p ⟨4 * m.val, by omega⟩, p ⟨4 * m.val + 2, by omega⟩)
  let segB : Fin k → Sym2 Point := fun m ↦
    s(p ⟨4 * m.val + 1, by omega⟩, p ⟨4 * m.val + 3, by omega⟩)
  let S : Multiset (Sym2 Point) :=
    (Finset.univ : Finset (Fin k)).val.map segA + (Finset.univ : Finset (Fin k)).val.map segB
  have hScard : S.card ≤ n := by
    simp only [S, Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_fin]
    omega
  have hSval : IsValidMultigraph C S := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with hA | hB
    · obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hA
      refine ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ by
        have := congrArg Fin.val (hp_inj h); dsimp at this; omega), fun q hq ↦ ?_⟩
      simp only [segA, Sym2.mem_iff] at hq
      rcases hq with rfl | rfl <;> exact Finset.mem_image_of_mem p (Finset.mem_univ _)
    · obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hB
      refine ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ by
        have := congrArg Fin.val (hp_inj h); dsimp at this; omega), fun q hq ↦ ?_⟩
      simp only [segB, Sym2.mem_iff] at hq
      rcases hq with rfl | rfl <;> exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  have hunt : UntangleRI S (d n) := (hd.untangleR hconv hSval hScard).toRI
  let inBlock (m : Fin k) (s : Sym2 Point) : Prop :=
    ∀ x ∈ s, (4 * m.val : ℝ) ≤ x 0 ∧ x 0 ≤ (4 * m.val + 3 : ℝ)
  let activeBlocks (W : Multiset (Sym2 Point)) : ℕ :=
    (Finset.univ.filter (fun m : Fin k ↦
      ∃ a ∈ W, ∃ b ∈ W, inBlock m a ∧ inBlock m b ∧ SegCross a b)).card
  have hblocks_not_both : ∀ {m₁ m₂ : Fin k}, m₁ ≠ m₂ → ∀ {s : Sym2 Point},
      inBlock m₁ s → ¬ inBlock m₂ s := by
    intro m₁ m₂ hne s h1 h2
    induction s using Sym2.ind with | _ u v =>
    have hu₁ := h1 u (by simp); have hu₂ := h2 u (by simp)
    have hne_v : m₁.val ≠ m₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · have : (4 * m₁.val + 3 : ℝ) < (4 * m₂.val : ℝ) := by
        exact_mod_cast (show 4 * m₁.val + 3 < 4 * m₂.val by omega)
      linarith
    · have : (4 * m₂.val + 3 : ℝ) < (4 * m₁.val : ℝ) := by
        exact_mod_cast (show 4 * m₂.val + 3 < 4 * m₁.val by omega)
      linarith
  have hblocks_disj : ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → ∀ a b : Sym2 Point,
      inBlock m₁ a → inBlock m₂ b → ¬ SegCross a b := by
    intro m₁ m₂ hne a b ha hb hcr
    induction a using Sym2.ind with | _ u₁ v₁ =>
    induction b using Sym2.ind with | _ u₂ v₂ =>
    obtain ⟨t, u, ht0, ht1, hu0, hu1, hx_eq⟩ := (segCross_mk .. |>.mp hcr).exists_inter_params
    have h0 := congrArg (fun x : Point ↦ x 0) hx_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have hu₁ := ha u₁ (by simp)
    have hv₁ := ha v₁ (by simp)
    have hu₂ := hb u₂ (by simp)
    have hv₂ := hb v₂ (by simp)
    have hne_val : m₁.val ≠ m₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hsep : (4 * m₁.val + 3 : ℝ) < (4 * m₂.val : ℝ) := by
        exact_mod_cast (show 4 * m₁.val + 3 < 4 * m₂.val by omega)
      nlinarith
    · have hsep : (4 * m₂.val + 3 : ℝ) < (4 * m₁.val : ℝ) := by
        exact_mod_cast (show 4 * m₂.val + 3 < 4 * m₁.val by omega)
      nlinarith
  have hstep : ∀ {W W' : Multiset (Sym2 Point)},
      (∀ s ∈ W, ∃ m : Fin k, inBlock m s) → FlipStep W W' →
      (∀ s ∈ W', ∃ m : Fin k, inBlock m s) ∧ activeBlocks W ≤ activeBlocks W' + 1 := by
    intro W W' hW hflip
    rcases flipStep_iff.mp hflip with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hf⟩
    obtain ⟨m₀, hm₀₁⟩ := hW s₁ (by simp)
    obtain ⟨m₁, hm₁₂⟩ := hW s₂ (by simp)
    have hm_eq : m₀ = m₁ := by
      by_contra hne
      exact hblocks_disj m₀ m₁ hne s₁ s₂ hm₀₁ hm₁₂ hf.segCross
    subst hm_eq
    have ht_in : inBlock m₀ t₁ ∧ inBlock m₀ t₂ := by
      constructor
      · intro x hx
        rcases (hf.out_nondeg_and_mem (Or.inl rfl)).2 x hx with h1 | h2
        · exact hm₀₁ x h1
        · exact hm₁₂ x h2
      · intro x hx
        rcases (hf.out_nondeg_and_mem (Or.inr rfl)).2 x hx with h1 | h2
        · exact hm₀₁ x h1
        · exact hm₁₂ x h2
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hs with rfl | hs'
      · exact ⟨m₀, ht_in.1⟩
      · rcases Multiset.mem_cons.mp hs' with rfl | hs''
        · exact ⟨m₀, ht_in.2⟩
        · exact hW s (by simp [hs''])
    · set A := Finset.univ.filter (fun m : Fin k ↦
        ∃ a ∈ s₁ ::ₘ s₂ ::ₘ R, ∃ b ∈ s₁ ::ₘ s₂ ::ₘ R, inBlock m a ∧ inBlock m b ∧ SegCross a b)
      set B := Finset.univ.filter (fun m : Fin k ↦
        ∃ a ∈ t₁ ::ₘ t₂ ::ₘ R, ∃ b ∈ t₁ ::ₘ t₂ ::ₘ R, inBlock m a ∧ inBlock m b ∧ SegCross a b)
      have hsub : A.erase m₀ ⊆ B := by
        intro m hm
        have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
        have hmA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
        obtain ⟨a, haW, b, hbW, ham, hbm, hcr⟩ := hmA
        have haR : a ∈ R := by
          rcases Multiset.mem_cons.mp haW with rfl | ha'
          · exact absurd hm₀₁ (hblocks_not_both hne ham)
          · rcases Multiset.mem_cons.mp ha' with rfl | ha''
            · exact absurd hm₁₂ (hblocks_not_both hne ham)
            · exact ha''
        have hbR : b ∈ R := by
          rcases Multiset.mem_cons.mp hbW with rfl | hb'
          · exact absurd hm₀₁ (hblocks_not_both hne hbm)
          · rcases Multiset.mem_cons.mp hb' with rfl | hb''
            · exact absurd hm₁₂ (hblocks_not_both hne hbm)
            · exact hb''
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ m, a, by simp [haR], b, by simp [hbR], ham, hbm, hcr⟩
      have hcard_le := Finset.card_le_card hsub
      have herase : A.card ≤ (A.erase m₀).card + 1 := by
        by_cases hm : m₀ ∈ A
        · rw [Finset.card_erase_add_one hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      change A.card ≤ B.card + 1
      omega
  have hbound : ∀ {W : Multiset (Sym2 Point)} {r : ℕ},
      UntangleRI W r → (∀ s ∈ W, ∃ m : Fin k, inBlock m s) → activeBlocks W ≤ r := by
    intro W r h
    induction h with
    | @done S₀ _ hcf =>
      intro _
      have h0 : activeBlocks S₀ = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _ ⟨a, ha, b, hb, _, _, hcr⟩
        exact crossingFree_iff.mp hcf a ha b hb hcr
      omega
    | step hflip _ ih =>
      intro hW
      obtain ⟨hW', hle⟩ := hstep hW hflip
      have := ih hW'
      omega
  have hsegA_in : ∀ m : Fin k, inBlock m (segA m) := fun m x hx ↦ by
    simp only [segA, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp only [p, Matrix.cons_val_zero]
    · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hsegB_in : ∀ m : Fin k, inBlock m (segB m) := fun m x hx ↦ by
    simp only [segB, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp only [p, Matrix.cons_val_zero]
    · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hS_in : ∀ s ∈ S, ∃ m : Fin k, inBlock m s := by
    intro s hs
    rcases Multiset.mem_add.mp hs with hA | hB
    · obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hA
      exact ⟨m, hsegA_in m⟩
    · obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hB
      exact ⟨m, hsegB_in m⟩
  have hS_active : activeBlocks S = k := by
    have hfilt : (Finset.univ.filter (fun m : Fin k ↦
        ∃ a ∈ S, ∃ b ∈ S, inBlock m a ∧ inBlock m b ∧ SegCross a b)) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro m _
      refine ⟨segA m,
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨m, Finset.mem_univ m, rfl⟩)),
        segB m,
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨m, Finset.mem_univ m, rfl⟩)),
        hsegA_in m, hsegB_in m, ?_⟩
      rw [segCross_convex_iff hp_ccw
        (Fin.lt_def.mpr (show 4 * m.val < 4 * m.val + 2 by omega))
        (Fin.lt_def.mpr (show 4 * m.val + 1 < 4 * m.val + 3 by omega))]
      left
      exact ⟨Fin.lt_def.mpr (show 4 * m.val < 4 * m.val + 1 by omega),
        Fin.lt_def.mpr (show 4 * m.val + 1 < 4 * m.val + 2 by omega),
        Fin.lt_def.mpr (show 4 * m.val + 2 < 4 * m.val + 3 by omega)⟩
    dsimp [activeBlocks]
    rw [hfilt, Finset.card_fin]
  have := hbound hunt hS_in
  omega

end Papers.arxiv_2307_00853
