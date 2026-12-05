module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2305_08519.EquitablePartition

import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Equitable Bipartitions and Segment Intersections

Formalizes Section 8 (`\label{sec:binary}`, lines 822–895) of `arXiv:2305.08519v2` (*On Generalized
KKT Points for the Motzkin-Straus Program* by Beretta, Torcinovich, and Pelillo) in
`0_main.tex` under standard Lean axioms:

1. **Two-part regularity balance (`\label{prop:technical}`, `Papers.arxiv_2305_08519`)**:
   explicit edge-density balance parameters `twoPartAlpha₁` (`twoPartAlpha₁_def`,
   `twoPartAlpha₁_apply`) and `twoPartAlpha₂` (`twoPartAlpha₂_def`, `twoPartAlpha₂_apply`),
   degree-density helper `card_filter_adj_real_eq_card_mul_edgeDensity` (reusing
   `card_interedges_singleton_left` and `degree_induce_eq_card_filter_adj` from `Barycentric`),
   and the regularity criterion `isRegularOfDegree_induce_union_iff_alpha_eq` (with expanded form
   `isRegularOfDegree_induce_union_iff_of_isEquitableFamily`).
2. **Closed-form interior convex combination (`\label{eq:x-di-c}`, `Papers.arxiv_2305_08519`)**:
   explicit vector `twoPartInteriorVec`, simplex and segment membership outside
   `[min α β, max α β]` (`twoPartInteriorVec_mem_openSegment`, `twoPartInteriorVec_mem_segment`,
   `twoPartInteriorVec_mem_stdSimplexVec`), support calculation `suppFinset_twoPartInteriorVec_eq`,
   distinctness from `charVec (V₁ ∪ V₂)` (`twoPartInteriorVec_ne_charVec_union`), and
   non-characteristic witness `not_isCharVec_twoPartInteriorVec`.
3. **Regular and non-regular segment intersections (`\label{cor:case-v1-v2-regular}`,
   `Papers.arxiv_2305_08519`)**: open-segment generalized-KKT balance equation
   `smul_charVec_add_smul_charVec_mem_gkktSet_iff`, regular induced-union dichotomy
   `gkktSet_inter_segment_of_isRegularOfDegree` (with existential form
   `exists_param_gkktSet_inter_segment_of_isRegularOfDegree`), real convex-hull identity
   `convexHull_pair_real_eq_Icc`, membership `twoPartInteriorVec_mem_gkktSet`, non-regular
   interval dichotomy `gkktSet_inter_segment_of_not_isRegularOfDegree` (and strengthened existential
   form `exists_Icc_gkktSet_inter_segment_of_not_isRegularOfDegree`), and joint non-vacuity witness
   `segment_regular_and_nonregular_witness`.

## Main declarations

* `Papers.arxiv_2305_08519.card_filter_adj_real_eq_card_mul_edgeDensity`,
  `Papers.arxiv_2305_08519.twoPartAlpha₁`, `Papers.arxiv_2305_08519.twoPartAlpha₂`,
  `Papers.arxiv_2305_08519.isRegularOfDegree_induce_union_iff_alpha_eq`,
  `Papers.arxiv_2305_08519.isRegularOfDegree_induce_union_iff_of_isEquitableFamily`.
* `Papers.arxiv_2305_08519.twoPartInteriorVec`,
  `Papers.arxiv_2305_08519.twoPartInteriorVec_mem_openSegment`,
  `Papers.arxiv_2305_08519.twoPartInteriorVec_mem_segment`,
  `Papers.arxiv_2305_08519.twoPartInteriorVec_mem_stdSimplexVec`,
  `Papers.arxiv_2305_08519.suppFinset_twoPartInteriorVec_eq`,
  `Papers.arxiv_2305_08519.twoPartInteriorVec_ne_charVec_union`,
  `Papers.arxiv_2305_08519.not_isCharVec_twoPartInteriorVec`.
* `Papers.arxiv_2305_08519.smul_charVec_add_smul_charVec_mem_gkktSet_iff`,
  `Papers.arxiv_2305_08519.gkktSet_inter_segment_of_isRegularOfDegree`,
  `Papers.arxiv_2305_08519.exists_param_gkktSet_inter_segment_of_isRegularOfDegree`,
  `Papers.arxiv_2305_08519.convexHull_pair_real_eq_Icc`,
  `Papers.arxiv_2305_08519.twoPartInteriorVec_mem_gkktSet`,
  `Papers.arxiv_2305_08519.gkktSet_inter_segment_of_not_isRegularOfDegree`,
  `Papers.arxiv_2305_08519.exists_Icc_gkktSet_inter_segment_of_not_isRegularOfDegree`,
  `Papers.arxiv_2305_08519.segment_regular_and_nonregular_witness`.

## Source correspondence

Corresponds to `0_main.tex` (Section 8,
lines 822–895):
* Lines 825–830: `twoPartAlpha₁`, `twoPartAlpha₁_def`, `twoPartAlpha₁_apply`, `twoPartAlpha₂`,
  `twoPartAlpha₂_def`, `twoPartAlpha₂_apply`.
* `\label{prop:technical}` (lines 831–836): `card_filter_adj_real_eq_card_mul_edgeDensity`,
  `isRegularOfDegree_induce_union_iff_alpha_eq`,
  `isRegularOfDegree_induce_union_iff_of_isEquitableFamily`.
* `\label{cor:case-v1-v2-regular}`, `\label{eq:alpha-beta}` (lines 839–872):
  `smul_charVec_add_smul_charVec_mem_gkktSet_iff`,
  `gkktSet_inter_segment_of_isRegularOfDegree`,
  `exists_param_gkktSet_inter_segment_of_isRegularOfDegree`.
* `\label{cor:case-v1-v2-not-regular}`, `\label{eq:x-di-c}` (lines 875–895):
  `convexHull_pair_real_eq_Icc`, `twoPartInteriorVec`, `twoPartInteriorVec_mem_stdSimplexVec`,
  `suppFinset_twoPartInteriorVec_eq`, `twoPartInteriorVec_ne_charVec_union`,
  `not_isCharVec_twoPartInteriorVec`, `twoPartInteriorVec_mem_segment`,
  `twoPartInteriorVec_mem_gkktSet`, `gkktSet_inter_segment_of_not_isRegularOfDegree`,
  `exists_Icc_gkktSet_inter_segment_of_not_isRegularOfDegree`,
  `segment_regular_and_nonregular_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open SimpleGraph Function
open scoped Finset Matrix

/-! ### 1. Two-Part Equitable Bipartition Balance Parameters -/

section TwoPartRegularityBalance

/-- The real cardinality of `S.filter (G.Adj i)` equals `|S| * d_G({i}, S)`. -/
theorem card_filter_adj_real_eq_card_mul_edgeDensity {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (S : Finset V) :
    ((S.filter (G.Adj i)).card : ℝ) = (S.card : ℝ) * (G.edgeDensity {i} S : ℝ) := by
  rw [← card_interedges_singleton_left G]
  simpa using (G.card_mul_card_mul_edgeDensity_real {i} S).symm

/-- First two-part regularity balance parameter `α₁(V₁, V₂) = |V₂| (d_G(V₁, V₂) - d_G(V₂, V₂))`
(`0_main.tex:827`). -/
@[expose] noncomputable def twoPartAlpha₁ {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) : ℝ :=
  (V₂.card : ℝ) * ((G.edgeDensity V₁ V₂ : ℝ) - (G.edgeDensity V₂ V₂ : ℝ))

theorem twoPartAlpha₁_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) :
    twoPartAlpha₁ G V₁ V₂ =
      (V₂.card : ℝ) * ((G.edgeDensity V₁ V₂ : ℝ) - (G.edgeDensity V₂ V₂ : ℝ)) := rfl

@[simp, grind =]
theorem twoPartAlpha₁_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) :
    twoPartAlpha₁ G V₁ V₂ =
      (V₂.card : ℝ) * ((G.edgeDensity V₁ V₂ : ℝ) - (G.edgeDensity V₂ V₂ : ℝ)) := rfl

/-- Second two-part regularity balance parameter `α₂(V₁, V₂) = |V₁| (d_G(V₂, V₁) - d_G(V₁, V₁))`
(`0_main.tex:828`). -/
@[expose] noncomputable def twoPartAlpha₂ {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) : ℝ :=
  (V₁.card : ℝ) * ((G.edgeDensity V₂ V₁ : ℝ) - (G.edgeDensity V₁ V₁ : ℝ))

theorem twoPartAlpha₂_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) :
    twoPartAlpha₂ G V₁ V₂ =
      (V₁.card : ℝ) * ((G.edgeDensity V₂ V₁ : ℝ) - (G.edgeDensity V₁ V₁ : ℝ)) := rfl

@[simp, grind =]
theorem twoPartAlpha₂_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) :
    twoPartAlpha₂ G V₁ V₂ =
      (V₁.card : ℝ) * ((G.edgeDensity V₂ V₁ : ℝ) - (G.edgeDensity V₁ V₁ : ℝ)) := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Two-part regularity-balance criterion**: for an equitable
bipartition `![V₁, V₂]`, the induced subgraph `G.induce (V₁ ∪ V₂)` is regular if and only if
`twoPartAlpha₁ G V₁ V₂ = twoPartAlpha₂ G V₁ V₂`. -/
theorem isRegularOfDegree_induce_union_iff_alpha_eq {V₁ V₂ : Finset V}
    (hhr : IsEquitableFamily G ![V₁, V₂]) :
    (∃ d : ℕ, (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsRegularOfDegree d) ↔
      twoPartAlpha₁ G V₁ V₂ = twoPartAlpha₂ G V₁ V₂ := by
  have hV₁ : V₁.Nonempty := hhr.nonempty 0
  have hV₂ : V₂.Nonempty := hhr.nonempty 1
  have hdisj : Disjoint V₁ V₂ := hhr.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨i₁, hi₁⟩ := hV₁
  obtain ⟨i₂, hi₂⟩ := hV₂
  have hcard_u : ∀ u : ↥((V₁ ∪ V₂ : Finset V) : Set V),
      ((G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).degree u : ℝ) =
        (V₁.card : ℝ) * (G.edgeDensity {u.1} V₁ : ℝ) +
          (V₂.card : ℝ) * (G.edgeDensity {u.1} V₂ : ℝ) := by
    intro u
    have hfilt : ((V₁ ∪ V₂).filter (G.Adj u.1)).card =
        (V₁.filter (G.Adj u.1)).card + (V₂.filter (G.Adj u.1)).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [degree_induce_eq_card_filter_adj G, hfilt, Nat.cast_add,
      card_filter_adj_real_eq_card_mul_edgeDensity G,
      card_filter_adj_real_eq_card_mul_edgeDensity G]
  have hdeg₁ : ∀ u : ↥((V₁ ∪ V₂ : Finset V) : Set V), u.1 ∈ V₁ →
      ((G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).degree u : ℝ) =
        (V₁.card : ℝ) * (G.edgeDensity V₁ V₁ : ℝ) +
          (V₂.card : ℝ) * (G.edgeDensity V₁ V₂ : ℝ) := by
    intro u hu₁
    have he00 : (G.edgeDensity V₁ V₁ : ℝ) = (G.edgeDensity {u.1} V₁ : ℝ) :=
      hhr.edgeDensity_eq 0 0 hu₁
    have he01 : (G.edgeDensity V₁ V₂ : ℝ) = (G.edgeDensity {u.1} V₂ : ℝ) :=
      hhr.edgeDensity_eq 0 1 hu₁
    rw [hcard_u u, ← he00, ← he01]
  have hdeg₂ : ∀ u : ↥((V₁ ∪ V₂ : Finset V) : Set V), u.1 ∈ V₂ →
      ((G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).degree u : ℝ) =
        (V₁.card : ℝ) * (G.edgeDensity V₂ V₁ : ℝ) +
          (V₂.card : ℝ) * (G.edgeDensity V₂ V₂ : ℝ) := by
    intro u hu₂
    have he10 : (G.edgeDensity V₂ V₁ : ℝ) = (G.edgeDensity {u.1} V₁ : ℝ) :=
      hhr.edgeDensity_eq 1 0 hu₂
    have he11 : (G.edgeDensity V₂ V₂ : ℝ) = (G.edgeDensity {u.1} V₂ : ℝ) :=
      hhr.edgeDensity_eq 1 1 hu₂
    rw [hcard_u u, ← he10, ← he11]
  let u₁ : ↥((V₁ ∪ V₂ : Finset V) : Set V) := ⟨i₁, Finset.mem_union_left _ hi₁⟩
  let u₂ : ↥((V₁ ∪ V₂ : Finset V) : Set V) := ⟨i₂, Finset.mem_union_right _ hi₂⟩
  rw [twoPartAlpha₁_apply, twoPartAlpha₂_apply]
  constructor
  · rintro ⟨d, hd⟩
    have hd₁ : ((G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).degree u₁ : ℝ) = d :=
      mod_cast hd u₁
    have hd₂ : ((G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).degree u₂ : ℝ) = d :=
      mod_cast hd u₂
    rw [hdeg₁ u₁ hi₁] at hd₁
    rw [hdeg₂ u₂ hi₂] at hd₂
    linarith
  · intro hbal
    refine ⟨(G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).degree u₁, fun u ↦ ?_⟩
    apply Nat.cast_inj (R := ℝ).mp
    have h₁ := hdeg₁ u₁ hi₁
    rcases Finset.mem_union.mp u.2 with hu₁ | hu₂
    · rw [hdeg₁ u hu₁, h₁]
    · rw [hdeg₂ u hu₂, h₁]
      linarith

/-- Expanded edge-density form of `isRegularOfDegree_induce_union_iff_alpha_eq`. -/
theorem isRegularOfDegree_induce_union_iff_of_isEquitableFamily {V₁ V₂ : Finset V}
    (hhr : IsEquitableFamily G ![V₁, V₂]) :
    (∃ d : ℕ, (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsRegularOfDegree d) ↔
      (V₂.card : ℝ) * ((G.edgeDensity V₁ V₂ : ℝ) - (G.edgeDensity V₂ V₂ : ℝ)) =
        (V₁.card : ℝ) * ((G.edgeDensity V₂ V₁ : ℝ) - (G.edgeDensity V₁ V₁ : ℝ)) := by
  rw [isRegularOfDegree_induce_union_iff_alpha_eq G hhr, twoPartAlpha₁_apply, twoPartAlpha₂_apply]

end TwoPartRegularityBalance

/-! ### 2. Closed-Form Interior Convex Combination -/

section TwoPartInteriorVec

/-- Outside `[min α β, max α β]`, the two-part interior weights are strictly positive and sum to
`1`. -/
theorem weights_pos_and_sum_of_notMem_Icc {V : Type*} {V₁ V₂ : Finset V}
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty) {α β c : ℝ}
    (hc : c ∉ Set.Icc (min α β) (max α β)) :
    0 < ((c - α) * (V₁.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) ∧
    0 < ((c - β) * (V₂.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) ∧
    ((c - α) * (V₁.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) +
      ((c - β) * (V₂.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) = 1 := by
  have h1 : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁.card_pos
  have h2 : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr hV₂.card_pos
  have hlt_or_gt : c < min α β ∨ max α β < c := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
    exact hc
  rcases hlt_or_gt with hlt | hgt
  · have hcα : c - α < 0 := sub_neg.mpr (lt_of_lt_of_le hlt (min_le_left α β))
    have hcβ : c - β < 0 := sub_neg.mpr (lt_of_lt_of_le hlt (min_le_right α β))
    have hn₁ : (c - α) * (V₁.card : ℝ) < 0 := mul_neg_of_neg_of_pos hcα h1
    have hn₂ : (c - β) * (V₂.card : ℝ) < 0 := mul_neg_of_neg_of_pos hcβ h2
    have hden : (c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ) < 0 := add_neg hn₁ hn₂
    exact ⟨div_pos_of_neg_of_neg hn₁ hden, div_pos_of_neg_of_neg hn₂ hden,
      by rw [← add_div, div_self hden.ne]⟩
  · have hcα : 0 < c - α := sub_pos.mpr (lt_of_le_of_lt (le_max_left α β) hgt)
    have hcβ : 0 < c - β := sub_pos.mpr (lt_of_le_of_lt (le_max_right α β) hgt)
    have hp₁ : 0 < (c - α) * (V₁.card : ℝ) := mul_pos hcα h1
    have hp₂ : 0 < (c - β) * (V₂.card : ℝ) := mul_pos hcβ h2
    have hden : 0 < (c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ) := add_pos hp₁ hp₂
    exact ⟨div_pos hp₁ hden, div_pos hp₂ hden, by rw [← add_div, div_self hden.ne']⟩

variable {V : Type*} [DecidableEq V]

/-- Closed-form interior convex combination of `charVec V₁` and
`charVec V₂` with weights `((c - α) |V₁|) / ((c - α) |V₁| + (c - β) |V₂|)` and
`((c - β) |V₂|) / ((c - α) |V₁| + (c - β) |V₂|)`. -/
@[expose] noncomputable def twoPartInteriorVec (V₁ V₂ : Finset V) (α β c : ℝ) : V → ℝ :=
  (((c - α) * (V₁.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) •
      charVec V₁ +
    (((c - β) * (V₂.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) •
      charVec V₂

theorem twoPartInteriorVec_def (V₁ V₂ : Finset V) (α β c : ℝ) :
    twoPartInteriorVec V₁ V₂ α β c =
      (((c - α) * (V₁.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) •
          charVec V₁ +
        (((c - β) * (V₂.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) •
          charVec V₂ := rfl

@[simp, grind =]
theorem twoPartInteriorVec_apply (V₁ V₂ : Finset V) (α β c : ℝ) (i : V) :
    twoPartInteriorVec V₁ V₂ α β c i =
      (((c - α) * (V₁.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) *
          charVec V₁ i +
        (((c - β) * (V₂.card : ℝ)) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) *
          charVec V₂ i := rfl

/-- Outside `[min α β, max α β]`, `twoPartInteriorVec V₁ V₂ α β c` lies in the open segment joining
`charVec V₁` and `charVec V₂`. -/
theorem twoPartInteriorVec_mem_openSegment {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) {α β c : ℝ} (hc : c ∉ Set.Icc (min α β) (max α β)) :
    twoPartInteriorVec V₁ V₂ α β c ∈ openSegment ℝ (charVec V₁) (charVec V₂) := by
  obtain ⟨hy₁, hy₂, hsum⟩ := weights_pos_and_sum_of_notMem_Icc hV₁ hV₂ hc
  exact ⟨_, _, hy₁, hy₂, hsum, (twoPartInteriorVec_def V₁ V₂ α β c).symm⟩

/-- Outside `[min α β, max α β]`, `twoPartInteriorVec V₁ V₂ α β c` lies in the closed segment
joining `charVec V₁` and `charVec V₂`. -/
theorem twoPartInteriorVec_mem_segment {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) {α β c : ℝ} (hc : c ∉ Set.Icc (min α β) (max α β)) :
    twoPartInteriorVec V₁ V₂ α β c ∈ segment ℝ (charVec V₁) (charVec V₂) :=
  openSegment_subset_segment ℝ _ _ (twoPartInteriorVec_mem_openSegment hV₁ hV₂ hc)

/-- Outside `[min α β, max α β]`, `twoPartInteriorVec V₁ V₂ α β c` belongs to `stdSimplexVec V`. -/
theorem twoPartInteriorVec_mem_stdSimplexVec {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) {α β c : ℝ} (hc : c ∉ Set.Icc (min α β) (max α β)) :
    twoPartInteriorVec V₁ V₂ α β c ∈ stdSimplexVec V := by
  obtain ⟨a, b, ha, hb, hab, heq⟩ := twoPartInteriorVec_mem_segment hV₁ hV₂ hc
  rw [← heq]
  exact convex_stdSimplexVec V (charVec_mem_stdSimplexVec hV₁) (charVec_mem_stdSimplexVec hV₂)
    ha hb hab

/-- For disjoint nonempty `V₁, V₂` and `α ≠ β`, `twoPartInteriorVec V₁ V₂ α β c` is not a
characteristic vector when `c ∉ [min α β, max α β]`. -/
theorem not_isCharVec_twoPartInteriorVec {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) (hdisj : Disjoint V₁ V₂) {α β c : ℝ} (hαβ : α ≠ β)
    (hc : c ∉ Set.Icc (min α β) (max α β)) :
    ¬ IsCharVec (twoPartInteriorVec V₁ V₂ α β c) := by
  rintro ⟨S, _, hS_eq⟩
  obtain ⟨i₁, hi₁⟩ := hV₁
  obtain ⟨i₂, hi₂⟩ := hV₂
  obtain ⟨hy₁, hy₂, _⟩ := weights_pos_and_sum_of_notMem_Icc ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hc
  have h1pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₁, hi₁⟩)
  have h2pos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₂, hi₂⟩)
  have hden_ne : (c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hy₁; exact lt_irrefl 0 hy₁
  have hval₁ : twoPartInteriorVec V₁ V₂ α β c i₁ =
      (c - α) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) := by
    rw [twoPartInteriorVec_apply, charVec_of_mem hi₁,
      charVec_of_notMem (Finset.disjoint_left.mp hdisj hi₁), mul_zero, add_zero,
      div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ h1pos.ne', mul_one]
  have hval₂ : twoPartInteriorVec V₁ V₂ α β c i₂ =
      (c - β) / ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) := by
    rw [twoPartInteriorVec_apply, charVec_of_notMem (Finset.disjoint_right.mp hdisj hi₂),
      charVec_of_mem hi₂, mul_zero, zero_add, div_mul_eq_mul_div, mul_assoc,
      mul_inv_cancel₀ h2pos.ne', mul_one]
  have hpos₁ : 0 < twoPartInteriorVec V₁ V₂ α β c i₁ := by
    rw [twoPartInteriorVec_apply, charVec_of_mem hi₁,
      charVec_of_notMem (Finset.disjoint_left.mp hdisj hi₁), mul_zero, add_zero]
    exact mul_pos hy₁ (inv_pos.mpr h1pos)
  have hpos₂ : 0 < twoPartInteriorVec V₁ V₂ α β c i₂ := by
    rw [twoPartInteriorVec_apply, charVec_of_notMem (Finset.disjoint_right.mp hdisj hi₂),
      charVec_of_mem hi₂, mul_zero, zero_add]
    exact mul_pos hy₂ (inv_pos.mpr h2pos)
  have hi₁S : i₁ ∈ S := by
    by_contra hn; rw [hS_eq, charVec_of_notMem hn] at hpos₁; exact lt_irrefl 0 hpos₁
  have hi₂S : i₂ ∈ S := by
    by_contra hn; rw [hS_eq, charVec_of_notMem hn] at hpos₂; exact lt_irrefl 0 hpos₂
  have heq : twoPartInteriorVec V₁ V₂ α β c i₁ = twoPartInteriorVec V₁ V₂ α β c i₂ := by
    rw [hS_eq, charVec_of_mem hi₁S, charVec_of_mem hi₂S]
  rw [hval₁, hval₂, div_left_inj₀ hden_ne] at heq
  exact hαβ (by linarith)

/-- For disjoint nonempty `V₁, V₂` and `α ≠ β`, `twoPartInteriorVec V₁ V₂ α β c` is distinct from
`charVec (V₁ ∪ V₂)` when `c ∉ [min α β, max α β]`. -/
theorem twoPartInteriorVec_ne_charVec_union {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) (hdisj : Disjoint V₁ V₂) {α β c : ℝ} (hαβ : α ≠ β)
    (hc : c ∉ Set.Icc (min α β) (max α β)) :
    twoPartInteriorVec V₁ V₂ α β c ≠ charVec (V₁ ∪ V₂) :=
  fun h ↦ not_isCharVec_twoPartInteriorVec hV₁ hV₂ hdisj hαβ hc
    (h ▸ isCharVec_charVec (hV₁.mono Finset.subset_union_left))

private lemma charVec_union_eq_smul_add_smul {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hdisj : Disjoint V₁ V₂) :
    ((V₁.card : ℝ) / ((V₁ ∪ V₂).card : ℝ)) • charVec V₁ +
      ((V₂.card : ℝ) / ((V₁ ∪ V₂).card : ℝ)) • charVec V₂ = charVec (V₁ ∪ V₂) := by
  have h1ne : (V₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV₁.card_pos.ne'
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi₁ : i ∈ V₁
  · have hi₂ : i ∉ V₂ := Finset.disjoint_left.mp hdisj hi₁
    have hi₁₂ : i ∈ V₁ ∪ V₂ := Finset.mem_union_left _ hi₁
    rw [charVec_of_mem hi₁, charVec_of_notMem hi₂, charVec_of_mem hi₁₂, mul_zero, add_zero,
      div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ h1ne, one_mul]
  · by_cases hi₂ : i ∈ V₂
    · have h2ne : (V₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi₂⟩).ne'
      have hi₁₂ : i ∈ V₁ ∪ V₂ := Finset.mem_union_right _ hi₂
      rw [charVec_of_notMem hi₁, charVec_of_mem hi₂, charVec_of_mem hi₁₂, mul_zero, zero_add,
        div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ h2ne, one_mul]
    · have hi₁₂ : i ∉ V₁ ∪ V₂ := fun h ↦ (Finset.mem_union.mp h).elim hi₁ hi₂
      rw [charVec_of_notMem hi₁, charVec_of_notMem hi₂, charVec_of_notMem hi₁₂, mul_zero,
        mul_zero, add_zero]

end TwoPartInteriorVec

/-! ### 3. Segment Intersections in Regular and Non-Regular Cases -/

section TwoPartSegmentKKT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Outside `[min α β, max α β]`, `twoPartInteriorVec V₁ V₂ α β c` has finite support `V₁ ∪ V₂`. -/
theorem suppFinset_twoPartInteriorVec_eq {V₁ V₂ : Finset V} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) {α β c : ℝ} (hc : c ∉ Set.Icc (min α β) (max α β)) :
    suppFinset (twoPartInteriorVec V₁ V₂ α β c) = V₁ ∪ V₂ := by
  obtain ⟨hy₁, hy₂, _⟩ := weights_pos_and_sum_of_notMem_Icc hV₁ hV₂ hc
  have h1 : (0 : ℝ) < ((V₁.card : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hV₁.card_pos)
  have h2 : (0 : ℝ) < ((V₂.card : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hV₂.card_pos)
  ext i
  rw [mem_suppFinset_iff, twoPartInteriorVec_apply, Finset.mem_union]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    rw [charVec_of_notMem hnot.1, charVec_of_notMem hnot.2, mul_zero, mul_zero, add_zero] at hne
    exact hne rfl
  · rintro (hi₁ | hi₂)
    · have hpos : 0 < (((c - α) * (V₁.card : ℝ)) /
            ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) * charVec V₁ i +
          (((c - β) * (V₂.card : ℝ)) /
            ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) * charVec V₂ i := by
        rw [charVec_of_mem hi₁]
        exact add_pos_of_pos_of_nonneg (mul_pos hy₁ h1) (mul_nonneg hy₂.le (charVec_nonneg V₂ i))
      exact hpos.ne'
    · have hpos : 0 < (((c - α) * (V₁.card : ℝ)) /
            ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) * charVec V₁ i +
          (((c - β) * (V₂.card : ℝ)) /
            ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))) * charVec V₂ i := by
        rw [charVec_of_mem hi₂]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hy₁.le (charVec_nonneg V₁ i)) (mul_pos hy₂ h2)
      exact hpos.ne'

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Two-part open-segment generalized KKT balance equation**: for an
equitable bipartition `![V₁, V₂]` and strictly positive convex weights `y₁, y₂` (`y₁ + y₂ = 1`),
`y₁ • charVec V₁ + y₂ • charVec V₂ ∈ gkktSet G c` holds if and only if
`(c - twoPartAlpha₂ G V₁ V₂) * y₁ / |V₁| = (c - twoPartAlpha₁ G V₁ V₂) * y₂ / |V₂|`. -/
theorem smul_charVec_add_smul_charVec_mem_gkktSet_iff {V₁ V₂ : Finset V}
    (hhr : IsEquitableFamily G ![V₁, V₂]) {c y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hy₁₂ : y₁ + y₂ = 1) :
    y₁ • charVec V₁ + y₂ • charVec V₂ ∈ gkktSet G c ↔
      (c - twoPartAlpha₂ G V₁ V₂) * y₁ / (V₁.card : ℝ) =
        (c - twoPartAlpha₁ G V₁ V₂) * y₂ / (V₂.card : ℝ) := by
  have hy_mem : ![y₁, y₂] ∈ simplexRelInt (Finset.univ : Finset (Fin 2)) := by
    rw [mem_simplexRelInt_univ_iff, mem_stdSimplexVec_iff, Fin.forall_fin_two, Fin.forall_fin_two,
      Fin.sum_univ_two]
    exact ⟨⟨⟨hy₁.le, hy₂.le⟩, hy₁₂⟩, hy₁, hy₂⟩
  have hsum_vec : (∑ ℓ : Fin 2, (![y₁, y₂] : Fin 2 → ℝ) ℓ • charVec (![V₁, V₂] ℓ)) =
      y₁ • charVec V₁ + y₂ • charVec V₂ := by
    rw [Fin.sum_univ_two]; rfl
  rw [← hsum_vec, sum_smul_charVec_mem_gkktSet_iff_mem_relIntKKTSet G hhr hy_mem,
    mem_relIntKKTSet_univ_iff (isSymm_densityMatrix_add_smul_inv_partCardDiag G ![V₁, V₂] c),
    and_iff_right hy_mem]
  have h1ne : (V₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hhr.nonempty 0).card_pos.ne'
  have h2ne : (V₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hhr.nonempty 1).card_pos.ne'
  have hm0 := densityMatrix_add_smul_inv_partCardDiag_mulVec_apply G hhr.nonempty c ![y₁, y₂] 0
  have hm1 := densityMatrix_add_smul_inv_partCardDiag_mulVec_apply G hhr.nonempty c ![y₁, y₂] 1
  rw [Fin.sum_univ_two] at hm0 hm1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
  have hconst : (∃ lam : ℝ,
      ∀ i : Fin 2, ((densityMatrix G ![V₁, V₂] + c • (partCardDiag ![V₁, V₂])⁻¹) *ᵥ ![y₁, y₂]) i =
        lam) ↔
      ((densityMatrix G ![V₁, V₂] + c • (partCardDiag ![V₁, V₂])⁻¹) *ᵥ ![y₁, y₂]) 0 =
        ((densityMatrix G ![V₁, V₂] + c • (partCardDiag ![V₁, V₂])⁻¹) *ᵥ ![y₁, y₂]) 1 := by
    simp only [Fin.forall_fin_two]
    exact ⟨fun ⟨lam, h0, h1⟩ ↦ h0.trans h1.symm, fun h ↦ ⟨_, rfl, h.symm⟩⟩
  rw [hconst, hm0, hm1, twoPartAlpha₁_apply, twoPartAlpha₂_apply]
  have hlhs : (c - (V₁.card : ℝ) * ((G.edgeDensity V₂ V₁ : ℝ) - (G.edgeDensity V₁ V₁ : ℝ))) * y₁ /
      (V₁.card : ℝ) = c * ((V₁.card : ℝ))⁻¹ * y₁ -
      ((G.edgeDensity V₂ V₁ : ℝ) - (G.edgeDensity V₁ V₁ : ℝ)) * y₁ := by
    field_simp
  have hrhs : (c - (V₂.card : ℝ) * ((G.edgeDensity V₁ V₂ : ℝ) - (G.edgeDensity V₂ V₂ : ℝ))) * y₂ /
      (V₂.card : ℝ) = c * ((V₂.card : ℝ))⁻¹ * y₂ -
      ((G.edgeDensity V₁ V₂ : ℝ) - (G.edgeDensity V₂ V₂ : ℝ)) * y₂ := by
    field_simp
  rw [hlhs, hrhs]
  constructor <;> intro h <;> linarith

private lemma endpoints_mem_gkktSet_of_isEquitableFamily {V₁ V₂ : Finset V}
    (hhr : IsEquitableFamily G ![V₁, V₂]) (c : ℝ) :
    charVec V₁ ∈ gkktSet G c ∧ charVec V₂ ∈ gkktSet G c := by
  obtain ⟨hreg, _, _⟩ :=
    (isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq G ![V₁, V₂]).mp hhr
  exact ⟨(charVec_mem_gkktSet_iff G (hreg 0).1).mpr (hreg 0).2,
    (charVec_mem_gkktSet_iff G (hreg 1).1).mpr (hreg 1).2⟩

/-- **Segment intersection in the regular induced-union case**:
if `![V₁, V₂]` is equitable for `G` and `G.induce (V₁ ∪ V₂)` is regular, then
`twoPartAlpha₁ G V₁ V₂ = twoPartAlpha₂ G V₁ V₂`, and
`gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂)` equals the entire segment when
`c = twoPartAlpha₁ G V₁ V₂` and equals `{charVec V₁, charVec V₂, charVec (V₁ ∪ V₂)}` when
`c ≠ twoPartAlpha₁ G V₁ V₂`. -/
theorem gkktSet_inter_segment_of_isRegularOfDegree
    {V₁ V₂ : Finset V} (hhr : IsEquitableFamily G ![V₁, V₂])
    (hreg : ∃ d : ℕ, (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsRegularOfDegree d) :
    twoPartAlpha₁ G V₁ V₂ = twoPartAlpha₂ G V₁ V₂ ∧
      (∀ c : ℝ, c = twoPartAlpha₁ G V₁ V₂ →
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) =
          segment ℝ (charVec V₁) (charVec V₂)) ∧
      (∀ c : ℝ, c ≠ twoPartAlpha₁ G V₁ V₂ →
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) =
          {charVec V₁, charVec V₂, charVec (V₁ ∪ V₂)}) := by
  have hbal := (isRegularOfDegree_induce_union_iff_alpha_eq G hhr).mp hreg
  have hV₁ : V₁.Nonempty := hhr.nonempty 0
  have hV₂ : V₂.Nonempty := hhr.nonempty 1
  have hdisj : Disjoint V₁ V₂ := hhr.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)
  have hV₁₂ : (V₁ ∪ V₂).Nonempty := hV₁.mono Finset.subset_union_left
  refine ⟨hbal, ?_, ?_⟩
  · rintro c rfl
    obtain ⟨hc₁, hc₂⟩ := endpoints_mem_gkktSet_of_isEquitableFamily G hhr (twoPartAlpha₁ G V₁ V₂)
    refine Set.inter_eq_right.mpr ((openSegment_subset_iff_segment_subset hc₁ hc₂).mp ?_)
    rintro _ ⟨y₁, y₂, hy₁, hy₂, hy₁₂, rfl⟩
    rw [smul_charVec_add_smul_charVec_mem_gkktSet_iff G hhr hy₁ hy₂ hy₁₂, ← hbal, sub_self,
      zero_mul, zero_div, zero_mul, zero_div]
  · intro c hc
    obtain ⟨hc₁, hc₂⟩ := endpoints_mem_gkktSet_of_isEquitableFamily G hhr c
    have hc₁₂_gkkt : charVec (V₁ ∪ V₂) ∈ gkktSet G c :=
      (charVec_mem_gkktSet_iff G hV₁₂).mpr hreg
    have hcard_u : ((V₁ ∪ V₂).card : ℝ) = (V₁.card : ℝ) + (V₂.card : ℝ) :=
      mod_cast Finset.card_union_of_disjoint hdisj
    have hpos_u : (0 : ℝ) < ((V₁ ∪ V₂).card : ℝ) := Nat.cast_pos.mpr hV₁₂.card_pos
    have hc₁₂_seg : charVec (V₁ ∪ V₂) ∈ segment ℝ (charVec V₁) (charVec V₂) :=
      ⟨(V₁.card : ℝ) / ((V₁ ∪ V₂).card : ℝ), (V₂.card : ℝ) / ((V₁ ∪ V₂).card : ℝ),
        by positivity, by positivity,
        by rw [← add_div, ← hcard_u, div_self hpos_u.ne'],
        charVec_union_eq_smul_add_smul hV₁ hdisj⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hxg, hxseg⟩
      rw [← insert_endpoints_openSegment] at hxseg
      rcases hxseg with rfl | rfl | hxopen
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · obtain ⟨y₁, y₂, hy₁, hy₂, hy₁₂, rfl⟩ := hxopen
        have heq := (smul_charVec_add_smul_charVec_mem_gkktSet_iff G hhr hy₁ hy₂ hy₁₂).mp hxg
        rw [← hbal] at heq
        have hsub_ne : c - twoPartAlpha₁ G V₁ V₂ ≠ 0 := sub_ne_zero.mpr hc
        have h1pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁.card_pos
        have h2pos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr hV₂.card_pos
        have hratio : y₁ / (V₁.card : ℝ) = y₂ / (V₂.card : ℝ) := by
          rw [mul_div_assoc, mul_div_assoc] at heq
          exact mul_left_cancel₀ hsub_ne heq
        have hy₁_eq : y₁ = (V₁.card : ℝ) / ((V₁ ∪ V₂).card : ℝ) := by
          have hmul : y₁ * (V₂.card : ℝ) = y₂ * (V₁.card : ℝ) :=
            (div_eq_div_iff h1pos.ne' h2pos.ne').mp hratio
          rw [eq_div_iff hpos_u.ne', hcard_u]
          nlinarith
        have hy₂_eq : y₂ = (V₂.card : ℝ) / ((V₁ ∪ V₂).card : ℝ) := by
          rw [eq_div_iff hpos_u.ne']
          have h1 : y₁ * ((V₁ ∪ V₂).card : ℝ) = (V₁.card : ℝ) :=
            (eq_div_iff hpos_u.ne').mp hy₁_eq
          nlinarith
        rw [hy₁_eq, hy₂_eq, charVec_union_eq_smul_add_smul hV₁ hdisj]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rintro x (rfl | rfl | rfl)
      · exact ⟨hc₁, left_mem_segment ℝ _ _⟩
      · exact ⟨hc₂, right_mem_segment ℝ _ _⟩
      · exact ⟨hc₁₂_gkkt, hc₁₂_seg⟩

/-- Existential parameter form of `gkktSet_inter_segment_of_isRegularOfDegree`. -/
theorem exists_param_gkktSet_inter_segment_of_isRegularOfDegree
    {V₁ V₂ : Finset V} (hhr : IsEquitableFamily G ![V₁, V₂])
    (hreg : ∃ d : ℕ, (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsRegularOfDegree d) :
    ∃ cStar : ℝ,
      (∀ c : ℝ, c = cStar →
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) =
          segment ℝ (charVec V₁) (charVec V₂)) ∧
      (∀ c : ℝ, c ≠ cStar →
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) =
          {charVec V₁, charVec V₂, charVec (V₁ ∪ V₂)}) :=
  ⟨twoPartAlpha₁ G V₁ V₂, (gkktSet_inter_segment_of_isRegularOfDegree G hhr hreg).2⟩

/-- The real convex hull of `{a, b}` equals `Set.Icc (min a b) (max a b)`. -/
theorem convexHull_pair_real_eq_Icc (a b : ℝ) :
    convexHull ℝ ({a, b} : Set ℝ) = Set.Icc (min a b) (max a b) := by
  rw [convexHull_pair, segment_eq_Icc']

/-- Outside `[min α₁ α₂, max α₁ α₂]`, `twoPartInteriorVec V₁ V₂ α₁ α₂ c` belongs to `gkktSet G c`
for an equitable bipartition `![V₁, V₂]`. -/
theorem twoPartInteriorVec_mem_gkktSet {V₁ V₂ : Finset V}
    (hhr : IsEquitableFamily G ![V₁, V₂]) {c : ℝ}
    (hc : c ∉ Set.Icc (min (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂))
      (max (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂))) :
    twoPartInteriorVec V₁ V₂ (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂) c ∈ gkktSet G c := by
  have hV₁ : V₁.Nonempty := hhr.nonempty 0
  have hV₂ : V₂.Nonempty := hhr.nonempty 1
  obtain ⟨hy₁, hy₂, hy₁₂⟩ := weights_pos_and_sum_of_notMem_Icc hV₁ hV₂ hc
  rw [twoPartInteriorVec_def, smul_charVec_add_smul_charVec_mem_gkktSet_iff G hhr hy₁ hy₂ hy₁₂]
  have h1ne : (V₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV₁.card_pos.ne'
  have h2ne : (V₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV₂.card_pos.ne'
  field_simp

/-- **Segment intersection in the non-regular induced-union case**: if `![V₁, V₂]` is equitable for
`G` and `G.induce (V₁ ∪ V₂)` is not regular, then `twoPartAlpha₁ G V₁ V₂ ≠ twoPartAlpha₂ G V₁ V₂`
and for `I = convexHull ℝ {twoPartAlpha₁ G V₁ V₂, twoPartAlpha₂ G V₁ V₂}`,
`gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂)` equals `{charVec V₁, charVec V₂}` for all
`c ∈ I` and equals `{charVec V₁, charVec V₂, xc}` for `xc = twoPartInteriorVec ... c` when
`c ∉ I`, with `suppFinset xc = V₁ ∪ V₂`, `xc ≠ charVec (V₁ ∪ V₂)`, and `¬ IsCharVec xc`. -/
theorem gkktSet_inter_segment_of_not_isRegularOfDegree
    {V₁ V₂ : Finset V} (hhr : IsEquitableFamily G ![V₁, V₂])
    (hnreg : ¬ ∃ d : ℕ, (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsRegularOfDegree d) :
    let I : Set ℝ := convexHull ℝ ({twoPartAlpha₁ G V₁ V₂, twoPartAlpha₂ G V₁ V₂} : Set ℝ)
    twoPartAlpha₁ G V₁ V₂ ≠ twoPartAlpha₂ G V₁ V₂ ∧
      (∀ c ∈ I,
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) = {charVec V₁, charVec V₂}) ∧
      (∀ c ∉ I,
        let xc := twoPartInteriorVec V₁ V₂ (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂) c
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) = {charVec V₁, charVec V₂, xc} ∧
          suppFinset xc = V₁ ∪ V₂ ∧ xc ≠ charVec (V₁ ∪ V₂) ∧ ¬ IsCharVec xc) := by
  intro I
  have hV₁ : V₁.Nonempty := hhr.nonempty 0
  have hV₂ : V₂.Nonempty := hhr.nonempty 1
  have hdisj : Disjoint V₁ V₂ := hhr.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)
  set α : ℝ := twoPartAlpha₁ G V₁ V₂
  set β : ℝ := twoPartAlpha₂ G V₁ V₂
  have hI : I = Set.Icc (min α β) (max α β) := convexHull_pair_real_eq_Icc α β
  have hαβ : α ≠ β := fun h ↦
    hnreg ((isRegularOfDegree_induce_union_iff_alpha_eq G hhr).mpr h)
  have h1pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁.card_pos
  have h2pos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr hV₂.card_pos
  refine ⟨hαβ, ?_, ?_⟩
  · intro c hc
    rw [hI] at hc
    obtain ⟨hc₁, hc₂⟩ := endpoints_mem_gkktSet_of_isEquitableFamily G hhr c
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hxg, hxseg⟩
      rw [← insert_endpoints_openSegment] at hxseg
      rcases hxseg with rfl | rfl | ⟨y₁, y₂, hy₁, hy₂, hy₁₂, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exfalso
        have heq := (smul_charVec_add_smul_charVec_mem_gkktSet_iff G hhr hy₁ hy₂ hy₁₂).mp hxg
        have hmul : (c - β) * y₁ * (V₂.card : ℝ) = (c - α) * y₂ * (V₁.card : ℝ) :=
          (div_eq_div_iff h1pos.ne' h2pos.ne').mp heq
        rcases lt_or_gt_of_ne hαβ with hlt | hgt
        · rw [Set.mem_Icc, min_eq_left hlt.le, max_eq_right hlt.le] at hc
          have hp₁ : (c - β) * y₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc.2) hy₁.le
          have hp₂ : 0 ≤ (c - α) * y₂ := mul_nonneg (sub_nonneg.mpr hc.1) hy₂.le
          have h0 : (c - α) * y₂ = 0 := by nlinarith
          have h0' : (c - β) * y₁ = 0 := by nlinarith
          exact hαβ (by
            linarith [(mul_eq_zero.mp h0).resolve_right hy₂.ne',
              (mul_eq_zero.mp h0').resolve_right hy₁.ne'])
        · rw [Set.mem_Icc, min_eq_right hgt.le, max_eq_left hgt.le] at hc
          have hp₁ : 0 ≤ (c - β) * y₁ := mul_nonneg (sub_nonneg.mpr hc.1) hy₁.le
          have hp₂ : (c - α) * y₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc.2) hy₂.le
          have h0 : (c - α) * y₂ = 0 := by nlinarith
          have h0' : (c - β) * y₁ = 0 := by nlinarith
          exact hαβ (by
            linarith [(mul_eq_zero.mp h0).resolve_right hy₂.ne',
              (mul_eq_zero.mp h0').resolve_right hy₁.ne'])
    · rintro x (rfl | rfl)
      · exact ⟨hc₁, left_mem_segment ℝ _ _⟩
      · exact ⟨hc₂, right_mem_segment ℝ _ _⟩
  · intro c hc
    rw [hI] at hc
    obtain ⟨hc₁, hc₂⟩ := endpoints_mem_gkktSet_of_isEquitableFamily G hhr c
    refine ⟨?_, suppFinset_twoPartInteriorVec_eq hV₁ hV₂ hc,
      twoPartInteriorVec_ne_charVec_union hV₁ hV₂ hdisj hαβ hc,
      not_isCharVec_twoPartInteriorVec hV₁ hV₂ hdisj hαβ hc⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hxg, hxseg⟩
      rw [← insert_endpoints_openSegment] at hxseg
      rcases hxseg with rfl | rfl | ⟨y₁, y₂, hy₁, hy₂, hy₁₂, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have heq := (smul_charVec_add_smul_charVec_mem_gkktSet_iff G hhr hy₁ hy₂ hy₁₂).mp hxg
        have hmul : (c - β) * y₁ * (V₂.card : ℝ) = (c - α) * y₂ * (V₁.card : ℝ) :=
          (div_eq_div_iff h1pos.ne' h2pos.ne').mp heq
        obtain ⟨hw₁, _, _⟩ := weights_pos_and_sum_of_notMem_Icc hV₁ hV₂ hc
        have hden_ne : (c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ) ≠ 0 := by
          intro h0; rw [h0, div_zero] at hw₁; exact lt_irrefl 0 hw₁
        have hy₁_eq : y₁ = ((c - α) * (V₁.card : ℝ)) /
            ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) := by
          rw [eq_div_iff hden_ne]
          calc
            y₁ * ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))
                = y₁ * (c - α) * (V₁.card : ℝ) + (c - β) * y₁ * (V₂.card : ℝ) := by ring
            _ = (y₁ + y₂) * ((c - α) * (V₁.card : ℝ)) := by rw [hmul]; ring
            _ = (c - α) * (V₁.card : ℝ) := by rw [hy₁₂, one_mul]
        have hy₂_eq : y₂ = ((c - β) * (V₂.card : ℝ)) /
            ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ)) := by
          rw [eq_div_iff hden_ne]
          calc
            y₂ * ((c - α) * (V₁.card : ℝ) + (c - β) * (V₂.card : ℝ))
                = (c - α) * y₂ * (V₁.card : ℝ) + y₂ * (c - β) * (V₂.card : ℝ) := by ring
            _ = (y₁ + y₂) * ((c - β) * (V₂.card : ℝ)) := by rw [← hmul]; ring
            _ = (c - β) * (V₂.card : ℝ) := by rw [hy₁₂, one_mul]
        rw [hy₁_eq, hy₂_eq, ← twoPartInteriorVec_def]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rintro x (rfl | rfl | rfl)
      · exact ⟨hc₁, left_mem_segment ℝ _ _⟩
      · exact ⟨hc₂, right_mem_segment ℝ _ _⟩
      · exact ⟨twoPartInteriorVec_mem_gkktSet G hhr hc,
          twoPartInteriorVec_mem_segment hV₁ hV₂ hc⟩

/-- Existential interval form of `gkktSet_inter_segment_of_not_isRegularOfDegree`. -/
theorem exists_Icc_gkktSet_inter_segment_of_not_isRegularOfDegree
    {V₁ V₂ : Finset V} (hhr : IsEquitableFamily G ![V₁, V₂])
    (hnreg : ¬ ∃ d : ℕ, (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsRegularOfDegree d) :
    ∃ a b : ℝ, a < b ∧
      (∀ c ∈ Set.Icc a b,
        gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) = {charVec V₁, charVec V₂}) ∧
      (∀ c ∉ Set.Icc a b,
        ∃ xc ∈ stdSimplexVec V, suppFinset xc = V₁ ∪ V₂ ∧ xc ≠ charVec (V₁ ∪ V₂) ∧
          ¬ IsCharVec xc ∧
          gkktSet G c ∩ segment ℝ (charVec V₁) (charVec V₂) =
            {charVec V₁, charVec V₂, xc}) := by
  obtain ⟨hαβ, hIn, hOut⟩ := gkktSet_inter_segment_of_not_isRegularOfDegree G hhr hnreg
  have hV₁ : V₁.Nonempty := hhr.nonempty 0
  have hV₂ : V₂.Nonempty := hhr.nonempty 1
  have hI : convexHull ℝ ({twoPartAlpha₁ G V₁ V₂, twoPartAlpha₂ G V₁ V₂} : Set ℝ) =
      Set.Icc (min (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂))
        (max (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂)) :=
    convexHull_pair_real_eq_Icc _ _
  refine ⟨min (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂),
    max (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂), min_lt_max.mpr hαβ, ?_, ?_⟩
  · intro c hc
    exact hIn c (hI.symm ▸ hc)
  · intro c hc
    obtain ⟨hinter, hsupp, hne_u, hnchar⟩ := hOut c (hI.symm ▸ hc)
    exact ⟨twoPartInteriorVec V₁ V₂ (twoPartAlpha₁ G V₁ V₂) (twoPartAlpha₂ G V₁ V₂) c,
      twoPartInteriorVec_mem_stdSimplexVec hV₁ hV₂ hc, hsupp, hne_u, hnchar, hinter⟩

end TwoPartSegmentKKT

/-- Joint witness for regular and non-regular two-part segment KKT theorems. -/
theorem segment_regular_and_nonregular_witness :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let V₁ : Finset (Fin 2) := {0}
    let V₂ : Finset (Fin 2) := {1}
    let G₂ : SimpleGraph (Fin 3) := starGraph (2 : Fin 3)
    let W₁ : Finset (Fin 3) := {0, 1}
    let W₂ : Finset (Fin 3) := {2}
    let s₁ := segment ℝ (charVec V₁) (charVec V₂)
    let s₂ := segment ℝ (charVec W₁) (charVec W₂)
    IsEquitableFamily G₁ ![V₁, V₂] ∧
      (∃ d : ℕ, (G₁.induce ((V₁ ∪ V₂ : Finset (Fin 2)) : Set (Fin 2))).IsRegularOfDegree d) ∧
      (∃ cStar, (∀ c, c = cStar → gkktSet G₁ c ∩ s₁ = s₁) ∧
        (∀ c, c ≠ cStar →
          gkktSet G₁ c ∩ s₁ = {charVec V₁, charVec V₂, charVec (V₁ ∪ V₂)})) ∧
      IsEquitableFamily G₂ ![W₁, W₂] ∧
      ¬ (∃ d : ℕ, (G₂.induce ((W₁ ∪ W₂ : Finset (Fin 3)) : Set (Fin 3))).IsRegularOfDegree d) ∧
      (∃ a b, a < b ∧
        (∀ c ∈ Set.Icc a b, gkktSet G₂ c ∩ s₂ = {charVec W₁, charVec W₂}) ∧
        (∀ c ∉ Set.Icc a b,
          ∃ xc ∈ stdSimplexVec (Fin 3), suppFinset xc = W₁ ∪ W₂ ∧
            xc ≠ charVec (W₁ ∪ W₂) ∧ ¬ IsCharVec xc ∧
            gkktSet G₂ c ∩ s₂ = {charVec W₁, charVec W₂, xc})) := by
  intro G₁ V₁ V₂ G₂ W₁ W₂ s₁ s₂
  have r₁ : IsEquitableFamily G₁ ![V₁, V₂] :=
    IsClique.isEquitableFamily (by simp [G₁]) (fun ℓ ↦ by fin_cases ℓ <;> simp [V₁, V₂])
      (fun i j h ↦ by
        dsimp [V₁, V₂]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
      fun _ ↦ Finset.subset_univ _
  have g₁ : ∃ d : ℕ,
      (G₁.induce ((V₁ ∪ V₂ : Finset (Fin 2)) : Set (Fin 2))).IsRegularOfDegree d := by
    refine ⟨1, fun u ↦ ?_⟩
    rw [degree_induce_eq_card_filter_adj]
    exact (by decide : ∀ x : Fin 2,
      (({0} ∪ {1} : Finset (Fin 2)).filter ((⊤ : SimpleGraph (Fin 2)).Adj x)).card = 1) u.1
  have r₂ : IsEquitableFamily G₂ ![W₁, W₂] := by
    rw [isEquitableFamily_iff]
    refine ⟨fun ℓ ↦ by fin_cases ℓ <;> simp [W₁, W₂], fun i j h ↦ ?_, fun ℓ m ↦ ?_⟩
    · dsimp [W₁, W₂]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
    · fin_cases ℓ <;> fin_cases m
      · exact ⟨0, fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) | decide⟩
      · exact ⟨1, fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) | decide⟩
      · exact ⟨2, fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) | decide⟩
      · exact ⟨0, fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) | decide⟩
  have g₂ : ¬ ∃ d : ℕ,
      (G₂.induce ((W₁ ∪ W₂ : Finset (Fin 3)) : Set (Fin 3))).IsRegularOfDegree d := by
    rintro ⟨_, hd⟩
    refine absurd ((hd ⟨0, by simp [W₁]⟩).trans (hd ⟨2, by simp [W₂]⟩).symm) ?_
    simp only [degree_induce_eq_card_filter_adj]
    dsimp [G₂, W₁, W₂]
    decide +revert
  exact ⟨r₁, g₁, exists_param_gkktSet_inter_segment_of_isRegularOfDegree G₁ r₁ g₁, r₂, g₂,
    exists_Icc_gkktSet_inter_segment_of_not_isRegularOfDegree G₂ r₂ g₂⟩

end Papers.arxiv_2305_08519
