module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns
public import Papers.arxiv_2309_04813.UpperBound
public import Papers.arxiv_2309_04813.BlowUp

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2309_04813.LowerBound
import Papers.arxiv_2309_04813.MainUpper

/-!
# Concrete Figure Realizations and Joint Intended-Domain Non-Vacuity Witnesses

Formal verification of the concrete ordered hypergraph matchings illustrated in Section 3 and
Section 4 of Lisa Sauermann and Dmitrii Zakharov, *A Sharp Ramsey Theorem for Ordered Hypergraph
Matchings* (`arXiv:2309.04813`, `journal_version.tex`), together with
joint intended-domain non-vacuity checks on asymmetric non-unit clique weights:

1. **Partite and interval-wise partite examples (`figPartiteExample`, `figIntervalWiseExample`)**:
   `{{1, 4, 7}, {2, 5, 6}, {3, 8, 9}}` is `(1, 2)`-partite (`IsCompPartite`) yet not interval-wise
   `(1, 2)`-partite (`¬ IsIntervalWiseCompPartite`), whereas `{{1, 6, 7}, {2, 4, 5}, {3, 8, 9}}` is
   interval-wise `(1, 2)`-partite.
2. **$r$-partite and blow-up examples (`figRPartiteExample`, `figBlowUpExample_size`,
   `figBlowUpTikzExample`)**:
   `{{1, 5, 9}, {2, 6, 7}, {3, 4, 8}}` is 3-partite of size `3`, its blow-up
   `blowUp figPartiteExample figRPartiteExample` has size `9` and satisfies the blow-up clique
   bound for every 3-pattern, and the explicit 9-edge TikZ matching on `{1, ..., 27}` from
   Figure 4.2 is order-isomorphic to
   `blowUp figPartiteExample figRPartiteExample`.
3. **Joint non-vacuity witnesses (`exists_nonvacuity_witness_r2`,
   `exists_nonvacuity_witness_r3`)**:
   simultaneous non-degenerate `r = 2` and `r = 3` instances with asymmetric weights `m P ≥ 2`
   witnessing the lower-bound constructions alongside the multiparameter upper bound.

## Main declarations

- `compOneTwo`, `threeEdgeMatching`.
- `figPartiteExample`, `figPartiteExample_isCompPartite`,
  `figPartiteExample_not_isIntervalWiseCompPartite`, `figIntervalWiseExample`,
  `figIntervalWiseExample_isIntervalWiseCompPartite`.
- `figRPartiteExample`, `figRPartiteExample_isRPartite`, `figBlowUpExample_size`,
  `figBlowUpTikzExample`, `figBlowUpMap`, `figBlowUpTikzExample_size`,
  `figBlowUpTikzExample_maxCliqueSize_eq`.
- `exists_nonvacuity_witness_r2`, `exists_nonvacuity_witness_r3`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 3 (Figure `\label{fig:figure-examples-partite}`, lines 294–340):
  `figPartiteExample`, `figPartiteExample_isCompPartite`,
  `figPartiteExample_not_isIntervalWiseCompPartite`, `figIntervalWiseExample`,
  `figIntervalWiseExample_isIntervalWiseCompPartite`.
- Section 4 (Figure `\label{fig:figure-example-r-partite}`, lines 466–491;
  Figure `\label{fig:blow-up}`, lines 503–536): `figRPartiteExample`,
  `figRPartiteExample_isRPartite`, `figBlowUpExample_size`, `figBlowUpTikzExample`,
  `figBlowUpTikzExample_size`, `figBlowUpTikzExample_maxCliqueSize_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

section ExamplesAndNonVacuity

/-- The ordered partition `(1, 2)` of `3`. -/
def compOneTwo : Composition 3 where
  blocks := [1, 2]
  blocks_pos {x} hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  blocks_sum := by decide

@[simp] lemma compOneTwo_length : compOneTwo.length = 2 := rfl

private lemma compOneTwo_blocksFun_zero :
    compOneTwo.blocksFun ⟨0, by simp⟩ = 1 := rfl

private lemma compOneTwo_blocksFun_one :
    compOneTwo.blocksFun ⟨1, by simp⟩ = 2 := rfl

/-- Construct an ordered 3-uniform matching on `ℤ` from three pairwise disjoint 3-element edges. -/
def threeEdgeMatching (a b c : Finset ℤ)
    (ha : a.card = 3) (hb : b.card = 3) (hc : c.card = 3)
    (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c) :
    OrderedMatching 3 ℤ where
  edges := {a, b, c}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  pairwise_disjoint e₁ he₁ e₂ he₂ hne := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hne rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hne rfl).elim

@[simp] lemma threeEdgeMatching_edges (a b c : Finset ℤ)
    (ha : a.card = 3) (hb : b.card = 3) (hc : c.card = 3)
    (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c) :
    (threeEdgeMatching a b c ha hb hc hab hac hbc).edges = {a, b, c} := rfl

private noncomputable def figThresholds : Fin (compOneTwo.length + 1) → ℝ := fun k ↦
  if k.1 = 0 then (1 : ℝ) / 2
  else if k.1 = 1 then (7 : ℝ) / 2
  else (19 : ℝ) / 2

private lemma figThresholds_strictMono : StrictMono figThresholds := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  rcases i with ⟨_ | _ | _, hi⟩
  · have h0 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).castSucc = (1 : ℝ) / 2 := rfl
    have h1 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).succ = (7 : ℝ) / 2 := rfl
    rw [h0, h1]; norm_num
  · have h1 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).castSucc = (7 : ℝ) / 2 := rfl
    have h2 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).succ = (19 : ℝ) / 2 := rfl
    rw [h1, h2]; norm_num
  · rw [compOneTwo_length] at hi; omega

private lemma figThresholds_not_int (k : Fin (compOneTwo.length + 1)) (z : ℤ) :
    figThresholds k ≠ (z : ℝ) := by
  rcases k with ⟨_ | _ | _ | _, hk⟩
  · have hval : figThresholds ⟨0, by simp⟩ = (1 : ℝ) / 2 := rfl
    rw [hval]
    intro heq
    have h1 : ((0 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; norm_num
    have h2 : (z : ℝ) < ((1 : ℤ) : ℝ) := by rw [← heq]; norm_num
    have h1' := Int.cast_lt.mp h1
    have h2' := Int.cast_lt.mp h2
    omega
  · have hval : figThresholds ⟨1, by simp⟩ = (7 : ℝ) / 2 := rfl
    rw [hval]
    intro heq
    have h1 : ((3 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; norm_num
    have h2 : (z : ℝ) < ((4 : ℤ) : ℝ) := by rw [← heq]; norm_num
    have h1' := Int.cast_lt.mp h1
    have h2' := Int.cast_lt.mp h2
    omega
  · have hval : figThresholds ⟨2, by simp⟩ = (19 : ℝ) / 2 := rfl
    rw [hval]
    intro heq
    have h1 : ((9 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; norm_num
    have h2 : (z : ℝ) < ((10 : ℤ) : ℝ) := by rw [← heq]; norm_num
    have h1' := Int.cast_lt.mp h1
    have h2' := Int.cast_lt.mp h2
    omega
  · rw [compOneTwo_length] at hk; omega

private lemma edgeSlice_triple_left {a b c : ℤ} {lo hi : ℝ}
    (ha1 : lo < (a : ℝ)) (ha2 : (a : ℝ) < hi) (hb : hi < (b : ℝ)) (hc : hi < (c : ℝ)) :
    edgeSlice {a, b, c} lo hi = {a} := by
  ext z
  simp only [mem_edgeSlice, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, _, hhi⟩
    · rfl
    · linarith
    · linarith
  · rintro rfl
    exact ⟨Or.inl rfl, ha1, ha2⟩

private lemma edgeSlice_triple_right {a b c : ℤ} {lo hi : ℝ}
    (ha : (a : ℝ) < lo) (hb1 : lo < (b : ℝ)) (hb2 : (b : ℝ) < hi)
    (hc1 : lo < (c : ℝ)) (hc2 : (c : ℝ) < hi) :
    edgeSlice {a, b, c} lo hi = {b, c} := by
  ext z
  simp only [mem_edgeSlice, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hlo, _⟩
    · linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hb1, hb2⟩
    · exact ⟨Or.inr (Or.inr rfl), hc1, hc2⟩

private lemma disjointConvexHull_pair_of_lt {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d)
    (hbc : b < c) : DisjointConvexHull {a, b} {c, d} := by
  rw [disjointConvexHull_def]
  refine ⟨⟨a, by simp⟩, ⟨c, by simp⟩, Or.inl ?_⟩
  have h1 : ({a, b} : Finset ℤ).max' ⟨a, by simp⟩ ≤ b :=
    Finset.max'_le _ _ _ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega
  have h2 : c ≤ ({c, d} : Finset ℤ).min' ⟨c, by simp⟩ :=
    Finset.le_min' _ _ _ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega
  omega

private lemma disjointConvexHull_pair_symm {s t : Finset ℤ} (h : DisjointConvexHull s t) :
    DisjointConvexHull t s := by
  rw [disjointConvexHull_def] at h ⊢
  rcases h with ⟨hs, ht, hlt | hlt⟩
  · exact ⟨ht, hs, Or.inr hlt⟩
  · exact ⟨ht, hs, Or.inl hlt⟩

/-- Matching `H = {{1, 4, 7}, {2, 5, 6}, {3, 8, 9}}`. -/
def figPartiteExample : OrderedMatching 3 ℤ :=
  threeEdgeMatching {1, 4, 7} {2, 5, 6} {3, 8, 9}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma figPartiteExample_slice0 {e : Finset ℤ} (he : e ∈ figPartiteExample.edges) :
    (edgeSlice e (figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).castSucc)
      (figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).succ)).card =
      compOneTwo.blocksFun ⟨0, by simp⟩ := by
  have h0 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).castSucc = (1 : ℝ) / 2 := rfl
  have h1 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).succ = (7 : ℝ) / 2 := rfl
  rw [h0, h1, compOneTwo_blocksFun_zero]
  simp only [figPartiteExample, threeEdgeMatching_edges, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · rw [edgeSlice_triple_left (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      Finset.card_singleton]
  · rw [edgeSlice_triple_left (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      Finset.card_singleton]
  · rw [edgeSlice_triple_left (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      Finset.card_singleton]

private lemma figPartiteExample_slice1 {e : Finset ℤ} (he : e ∈ figPartiteExample.edges) :
    (edgeSlice e (figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).castSucc)
      (figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).succ)).card =
      compOneTwo.blocksFun ⟨1, by simp⟩ := by
  have h0 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).castSucc = (7 : ℝ) / 2 := rfl
  have h1 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).succ = (19 : ℝ) / 2 := rfl
  rw [h0, h1, compOneTwo_blocksFun_one]
  simp only [figPartiteExample, threeEdgeMatching_edges, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · rw [edgeSlice_triple_right (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; decide
  · rw [edgeSlice_triple_right (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; decide
  · rw [edgeSlice_triple_right (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; decide

/-- The matching `{{1, 4, 7}, {2, 5, 6}, {3, 8, 9}}` is `(1, 2)`-partite. -/
theorem figPartiteExample_isCompPartite :
    IsCompPartite figPartiteExample compOneTwo := by
  rw [isCompPartite_def]
  refine ⟨figThresholds, ?_⟩
  rw [hasPartiteThresholds_def]
  refine ⟨figThresholds_strictMono, figThresholds_not_int, fun e he i ↦ ?_⟩
  rcases i with ⟨_ | _ | _, hi⟩
  · exact figPartiteExample_slice0 he
  · exact figPartiteExample_slice1 he
  · rw [compOneTwo_length] at hi; omega

private lemma slice1_pair_eq_of_hasPartite {e : Finset ℤ} {a b c : ℤ}
    (hab : a < b) (hbc : b < c) {x₀ x₁ x₂ : ℝ} (_h01 : x₀ < x₁) (_h12 : x₁ < x₂)
    (he_eq : e = {a, b, c})
    (hc0 : (edgeSlice e x₀ x₁).card = 1) (hc1 : (edgeSlice e x₁ x₂).card = 2)
    (hbounds : ∀ z ∈ e, x₀ < (z : ℝ) ∧ (z : ℝ) < x₂) :
    edgeSlice e x₁ x₂ = {b, c} := by
  subst he_eq
  have hx1a : ¬ x₁ < (a : ℝ) := by
    intro hlt
    have hsub : edgeSlice {a, b, c} x₁ x₂ = {a, b, c} := by
      ext z
      simp only [mem_edgeSlice, and_iff_left_iff_imp]
      intro hz
      have hza : a ≤ z := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> omega
      exact ⟨lt_of_lt_of_le hlt (Int.cast_le.mpr hza), (hbounds z hz).2⟩
    have he_card : ({a, b, c} : Finset ℤ).card = 3 := by
      have h1 : a ∉ ({b, c} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h2 : b ∉ ({c} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    rw [hsub, he_card] at hc1
    omega
  have ha_in0 : a ∈ edgeSlice {a, b, c} x₀ x₁ := by
    have hae : a ∈ ({a, b, c} : Finset ℤ) := by simp
    have hlt_x1 : (a : ℝ) < x₁ := by
      rcases lt_or_eq_of_le (not_lt.mp hx1a) with hlt | heq
      · exact hlt
      · exfalso
        have hlt_b : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab
        have hlt_c : (a : ℝ) < (c : ℝ) := Int.cast_lt.mpr (hab.trans hbc)
        have hsub0 : edgeSlice {a, b, c} x₀ x₁ = ∅ := by
          ext z
          simp only [mem_edgeSlice, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl | rfl, _, hhi⟩
          · exact lt_irrefl x₁ (heq ▸ hhi)
          · linarith
          · linarith
        rw [hsub0, Finset.card_empty] at hc0
        omega
    exact mem_edgeSlice.mpr ⟨hae, (hbounds a hae).1, hlt_x1⟩
  have hsing : edgeSlice {a, b, c} x₀ x₁ = {a} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc0
    have hmem : a ∈ ({w} : Finset ℤ) := hw ▸ ha_in0
    rw [Finset.mem_singleton] at hmem
    rw [hw, hmem]
  have hb_n0 : b ∉ edgeSlice {a, b, c} x₀ x₁ := by rw [hsing, Finset.mem_singleton]; omega
  have hb1 : x₁ < (b : ℝ) := by
    have hbe : b ∈ ({a, b, c} : Finset ℤ) := by simp
    have hnot : ¬ (b : ℝ) < x₁ := fun hlt ↦ hb_n0 (mem_edgeSlice.mpr ⟨hbe, (hbounds b hbe).1, hlt⟩)
    rcases lt_or_eq_of_le (not_lt.mp hnot) with h | h
    · exact h
    · exfalso
      have hsub1 : edgeSlice {a, b, c} x₁ x₂ ⊆ {c} := by
        intro z hz
        have hze := (mem_edgeSlice.mp hz).1
        have hzlo := (mem_edgeSlice.mp hz).2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hze ⊢
        rcases hze with hza | hzb | hzc
        · have : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab; rw [hza] at hzlo; linarith
        · rw [hzb, h] at hzlo; exact (lt_irrefl _ hzlo).elim
        · exact hzc
      have hle := (Finset.card_le_card hsub1).trans (Finset.card_singleton c).le
      omega
  have hc1' : x₁ < (c : ℝ) := lt_trans hb1 (Int.cast_lt.mpr hbc)
  ext z
  simp only [mem_edgeSlice, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hza | hzb | hzc, hlo, _⟩
    · have : (a : ℝ) < x₁ := (mem_edgeSlice.mp ha_in0).2.2
      rw [hza] at hlo; linarith
    · exact Or.inl hzb
    · exact Or.inr hzc
  · rintro (hzb | hzc)
    · rw [hzb]; exact ⟨Or.inr (Or.inl rfl), hb1, (hbounds b (by simp)).2⟩
    · rw [hzc]; exact ⟨Or.inr (Or.inr rfl), hc1', (hbounds c (by simp)).2⟩

/-- The matching `{{1, 4, 7}, {2, 5, 6}, {3, 8, 9}}` is not interval-wise `(1, 2)`-partite. -/
theorem figPartiteExample_not_isIntervalWiseCompPartite :
    ¬ IsIntervalWiseCompPartite figPartiteExample compOneTwo := by
  rw [isIntervalWiseCompPartite_def]
  rintro ⟨x, hx⟩
  rw [hasIntervalWiseThresholds_def] at hx
  rcases hx with ⟨hxpart, hxdisj⟩
  have h1mem : ({1, 4, 7} : Finset ℤ) ∈ figPartiteExample.edges := by
    simp [figPartiteExample]
  have h2mem : ({2, 5, 6} : Finset ℤ) ∈ figPartiteExample.edges := by
    simp [figPartiteExample]
  let i0 : Fin compOneTwo.length := ⟨0, by simp⟩
  let i1 : Fin compOneTwo.length := ⟨1, by simp⟩
  have h01 : x i0.castSucc < x i0.succ := hxpart.1 (Fin.castSucc_lt_succ)
  have h12 : x i1.castSucc < x i1.succ := hxpart.1 (Fin.castSucc_lt_succ)
  have hb_fn : ∀ e ∈ figPartiteExample.edges, ∀ z ∈ e,
      x i0.castSucc < (z : ℝ) ∧ (z : ℝ) < x i1.succ := by
    intro e he z hz
    obtain ⟨j, hj, _⟩ := existsUnique_slice_of_hasPartiteThresholds hxpart he hz
    have hjm := (mem_edgeSlice.mp hj).2
    have hlo : x i0.castSucc ≤ x j.castSucc := hxpart.1.monotone (Fin.zero_le _)
    have hj_lt : j.1 < 2 := by simpa [compOneTwo_length] using j.isLt
    have hhi : x j.succ ≤ x i1.succ := hxpart.1.monotone (Fin.le_def.mpr (by
      simp only [Fin.val_succ, i1]; omega))
    exact ⟨lt_of_le_of_lt hlo hjm.1, lt_of_lt_of_le hjm.2 hhi⟩
  have hcast_eq : i0.succ = i1.castSucc := Fin.ext rfl
  have hs1 : edgeSlice {1, 4, 7} (x i1.castSucc) (x i1.succ) = {4, 7} := by
    have hc0 := hxpart.2.2 {1, 4, 7} h1mem i0
    have hc1 := hxpart.2.2 {1, 4, 7} h1mem i1
    rw [hcast_eq] at hc0 h01
    rw [compOneTwo_blocksFun_zero] at hc0
    rw [compOneTwo_blocksFun_one] at hc1
    exact slice1_pair_eq_of_hasPartite (by omega) (by omega) h01 h12 rfl hc0 hc1
      (hb_fn _ h1mem)
  have hs2 : edgeSlice {2, 5, 6} (x i1.castSucc) (x i1.succ) = {5, 6} := by
    have hc0 := hxpart.2.2 {2, 5, 6} h2mem i0
    have hc1 := hxpart.2.2 {2, 5, 6} h2mem i1
    rw [hcast_eq] at hc0 h01
    rw [compOneTwo_blocksFun_zero] at hc0
    rw [compOneTwo_blocksFun_one] at hc1
    exact slice1_pair_eq_of_hasPartite (by omega) (by omega) h01 h12 rfl hc0 hc1
      (hb_fn _ h2mem)
  have hdch := hxdisj {1, 4, 7} h1mem {2, 5, 6} h2mem (by decide) i1
  rw [disjointConvexHull_def, hs1, hs2] at hdch
  rcases hdch with ⟨h1, h2, hlt | hlt⟩
  · have h7 : (7 : ℤ) ≤ ({4, 7} : Finset ℤ).max' h1 := Finset.le_max' _ _ (by simp)
    have h5 : ({5, 6} : Finset ℤ).min' h2 ≤ 5 := Finset.min'_le _ _ (by simp)
    omega
  · have h6 : (6 : ℤ) ≤ ({5, 6} : Finset ℤ).max' h2 := Finset.le_max' _ _ (by simp)
    have h4 : ({4, 7} : Finset ℤ).min' h1 ≤ 4 := Finset.min'_le _ _ (by simp)
    omega

/-- Matching `H' = {{1, 6, 7}, {2, 4, 5}, {3, 8, 9}}`. -/
def figIntervalWiseExample : OrderedMatching 3 ℤ :=
  threeEdgeMatching {1, 6, 7} {2, 4, 5} {3, 8, 9}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma figIntervalWiseExample_slice0_eq {e : Finset ℤ}
    (_he : e ∈ figIntervalWiseExample.edges) :
    (e = {1, 6, 7} → edgeSlice e (1 / 2) (7 / 2) = {1}) ∧
    (e = {2, 4, 5} → edgeSlice e (1 / 2) (7 / 2) = {2}) ∧
    (e = {3, 8, 9} → edgeSlice e (1 / 2) (7 / 2) = {3}) :=
  ⟨fun h ↦ h ▸ edgeSlice_triple_left (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   fun h ↦ h ▸ edgeSlice_triple_left (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   fun h ↦ h ▸ edgeSlice_triple_left (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma figIntervalWiseExample_slice1_eq {e : Finset ℤ}
    (_he : e ∈ figIntervalWiseExample.edges) :
    (e = {1, 6, 7} → edgeSlice e (7 / 2) (19 / 2) = {6, 7}) ∧
    (e = {2, 4, 5} → edgeSlice e (7 / 2) (19 / 2) = {4, 5}) ∧
    (e = {3, 8, 9} → edgeSlice e (7 / 2) (19 / 2) = {8, 9}) :=
  ⟨fun h ↦ h ▸ edgeSlice_triple_right
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   fun h ↦ h ▸ edgeSlice_triple_right
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   fun h ↦ h ▸ edgeSlice_triple_right
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- The matching `{{1, 6, 7}, {2, 4, 5}, {3, 8, 9}}` is interval-wise `(1, 2)`-partite. -/
theorem figIntervalWiseExample_isIntervalWiseCompPartite :
    IsIntervalWiseCompPartite figIntervalWiseExample compOneTwo := by
  rw [isIntervalWiseCompPartite_def]
  refine ⟨figThresholds, ?_⟩
  rw [hasIntervalWiseThresholds_def]
  refine ⟨⟨figThresholds_strictMono, figThresholds_not_int, fun e he i ↦ ?_⟩,
    fun e he f hf hne i ↦ ?_⟩
  · rcases i with ⟨_ | _ | _, hi⟩
    · have h0 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).castSucc = (1 : ℝ) / 2 :=
        rfl
      have h1 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).succ = (7 : ℝ) / 2 := rfl
      rw [h0, h1, compOneTwo_blocksFun_zero]
      have hs := figIntervalWiseExample_slice0_eq he
      simp only [figIntervalWiseExample, threeEdgeMatching_edges, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [hs.1 rfl, Finset.card_singleton]
      · rw [hs.2.1 rfl, Finset.card_singleton]
      · rw [hs.2.2 rfl, Finset.card_singleton]
    · have h0 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).castSucc = (7 : ℝ) / 2 :=
        rfl
      have h1 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).succ = (19 : ℝ) / 2 := rfl
      rw [h0, h1, compOneTwo_blocksFun_one]
      have hs := figIntervalWiseExample_slice1_eq he
      simp only [figIntervalWiseExample, threeEdgeMatching_edges, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [hs.1 rfl]; decide
      · rw [hs.2.1 rfl]; decide
      · rw [hs.2.2 rfl]; decide
    · rw [compOneTwo_length] at hi; omega
  · rcases i with ⟨_ | _ | _, hi⟩
    · have h0 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).castSucc = (1 : ℝ) / 2 :=
        rfl
      have h1 : figThresholds (⟨0, by simp⟩ : Fin compOneTwo.length).succ = (7 : ℝ) / 2 := rfl
      rw [h0, h1]
      have hse := figIntervalWiseExample_slice0_eq he
      have hsf := figIntervalWiseExample_slice0_eq hf
      simp only [figIntervalWiseExample, threeEdgeMatching_edges, Finset.mem_insert,
        Finset.mem_singleton] at he hf
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
      · exact (hne rfl).elim
      · rw [hse.1 rfl, hsf.2.1 rfl, disjointConvexHull_def]
        exact ⟨⟨1, by simp⟩, ⟨2, by simp⟩, Or.inl (by norm_num)⟩
      · rw [hse.1 rfl, hsf.2.2 rfl, disjointConvexHull_def]
        exact ⟨⟨1, by simp⟩, ⟨3, by simp⟩, Or.inl (by norm_num)⟩
      · rw [hse.2.1 rfl, hsf.1 rfl, disjointConvexHull_def]
        exact ⟨⟨2, by simp⟩, ⟨1, by simp⟩, Or.inr (by norm_num)⟩
      · exact (hne rfl).elim
      · rw [hse.2.1 rfl, hsf.2.2 rfl, disjointConvexHull_def]
        exact ⟨⟨2, by simp⟩, ⟨3, by simp⟩, Or.inl (by norm_num)⟩
      · rw [hse.2.2 rfl, hsf.1 rfl, disjointConvexHull_def]
        exact ⟨⟨3, by simp⟩, ⟨1, by simp⟩, Or.inr (by norm_num)⟩
      · rw [hse.2.2 rfl, hsf.2.1 rfl, disjointConvexHull_def]
        exact ⟨⟨3, by simp⟩, ⟨2, by simp⟩, Or.inr (by norm_num)⟩
      · exact (hne rfl).elim
    · have h0 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).castSucc = (7 : ℝ) / 2 :=
        rfl
      have h1 : figThresholds (⟨1, by simp⟩ : Fin compOneTwo.length).succ = (19 : ℝ) / 2 := rfl
      rw [h0, h1]
      have hse := figIntervalWiseExample_slice1_eq he
      have hsf := figIntervalWiseExample_slice1_eq hf
      simp only [figIntervalWiseExample, threeEdgeMatching_edges, Finset.mem_insert,
        Finset.mem_singleton] at he hf
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
      · exact (hne rfl).elim
      · rw [hse.1 rfl, hsf.2.1 rfl]
        exact disjointConvexHull_pair_symm (disjointConvexHull_pair_of_lt (by omega) (by omega)
          (by omega))
      · rw [hse.1 rfl, hsf.2.2 rfl]
        exact disjointConvexHull_pair_of_lt (by omega) (by omega) (by omega)
      · rw [hse.2.1 rfl, hsf.1 rfl]
        exact disjointConvexHull_pair_of_lt (by omega) (by omega) (by omega)
      · exact (hne rfl).elim
      · rw [hse.2.1 rfl, hsf.2.2 rfl]
        exact disjointConvexHull_pair_of_lt (by omega) (by omega) (by omega)
      · rw [hse.2.2 rfl, hsf.1 rfl]
        exact disjointConvexHull_pair_symm (disjointConvexHull_pair_of_lt (by omega) (by omega)
          (by omega))
      · rw [hse.2.2 rfl, hsf.2.1 rfl]
        exact disjointConvexHull_pair_symm (disjointConvexHull_pair_of_lt (by omega) (by omega)
          (by omega))
      · exact (hne rfl).elim
    · rw [compOneTwo_length] at hi; omega

/-- Matching `H₃ = {{1, 5, 9}, {2, 6, 7}, {3, 4, 8}}`. -/
def figRPartiteExample : OrderedMatching 3 ℤ :=
  threeEdgeMatching {1, 5, 9} {2, 6, 7} {3, 4, 8}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma orderEmbOfFin_triple {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (hc : ({a, b, c} : Finset ℤ).card = 3) :
    (({a, b, c} : Finset ℤ).orderEmbOfFin hc : Fin 3 → ℤ) =
      fun k ↦ if k.1 = 0 then a else if k.1 = 1 then b else c := by
  let f : Fin 3 → ℤ := fun k ↦ if k.1 = 0 then a else if k.1 = 1 then b else c
  have hf_mono : StrictMono f := by
    intro x y hxy
    have hlt : x.1 < y.1 := hxy
    have hx3 : x.1 < 3 := x.isLt
    have hy3 : y.1 < 3 := y.isLt
    dsimp only [f]
    split_ifs <;> omega
  refine (Finset.orderEmbOfFin_unique hc (fun k ↦ ?_) hf_mono).symm
  have hk3 : k.1 < 3 := k.isLt
  dsimp only [f]
  split_ifs <;> simp

/-- The matching `{{1, 5, 9}, {2, 6, 7}, {3, 4, 8}}` is 3-partite of size `3`. -/
theorem figRPartiteExample_isRPartite :
    figRPartiteExample.size = 3 ∧ IsRPartite figRPartiteExample := by
  refine ⟨?_, ?_⟩
  · rw [OrderedMatching.size_eq_card]
    simp only [figRPartiteExample, threeEdgeMatching_edges]
    decide
  · rw [isRPartite_iff]
    intro e he f hf i j hij
    have he1 : e = {1, 5, 9} ∨ e = {2, 6, 7} ∨ e = {3, 4, 8} := by
      simpa [figRPartiteExample] using he
    have hf1 : f = {1, 5, 9} ∨ f = {2, 6, 7} ∨ f = {3, 4, 8} := by
      simpa [figRPartiteExample] using hf
    have hbounds : ∀ (g : Finset ℤ) (hg : g.card = 3),
        (g = {1, 5, 9} ∨ g = {2, 6, 7} ∨ g = {3, 4, 8}) →
        ∀ k : Fin 3,
          (k.1 = 0 → 1 ≤ g.orderEmbOfFin hg k ∧ g.orderEmbOfFin hg k ≤ 3) ∧
          (k.1 = 1 → 4 ≤ g.orderEmbOfFin hg k ∧ g.orderEmbOfFin hg k ≤ 6) ∧
          (k.1 = 2 → 7 ≤ g.orderEmbOfFin hg k ∧ g.orderEmbOfFin hg k ≤ 9) := by
      rintro g hg (rfl | rfl | rfl) k <;>
        rw [orderEmbOfFin_triple (by omega) (by omega) hg] <;>
        exact ⟨fun h0 ↦ by simp [h0], fun h1 ↦ by simp [h1], fun h2 ↦ by simp [h2]⟩
    have hi := hbounds e (figRPartiteExample.card_eq e he) he1 i
    have hj := hbounds f (figRPartiteExample.card_eq f hf) hf1 j
    have hij' : i.1 < j.1 := hij
    have hi3 : i.1 < 3 := i.isLt
    have hj3 : j.1 < 3 := j.isLt
    rcases Nat.lt_trichotomy i.1 1 with hi0 | hi1 | hi2
    · have hi_le := (hi.1 (by omega)).2
      rcases Nat.lt_trichotomy j.1 2 with hj_lt | hj2 | hj_gt
      · have hj_ge := (hj.2.1 (by omega)).1; omega
      · have hj_ge := (hj.2.2 hj2).1; omega
      · omega
    · have hi_le := (hi.2.1 hi1).2
      have hj_ge := (hj.2.2 (by omega)).1
      omega
    · omega

/-- The blow-up `blowUp figPartiteExample figRPartiteExample` has size `9` and satisfies the
submultiplicative clique bound `maxCliqueSize ≤ maxCliqueSize * maxCliqueSize` for every
3-pattern. -/
theorem figBlowUpExample_size :
    (blowUp figPartiteExample figRPartiteExample).size = 9 ∧
    ∀ P : Pattern 3, maxCliqueSize (blowUp figPartiteExample figRPartiteExample) P ≤
      maxCliqueSize figPartiteExample P * maxCliqueSize figRPartiteExample P := by
  have hpart := figRPartiteExample_isRPartite
  refine ⟨?_, fun P ↦ maxCliqueSize_blowUp_le figPartiteExample hpart.2 P⟩
  have hsz1 : figPartiteExample.size = 3 := by
    rw [OrderedMatching.size_eq_card]
    simp only [figPartiteExample, threeEdgeMatching_edges]
    decide
  rw [blowUp_size, hsz1, hpart.1]

/-- Explicit 9-edge collection for Figure 4.2. -/
def figBlowUpTikzEdges : Finset (Finset ℤ) :=
  {({1, 11, 21} : Finset ℤ), {2, 12, 19}, {3, 10, 20},
   {4, 14, 18}, {5, 15, 16}, {6, 13, 17},
   {7, 23, 27}, {8, 24, 25}, {9, 22, 26}}

/-- Explicit 9-edge ordered 3-uniform matching on `{1, ..., 27}` from the TikZ drawing in
Figure 4.2: `{{1, 11, 21}, {2, 12, 19}, {3, 10, 20}, {4, 14, 18},
{5, 15, 16}, {6, 13, 17}, {7, 23, 27}, {8, 24, 25}, {9, 22, 26}}`. -/
def figBlowUpTikzExample : OrderedMatching 3 ℤ where
  edges := figBlowUpTikzEdges
  edge_card := by
    have h : ∀ e ∈ figBlowUpTikzEdges, e.card = 3 := by decide
    exact h
  pairwise_disjoint := by
    have h : ∀ e₁ ∈ figBlowUpTikzEdges, ∀ e₂ ∈ figBlowUpTikzEdges,
        e₁ ≠ e₂ → Disjoint e₁ e₂ := by decide
    exact fun e₁ he₁ e₂ he₂ hne ↦ h e₁ he₁ e₂ he₂ hne

/-- The Figure 4.2 TikZ matching has size `9`. -/
theorem figBlowUpTikzExample_size : figBlowUpTikzExample.size = 9 := by
  rw [OrderedMatching.size_eq_card]
  decide

/-- Order-preserving relabeling sending vertices `(x, y)` of
`blowUp figPartiteExample figRPartiteExample` to `{1, ..., 27}` as drawn in Figure 4.2. -/
def figBlowUpMap (p : ℤ ×ₗ ℤ) : ℤ :=
  3 * (ofLex p).1 + ((ofLex p).2 - 1) % 3 - 2

private lemma blowUpEdge_triple {a₁ a₂ a₃ b₁ b₂ b₃ : ℤ} (ha12 : a₁ < a₂) (ha23 : a₂ < a₃)
    (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (ha : ({a₁, a₂, a₃} : Finset ℤ).card = 3)
    (hb : ({b₁, b₂, b₃} : Finset ℤ).card = 3) :
    blowUpEdge {a₁, a₂, a₃} ha {b₁, b₂, b₃} hb =
      {toLex (a₁, b₁), toLex (a₂, b₂), toLex (a₃, b₃)} := by
  have hea := orderEmbOfFin_triple ha12 ha23 ha
  have heb := orderEmbOfFin_triple hb12 hb23 hb
  ext p
  simp only [mem_blowUpEdge, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_ | _ | _ | _, hi⟩, rfl⟩
    · left; rw [hea, heb]; simp
    · right; left; rw [hea, heb]; simp
    · right; right; rw [hea, heb]; simp
    · omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by decide⟩, by rw [hea, heb]; simp⟩
    · exact ⟨⟨1, by decide⟩, by rw [hea, heb]; simp⟩
    · exact ⟨⟨2, by decide⟩, by rw [hea, heb]; simp⟩

private def figBlowUpLexEdges : Finset (Finset (ℤ ×ₗ ℤ)) :=
  {({toLex (1, 1), toLex (4, 5), toLex (7, 9)} : Finset (ℤ ×ₗ ℤ)),
   {toLex (1, 2), toLex (4, 6), toLex (7, 7)},
   {toLex (1, 3), toLex (4, 4), toLex (7, 8)},
   {toLex (2, 1), toLex (5, 5), toLex (6, 9)},
   {toLex (2, 2), toLex (5, 6), toLex (6, 7)},
   {toLex (2, 3), toLex (5, 4), toLex (6, 8)},
   {toLex (3, 1), toLex (8, 5), toLex (9, 9)},
   {toLex (3, 2), toLex (8, 6), toLex (9, 7)},
   {toLex (3, 3), toLex (8, 4), toLex (9, 8)}}

private lemma blowUp_figExample_edges_eq :
    (blowUp figPartiteExample figRPartiteExample).edges = figBlowUpLexEdges := by
  ext g
  rw [mem_blowUp_edges]
  constructor
  · rintro ⟨e, he, f, hf, rfl⟩
    simp only [figPartiteExample, threeEdgeMatching_edges, Finset.mem_insert,
      Finset.mem_singleton] at he
    simp only [figRPartiteExample, threeEdgeMatching_edges, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      rw [blowUpEdge_triple (by omega) (by omega) (by omega) (by omega)] <;>
      simp [figBlowUpLexEdges]
  · intro hg
    simp only [figBlowUpLexEdges, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{1, 4, 7}, by simp [figPartiteExample], {1, 5, 9}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{1, 4, 7}, by simp [figPartiteExample], {2, 6, 7}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{1, 4, 7}, by simp [figPartiteExample], {3, 4, 8}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{2, 5, 6}, by simp [figPartiteExample], {1, 5, 9}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{2, 5, 6}, by simp [figPartiteExample], {2, 6, 7}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{2, 5, 6}, by simp [figPartiteExample], {3, 4, 8}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{3, 8, 9}, by simp [figPartiteExample], {1, 5, 9}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{3, 8, 9}, by simp [figPartiteExample], {2, 6, 7}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩
    · exact ⟨{3, 8, 9}, by simp [figPartiteExample], {3, 4, 8}, by simp [figRPartiteExample],
        blowUpEdge_triple (by omega) (by omega) (by omega) (by omega) _ _⟩

private lemma figBlowUpMap_vertexProp {p : ℤ ×ₗ ℤ}
    (hp : p ∈ (blowUp figPartiteExample figRPartiteExample).vertexSet) :
    1 ≤ (ofLex p).2 ∧ (ofLex p).2 ≤ 9 ∧
      (((ofLex p).1 ∈ ({1, 2, 3} : Finset ℤ) ∧ ((ofLex p).2 - 1) / 3 = 0) ∨
       ((ofLex p).1 ∈ ({4, 5, 8} : Finset ℤ) ∧ ((ofLex p).2 - 1) / 3 = 1) ∨
       ((ofLex p).1 ∈ ({6, 7, 9} : Finset ℤ) ∧ ((ofLex p).2 - 1) / 3 = 2)) := by
  rcases (blowUp figPartiteExample figRPartiteExample).mem_vertexSet.mp hp with ⟨g, hg, hpg⟩
  rw [blowUp_figExample_edges_eq] at hg
  simp only [figBlowUpLexEdges, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpg <;>
    rcases hpg with rfl | rfl | rfl <;>
    decide

private lemma figBlowUpMap_strictMonoOn :
    ∀ p ∈ (blowUp figPartiteExample figRPartiteExample).vertexSet,
      ∀ q ∈ (blowUp figPartiteExample figRPartiteExample).vertexSet,
        p < q → figBlowUpMap p < figBlowUpMap q := by
  intro p hp q hq hpq
  have hpv := figBlowUpMap_vertexProp hp
  have hqv := figBlowUpMap_vertexProp hq
  have hp_mod0 : 0 ≤ ((ofLex p).2 - 1) % 3 := Int.emod_nonneg _ (by omega)
  have hp_mod3 : ((ofLex p).2 - 1) % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
  have hq_mod0 : 0 ≤ ((ofLex q).2 - 1) % 3 := Int.emod_nonneg _ (by omega)
  have hq_mod3 : ((ofLex q).2 - 1) % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
  have hp_eq : 3 * (((ofLex p).2 - 1) / 3) + ((ofLex p).2 - 1) % 3 = (ofLex p).2 - 1 :=
    Int.mul_ediv_add_emod _ 3
  have hq_eq : 3 * (((ofLex q).2 - 1) / 3) + ((ofLex q).2 - 1) % 3 = (ofLex q).2 - 1 :=
    Int.mul_ediv_add_emod _ 3
  rw [Prod.Lex.lt_iff] at hpq
  dsimp only [figBlowUpMap]
  rcases hpq with hx | ⟨hx, hy⟩
  · omega
  · have hdiv : ((ofLex p).2 - 1) / 3 = ((ofLex q).2 - 1) / 3 := by
      rcases hpv.2.2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
        rcases hqv.2.2 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1
      · omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · omega
    omega

private lemma figBlowUp_edges_image :
    (blowUp figPartiteExample figRPartiteExample).edges.image (fun g ↦ g.image figBlowUpMap) =
      figBlowUpTikzExample.edges := by
  rw [blowUp_figExample_edges_eq]
  change figBlowUpLexEdges.image (fun g ↦ g.image figBlowUpMap) = figBlowUpTikzEdges
  simp only [figBlowUpLexEdges, figBlowUpTikzEdges, Finset.image_insert, Finset.image_singleton,
    figBlowUpMap, ofLex_toLex]
  decide

private lemma maxCliqueSize_eq_of_strictMonoOn_image {r : ℕ} (hr : 0 < r)
    {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H₁ : OrderedMatching r V} {H₂ : OrderedMatching r W} {f : V → W}
    (hf_mono : ∀ a ∈ H₁.vertexSet, ∀ b ∈ H₁.vertexSet, a < b → f a < f b)
    (hf_edges : H₁.edges.image (fun g ↦ g.image f) = H₂.edges) (P : Pattern r) :
    maxCliqueSize H₂ P = maxCliqueSize H₁ P := by
  have hf_inj : Set.InjOn f (H₁.vertexSet : Set V) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ((hf_mono a ha b hb hlt).ne hab).elim
    · rfl
    · exact ((hf_mono b hb a ha hgt).ne hab.symm).elim
  have hpat_eq : ∀ (g₁ : Finset V) (hg₁ : g₁ ∈ H₁.edges)
      (g₂ : Finset V) (hg₂ : g₂ ∈ H₁.edges) (hne : g₁ ≠ g₂),
      g₁.image f ≠ g₂.image f ∧
        edgePairPattern (g₁.image f) (g₂.image f)
          (by rw [Finset.card_image_of_injOn (hf_inj.mono fun p hp ↦
              Finset.mem_coe.mpr (H₁.mem_vertexSet.mpr ⟨g₁, hg₁, hp⟩)), H₁.card_eq g₁ hg₁])
          (by rw [Finset.card_image_of_injOn (hf_inj.mono fun p hp ↦
              Finset.mem_coe.mpr (H₁.mem_vertexSet.mpr ⟨g₂, hg₂, hp⟩)), H₁.card_eq g₂ hg₂])
          (Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
            rcases Finset.mem_image.mp hz₁ with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hz₂ with ⟨q, hq, hqp⟩
            have hpq := hf_inj (Finset.mem_coe.mpr (H₁.mem_vertexSet.mpr ⟨g₁, hg₁, hp⟩))
              (Finset.mem_coe.mpr (H₁.mem_vertexSet.mpr ⟨g₂, hg₂, hq⟩)) hqp.symm
            exact Finset.disjoint_left.mp (H₁.disjoint_of_ne hg₁ hg₂ hne) hp (hpq ▸ hq)) =
        edgePairPattern g₁ g₂ (H₁.card_eq g₁ hg₁) (H₁.card_eq g₂ hg₂)
          (H₁.disjoint_of_ne hg₁ hg₂ hne) := by
    intro g₁ hg₁ g₂ hg₂ hne
    have hsub1 : g₁ ⊆ H₁.vertexSet := fun p hp ↦ H₁.mem_vertexSet.mpr ⟨g₁, hg₁, hp⟩
    have hsub2 : g₂ ⊆ H₁.vertexSet := fun p hp ↦ H₁.mem_vertexSet.mpr ⟨g₂, hg₂, hp⟩
    have hdisj_img : Disjoint (g₁.image f) (g₂.image f) := by
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rcases Finset.mem_image.mp hz₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨q, hq, hqp⟩
      have hpq := hf_inj (Finset.mem_coe.mpr (hsub1 hp)) (Finset.mem_coe.mpr (hsub2 hq)) hqp.symm
      exact Finset.disjoint_left.mp (H₁.disjoint_of_ne hg₁ hg₂ hne) hp (hpq ▸ hq)
    refine ⟨fun heq ↦ ?_, edgePairPattern_image (H₁.card_eq g₁ hg₁) (H₁.card_eq g₂ hg₂)
      (H₁.disjoint_of_ne hg₁ hg₂ hne) f
      (fun a ha b hb hab ↦ hf_mono a (Finset.union_subset hsub1 hsub2 ha) b
        (Finset.union_subset hsub1 hsub2 hb) hab) _ _ hdisj_img⟩
    rw [heq, Finset.disjoint_self_iff_empty] at hdisj_img
    have hc : (g₂.image f).card = r := by
      rw [Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.mpr hsub2)), H₁.card_eq g₂ hg₂]
    rw [hdisj_img, Finset.card_empty] at hc
    omega
  have hinj_img : Set.InjOn (fun g : Finset V ↦ g.image f) (H₁.edges : Set (Finset V)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    by_contra hne
    exact (hpat_eq g₁ (Finset.mem_coe.mp hg₁) g₂ (Finset.mem_coe.mp hg₂) hne).1 heq
  apply le_antisymm
  · rw [maxCliqueSize_le_iff]
    intro S' hS'
    let S : Finset (Finset V) := H₁.edges.filter (fun g ↦ g.image f ∈ S')
    have himg_S : S.image (fun g ↦ g.image f) = S' := by
      ext g'
      simp only [Finset.mem_image, S, Finset.mem_filter]
      constructor
      · rintro ⟨g, ⟨_, hg'⟩, rfl⟩; exact hg'
      · intro hg'
        have hg'_mem : g' ∈ H₂.edges := hS'.1 hg'
        rw [← hf_edges, Finset.mem_image] at hg'_mem
        rcases hg'_mem with ⟨g, hg, rfl⟩
        exact ⟨g, ⟨hg, hg'⟩, rfl⟩
    have hS_cl : IsPatternClique H₁ P S := by
      refine isPatternClique_of_forall (Finset.filter_subset _ _) fun g₁ hg₁ g₂ hg₂ hne ↦ ?_
      have hg₁' := (Finset.mem_filter.mp hg₁).1
      have hg₂' := (Finset.mem_filter.mp hg₂).1
      have hp := hpat_eq g₁ hg₁' g₂ hg₂' hne
      have hcl := hS'.pattern_eq (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2 hp.1
      exact hp.2.symm.trans hcl
    rw [← himg_S, Finset.card_image_of_injOn (hinj_img.mono (Finset.filter_subset _ _))]
    exact card_le_maxCliqueSize hS_cl
  · rw [maxCliqueSize_le_iff]
    intro S hS
    let S' : Finset (Finset W) := S.image (fun g ↦ g.image f)
    have hS'_cl : IsPatternClique H₂ P S' := by
      refine isPatternClique_of_forall ?_ ?_
      · intro g' hg'
        rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
        rw [← hf_edges]
        exact Finset.mem_image_of_mem _ (hS.1 hg)
      · intro g₁' hg₁' g₂' hg₂' hne'
        rcases Finset.mem_image.mp hg₁' with ⟨g₁, hg₁, rfl⟩
        rcases Finset.mem_image.mp hg₂' with ⟨g₂, hg₂, rfl⟩
        have hne : g₁ ≠ g₂ := fun h ↦ hne' (h ▸ rfl)
        have hp := (hpat_eq g₁ (hS.1 hg₁) g₂ (hS.1 hg₂) hne).2
        exact hp.trans (hS.pattern_eq hg₁ hg₂ hne)
    rw [← Finset.card_image_of_injOn (hinj_img.mono hS.1)]
    exact card_le_maxCliqueSize hS'_cl

/-- Order isomorphism between `figBlowUpTikzExample` (Figure 4.2) and
`blowUp figPartiteExample figRPartiteExample`: `figBlowUpTikzExample` has identical `maxCliqueSize`
for every `3`-pattern `P`, and satisfies the blow-up clique bound. -/
theorem figBlowUpTikzExample_maxCliqueSize_eq (P : Pattern 3) :
    maxCliqueSize figBlowUpTikzExample P =
      maxCliqueSize (blowUp figPartiteExample figRPartiteExample) P ∧
    maxCliqueSize figBlowUpTikzExample P ≤
      maxCliqueSize figPartiteExample P * maxCliqueSize figRPartiteExample P := by
  have hmax : maxCliqueSize figBlowUpTikzExample P =
      maxCliqueSize (blowUp figPartiteExample figRPartiteExample) P :=
    maxCliqueSize_eq_of_strictMonoOn_image (by decide)
      figBlowUpMap_strictMonoOn (by convert figBlowUp_edges_image) P
  exact ⟨hmax, hmax.symm ▸ (figBlowUpExample_size.2 P)⟩

/-- Joint non-vacuity check for `r = 2` with asymmetric non-unit bounds `m P ≥ 2`: constructs an
ordered 2-uniform matching of size `12` simultaneously realizing the multiparameter lower and
upper bounds. -/
theorem exists_nonvacuity_witness_r2 :
    ∃ (m : Pattern 2 → ℕ),
      (∀ P : Pattern 2, 2 ≤ m P) ∧
      ∃ H : OrderedMatching 2 ℤ,
        H.size = 12 ∧
        (∀ P, IsCollectable (by decide : 0 < 2) P → ∀ S, IsPatternClique H P S → S.card ≤ m P) ∧
        H.size ≤ 2 ^ (2 - 1) * ∑ ch : CompMaximalChain 2 (by decide : 0 < 2),
          ∏ P ∈ chainPatternUnion (by decide : 0 < 2) ch, m P := by
  have hr2 : 0 < 2 := by decide
  let m : Pattern 2 → ℕ := fun P ↦ if P.letter ⟨2, by decide⟩ then 3 else 2
  have hm_ge2 : ∀ P : Pattern 2, 2 ≤ m P := fun P ↦ by dsimp only [m]; split_ifs <;> omega
  have hm_pos : ∀ P, IsCollectable hr2 P → 0 < m P := fun P _ ↦ by
    have := hm_ge2 P; omega
  have hcard1 : (Composition.ones 2).length = 2 := Composition.ones_length 2
  have hprod_ones : ∏ P ∈ patternClass hr2 (Composition.ones 2), m P = 6 := by
    rw [prod_patternClass hr2 (Composition.ones 2) m]
    let τT : {τ : Fin (Composition.ones 2).length → Bool //
        τ ⟨0, (Composition.ones 2).length_pos_iff.mpr hr2⟩ = true} :=
      ⟨fun i ↦ if i.1 = 0 then true else true, rfl⟩
    let τF : {τ : Fin (Composition.ones 2).length → Bool //
        τ ⟨0, (Composition.ones 2).length_pos_iff.mpr hr2⟩ = true} :=
      ⟨fun i ↦ if i.1 = 0 then true else false, rfl⟩
    have hne_tf : τT ≠ τF := fun h ↦ by
      have := congr_fun (congr_arg Subtype.val h) ⟨1, by rw [hcard1]; decide⟩
      simp [τT, τF] at this
    have huniv : (Finset.univ : Finset {τ : Fin (Composition.ones 2).length → Bool //
        τ ⟨0, (Composition.ones 2).length_pos_iff.mpr hr2⟩ = true}) = {τT, τF} := by
      ext τ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h1 : τ.1 ⟨1, by rw [hcard1]; decide⟩
      · right; apply Subtype.ext; funext i
        rcases i with ⟨_ | _ | _, hi⟩
        · exact τ.2
        · exact h1
        · rw [hcard1] at hi; omega
      · left; apply Subtype.ext; funext i
        rcases i with ⟨_ | _ | _, hi⟩
        · exact τ.2
        · exact h1
        · rw [hcard1] at hi; omega
    have h1_lt : 1 < (Composition.ones 2).length := by rw [hcard1]; decide
    have hsu1 : (Composition.ones 2).sizeUpTo 1 = 1 := by simp
    let i1 : Fin (Composition.ones 2).length := ⟨1, h1_lt⟩
    have hsu_i1 : (Composition.ones 2).sizeUpTo i1 = 1 := hsu1
    have hbf1 : (Composition.ones 2).blocksFun i1 = 1 := by simp
    have hb_i1 : 2 * (Composition.ones 2).sizeUpTo i1 + 0 < 2 * 2 := by rw [hsu_i1]; decide
    have hk_i1 : (⟨2 * (Composition.ones 2).sizeUpTo i1 + 0, hb_i1⟩ : Fin (2 * 2)) =
        ⟨2, by decide⟩ := Fin.ext (by dsimp only; rw [hsu_i1])
    have hvalT : m (patternOfCompSign hr2 (Composition.ones 2) τT) = 3 := by
      have hf := patternOfCompSign_firstHalf hr2 (Composition.ones 2) τT i1 0
        (by rw [hbf1]; decide) hb_i1
      rw [hk_i1] at hf
      dsimp only [m]
      rw [hf]
      simp [τT, i1]
    have hvalF : m (patternOfCompSign hr2 (Composition.ones 2) τF) = 2 := by
      have hf := patternOfCompSign_firstHalf hr2 (Composition.ones 2) τF i1 0
        (by rw [hbf1]; decide) hb_i1
      rw [hk_i1] at hf
      dsimp only [m]
      rw [hf]
      simp [τF, i1]
    rw [huniv, Finset.prod_pair hne_tf, hvalT, hvalF]
    norm_num
  have hprod_single : ∏ P ∈ patternClass hr2 (Composition.single 2 hr2), m P = 2 := by
    rw [prod_patternClass hr2 (Composition.single 2 hr2) m]
    have hlen1 : (Composition.single 2 hr2).length = 1 := Composition.single_length hr2
    have hpos1 : 0 < (Composition.single 2 hr2).length :=
      (Composition.single 2 hr2).length_pos_iff.mpr hr2
    let τ0 : {τ : Fin (Composition.single 2 hr2).length → Bool //
        τ ⟨0, hpos1⟩ = true} :=
      ⟨fun _ ↦ true, rfl⟩
    have huniv : (Finset.univ : Finset {τ : Fin (Composition.single 2 hr2).length → Bool //
        τ ⟨0, hpos1⟩ = true}) = {τ0} := by
      ext τ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext; funext i
      have hi_lt : i.1 < 1 := lt_of_lt_of_eq i.isLt hlen1
      have hi0 : i = ⟨0, hpos1⟩ := Fin.ext (by omega)
      rw [hi0, τ.2, τ0.2]
    have hsu0 : (Composition.single 2 hr2).sizeUpTo 0 = 0 := Composition.sizeUpTo_zero _
    have hbf0 : (Composition.single 2 hr2).blocksFun ⟨0, hpos1⟩ = 2 :=
      Composition.single_blocksFun hr2 ⟨0, hpos1⟩
    have hval0 : m (patternOfCompSign hr2 (Composition.single 2 hr2) τ0) = 2 := by
      have hs := patternOfCompSign_secondHalf hr2 (Composition.single 2 hr2) τ0 ⟨0, hpos1⟩ 0
        (by rw [hbf0]; decide) (by rw [hsu0, hbf0]; decide)
      have hk : (⟨2 * (Composition.single 2 hr2).sizeUpTo (⟨0, hpos1⟩ :
          Fin (Composition.single 2 hr2).length) +
          (Composition.single 2 hr2).blocksFun ⟨0, hpos1⟩ + 0,
          by rw [hsu0, hbf0]; decide⟩ : Fin (2 * 2)) =
          ⟨2, by decide⟩ := Fin.ext (by dsimp only; rw [hsu0, hbf0])
      rw [hk] at hs
      dsimp only [m]
      rw [hs]
      simp [τ0]
    rw [huniv, Finset.prod_singleton, hval0]
  have hmax_eq : maxChainProd hr2 m = 12 := by
    obtain ⟨ch₀⟩ := (inferInstance : Nonempty (CompMaximalChain 2 hr2))
    have hcard_ch : Fintype.card (CompMaximalChain 2 hr2) = 1 := by
      rw [card_compMaximalChain hr2]; decide
    have huniq : ∀ ch : CompMaximalChain 2 hr2, ch = ch₀ := fun ch ↦ by
      have : Subsingleton (CompMaximalChain 2 hr2) :=
        Fintype.card_le_one_iff_subsingleton.mp hcard_ch.le
      exact Subsingleton.elim ch ch₀
    have hlt : (Composition.single 2 hr2).length < 2 := by
      rw [Composition.single_length hr2]; decide
    have hch_prod : ∏ P ∈ chainPatternUnion hr2 ch₀, m P = 12 := by
      rw [prod_chainPatternUnion_eq hr2 hlt ch₀ m, hprod_single]
      have hsec_eq : (ch₀.second hlt).1 = Composition.ones 2 := by
        rw [Composition.eq_ones_iff_length]
        have := (ch₀.second hlt).2.2
        rw [Composition.single_length hr2] at this
        exact this
      have hunion_tail : chainPatternUnion hr2 (ch₀.tail hlt) =
          patternClass hr2 (Composition.ones 2) := by
        ext P
        simp only [mem_chainPatternUnion]
        constructor
        · rintro ⟨k, hk⟩
          have hk_lt : k.1 < 2 - (ch₀.second hlt).1.length + 1 := k.isLt
          have hsec_len := (ch₀.second hlt).2.2
          have hsingle_len := Composition.single_length hr2
          have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
          rw [hk0, (ch₀.tail hlt).head_eq, hsec_eq] at hk
          exact hk
        · intro hP
          refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
          rwa [(ch₀.tail hlt).head_eq, hsec_eq]
      rw [hunion_tail, hprod_ones]
    have huniv : (Finset.univ : Finset (CompMaximalChain 2 hr2)) = {ch₀} := by
      ext ch; simp [huniq ch]
    rw [maxChainProd_def, huniv, Finset.sup_singleton, hch_prod]
  obtain ⟨H, hH_cl, hH_sz⟩ := exists_matching_max_chain_prod hr2 m hm_pos
  have hup := size_le_sum_chains_prod hr2 m hm_pos H hH_cl
  exact ⟨m, hm_ge2, H, hH_sz.trans hmax_eq, hH_cl, hup⟩

/-- Joint non-vacuity check for `r = 3` with non-unit weights `m P ≥ 2`: constructs an ordered
3-uniform matching `H` simultaneously witnessing the multiparameter lower and upper bounds. -/
theorem exists_nonvacuity_witness_r3 :
    ∃ (m : Pattern 3 → ℕ),
      (∀ P : Pattern 3, 2 ≤ m P) ∧
      ∃ H : OrderedMatching 3 ℤ,
        8 ≤ H.size ∧
        (∀ P, IsCollectable (by decide : 0 < 3) P → ∀ S, IsPatternClique H P S → S.card ≤ m P) ∧
        H.size ≤ 2 ^ (3 - 1) * ∑ ch : CompMaximalChain 3 (by decide : 0 < 3),
          ∏ P ∈ chainPatternUnion (by decide : 0 < 3) ch, m P := by
  have hr3 : 0 < 3 := by decide
  let m : Pattern 3 → ℕ := fun P ↦ if P.letter ⟨1, by decide⟩ then 2 else 3
  have hm_ge2 : ∀ P : Pattern 3, 2 ≤ m P := fun P ↦ by dsimp only [m]; split_ifs <;> omega
  have hm_pos : ∀ P, IsCollectable hr3 P → 0 < m P := fun P _ ↦ by
    have := hm_ge2 P; omega
  obtain ⟨H, hH_cl, hH_sz⟩ := exists_matching_max_chain_prod hr3 m hm_pos
  obtain ⟨ch₀⟩ := (inferInstance : Nonempty (CompMaximalChain 3 hr3))
  have hge_prod : 2 ^ 7 ≤ ∏ P ∈ chainPatternUnion hr3 ch₀, m P := by
    calc 2 ^ 7 = ∏ _P ∈ chainPatternUnion hr3 ch₀, 2 := by
          rw [Finset.prod_const, card_chainPatternUnion_maximal hr3 ch₀]
          norm_num
      _ ≤ ∏ P ∈ chainPatternUnion hr3 ch₀, m P :=
          Finset.prod_le_prod fun P _ ↦ hm_ge2 P
  have hsz_ge : 8 ≤ H.size := by
    rw [hH_sz]
    exact le_trans (by decide : 8 ≤ 2 ^ 7) (hge_prod.trans (le_maxChainProd hr3 m ch₀))
  have hup := size_le_sum_chains_prod hr3 m hm_pos H hH_cl
  exact ⟨m, hm_ge2, H, hsz_ge, hH_cl, hup⟩

end ExamplesAndNonVacuity

end Papers.arxiv_2309_04813
