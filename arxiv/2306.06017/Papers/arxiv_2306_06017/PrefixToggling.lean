module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06017.FeedbackArcSet
public import Papers.arxiv_2306_06017.RowOperations

/-!
# Greedy Non-Head Elimination, Prefix Labels, and Cycle Lower Bounds

This module formalizes Lemma 4.2 from Section 4 of T. Elise Dettling and
Darren B. Parker, *The Lights Out Game on Directed Graphs* (`arXiv:2306.06017v1`), together with
toggle-determination uniqueness and arc-disjoint $3$-cycle optimality certificates, verified under
standard Lean axioms inside `namespace Papers.arxiv_2306_06017`:

1. **Greedy non-head feedback elimination**:
   `applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex`,
   `exists_applyToggles_eq_zero_of_not_isHeadFeedbackVertex`,
   `isAlwaysWinnable_iff_forall_eq_zero_of_not_isHeadFeedbackVertex`, and the superset variant
   `isAlwaysWinnable_iff_forall_eq_zero_outside_superset`.
2. **Prefix labelings, forced non-head toggle counts, and uniqueness**:
   `prefixLabel`, `prefixIncomingSum`,
   `applyToggles_eq_prefixLabel_add_of_not_isHeadFeedbackVertex`,
   `eq_neg_prefixLabel_of_not_isHeadFeedbackVertex`,
   `eq_neg_prefixIncomingSum_of_not_isHeadFeedbackVertex`,
   `eq_neg_sum_lt_of_not_isHeadFeedbackVertex`,
   `eq_zero_of_applyToggles_zero_outside_superset`,
   `eq_of_applyToggles_eq_outside_superset`,
   `eq_zero_of_applyToggles_zero_of_eq_zero_on_headFeedback`, and
   `eq_of_applyToggles_eq_on_not_isHeadFeedbackVertex`.
3. **Arc-disjoint $3$-cycle minimum-FAS lower bounds and benchmark witness**:
   `exists_mem_feedbackArcSetOf_of_three_cycle`,
   `card_le_ncard_feedbackArcSetOf_of_disjoint_threeCycles`,
   `isMinFeedbackArcSet_of_disjoint_threeCycles`, and
   `cycTournamentFinThree_minFeedbackArcSet_witness`.

## Main declarations

- `Papers.arxiv_2306_06017.applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.exists_applyToggles_eq_zero_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_forall_eq_zero_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_forall_eq_zero_outside_superset`
- `Papers.arxiv_2306_06017.prefixLabel`, `Papers.arxiv_2306_06017.prefixIncomingSum`,
  `Papers.arxiv_2306_06017.applyToggles_eq_prefixLabel_add_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.eq_neg_prefixLabel_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.eq_neg_prefixIncomingSum_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.eq_neg_sum_lt_of_not_isHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.eq_zero_of_applyToggles_zero_outside_superset`,
  `Papers.arxiv_2306_06017.eq_of_applyToggles_eq_outside_superset`,
  `Papers.arxiv_2306_06017.eq_zero_of_applyToggles_zero_of_eq_zero_on_headFeedback`,
  `Papers.arxiv_2306_06017.eq_of_applyToggles_eq_on_not_isHeadFeedbackVertex`
- `Papers.arxiv_2306_06017.exists_mem_feedbackArcSetOf_of_three_cycle`,
  `Papers.arxiv_2306_06017.card_le_ncard_feedbackArcSetOf_of_disjoint_threeCycles`,
  `Papers.arxiv_2306_06017.isMinFeedbackArcSet_of_disjoint_threeCycles`,
  `Papers.arxiv_2306_06017.cycTournamentFinThree_minFeedbackArcSet_witness`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 4, Lemma 4.2(1) (`\label{setupwin}`, `lines 206–209`):
    `applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex`,
    `exists_applyToggles_eq_zero_of_not_isHeadFeedbackVertex`,
    `isAlwaysWinnable_iff_forall_eq_zero_of_not_isHeadFeedbackVertex`.
  - Section 4, Lemma 4.2(2) (`\label{setupwin}`, `lines 210–212`):
    `prefixLabel`, `prefixIncomingSum`,
    `applyToggles_eq_prefixLabel_add_of_not_isHeadFeedbackVertex`,
    `eq_neg_prefixLabel_of_not_isHeadFeedbackVertex`,
    `eq_neg_prefixIncomingSum_of_not_isHeadFeedbackVertex`,
    `eq_neg_sum_lt_of_not_isHeadFeedbackVertex`,
    `eq_zero_of_applyToggles_zero_of_eq_zero_on_headFeedback`,
    `eq_of_applyToggles_eq_on_not_isHeadFeedbackVertex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function
open scoped Matrix

/-! ### 1. Greedy Non-Head Elimination, Prefix Labels, and Vanishing Uniqueness -/

section GreedyAndPrefixLabel
variable {V : Type*} [Fintype V]

/-- Running the sequential greedy toggling algorithm `greedyToggles D σ lam` leaves every non-head
feedback vertex `v` of `feedbackArcSetOf D σ` with label `0`. -/
theorem applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex {D : Digraph V} {k : ℕ}
    (lam : V → ZMod k) (σ : Fin (Fintype.card V) ≃ V) {v : V}
    (hv : ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) v) :
    applyToggles D (greedyToggles D σ lam) lam v = 0 := by
  rw [← σ.apply_symm_apply v] at hv ⊢
  exact applyToggles_greedyToggles_eq_zero_of_forall_gt_not_adj lam
    (not_isHeadFeedbackVertex_feedbackArcSetOf_iff.mp hv)

/-- For any finite digraph `D`, initial labeling `lam : V → ZMod k`, and vertex ordering `σ`, there
exists a toggle vector `x : V → ZMod k` driving every non-head feedback vertex of
`feedbackArcSetOf D σ` to label `0`. -/
theorem exists_applyToggles_eq_zero_of_not_isHeadFeedbackVertex (D : Digraph V) {k : ℕ}
    (lam : V → ZMod k) (σ : Fin (Fintype.card V) ≃ V) :
    ∃ x : V → ZMod k, ∀ v : V,
      ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → applyToggles D x lam v = 0 :=
  ⟨greedyToggles D σ lam, fun _ hv ↦
    applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex lam σ hv⟩

/-- If `P : V → Prop` contains every head feedback vertex of `feedbackArcSetOf D σ`, then `D` is
`k`-Always Winnable if and only if every initial labeling vanishing outside `P` is `k`-winnable. -/
theorem isAlwaysWinnable_iff_forall_eq_zero_outside_superset (D : Digraph V) {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {P : V → Prop}
    (hP : ∀ v : V, IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → P v) :
    IsAlwaysWinnable D k ↔
      ∀ lam : V → ZMod k, (∀ v : V, ¬ P v → lam v = 0) → IsWinnable D k lam := by
  rw [isAlwaysWinnable_iff]
  refine ⟨fun h lam ↦ imp_intro (h lam), fun h lam ↦ ?_⟩
  rw [← isWinnable_applyToggles_iff D (greedyToggles D σ lam) lam]
  exact h _ fun v hv ↦ applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex lam σ
    fun hhead ↦ hv (hP v hhead)

/-- A finite digraph `D` is `k`-Always Winnable if and only if every initial labeling
`lam : V → ZMod k` that vanishes on all non-head feedback vertices of `feedbackArcSetOf D σ` is
`k`-winnable. -/
theorem isAlwaysWinnable_iff_forall_eq_zero_of_not_isHeadFeedbackVertex (D : Digraph V) {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) :
    IsAlwaysWinnable D k ↔
      ∀ lam : V → ZMod k,
        (∀ v : V, ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → lam v = 0) →
          IsWinnable D k lam :=
  isAlwaysWinnable_iff_forall_eq_zero_outside_superset D σ fun _ hv ↦ hv

/-- Intermediate vertex labeling on `D` immediately before vertex `σ i` is toggled, when vertices
are toggled according to `x : V → ZMod k` in the order given by `σ` starting from `lam`. -/
noncomputable def prefixLabel (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (x : V → ZMod k) (i : Fin (Fintype.card V)) (lam : V → ZMod k) : V → ZMod k := by
  classical
  exact fun w ↦ lam w +
    ∑ j : Fin (Fintype.card V), if j < i ∧ (σ j = w ∨ D.Adj (σ j) w) then x (σ j) else 0

/-- Definitional unfolding of `prefixLabel` under decidable vertex equality and adjacency. -/
lemma prefixLabel_def [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (x : V → ZMod k) (i : Fin (Fintype.card V))
    (lam : V → ZMod k) :
    prefixLabel D σ x i lam = fun w ↦ lam w +
      ∑ j : Fin (Fintype.card V),
        if j < i ∧ (σ j = w ∨ D.Adj (σ j) w) then x (σ j) else 0 := by
  ext w
  simp only [prefixLabel]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl

/-- Pointwise evaluation of `prefixLabel` under decidable vertex equality and adjacency. -/
theorem prefixLabel_apply [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (x : V → ZMod k) (i : Fin (Fintype.card V))
    (lam : V → ZMod k) (w : V) :
    prefixLabel D σ x i lam w = lam w +
      ∑ j : Fin (Fintype.card V),
        if j < i ∧ (σ j = w ∨ D.Adj (σ j) w) then x (σ j) else 0 := by
  rw [prefixLabel_def]

/-- Total toggle increment at vertex `σ i` contributed by earlier dominating vertices `σ j` (`j < i`
with `D.Adj (σ j) (σ i)`). -/
noncomputable def prefixIncomingSum (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (x : V → ZMod k) (i : Fin (Fintype.card V)) : ZMod k := by
  classical
  exact ∑ j : Fin (Fintype.card V), if j < i ∧ D.Adj (σ j) (σ i) then x (σ j) else 0

/-- Definitional unfolding of `prefixIncomingSum` under decidable adjacency. -/
lemma prefixIncomingSum_def (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (x : V → ZMod k) (i : Fin (Fintype.card V)) :
    prefixIncomingSum D σ x i =
      ∑ j : Fin (Fintype.card V), if j < i ∧ D.Adj (σ j) (σ i) then x (σ j) else 0 := by
  simp only [prefixIncomingSum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl

/-- At vertex `σ i` itself, `prefixLabel D σ x i lam (σ i)` equals `lam (σ i)` plus
`prefixIncomingSum D σ x i`. -/
theorem prefixLabel_apply_self_eq_add_prefixIncomingSum (D : Digraph V) {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (x : V → ZMod k) (i : Fin (Fintype.card V))
    (lam : V → ZMod k) :
    prefixLabel D σ x i lam (σ i) = lam (σ i) + prefixIncomingSum D σ x i := by
  classical
  rw [prefixLabel_apply, prefixIncomingSum_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (j < i ∧ (σ j = σ i ∨ D.Adj (σ j) (σ i))) ↔ (j < i ∧ D.Adj (σ j) (σ i)) :=
    ⟨fun ⟨hj, hor⟩ ↦ ⟨hj, hor.resolve_left fun heq ↦ hj.ne (σ.injective heq)⟩,
      fun ⟨hj, hadj⟩ ↦ ⟨hj, .inr hadj⟩⟩
  simp only [hiff]

/-- Under decidable adjacency, the intermediate label at `σ i` right before step `i` equals
`lam (σ i)` plus the sum of `x (σ j)` over earlier vertices `j < i` dominating `σ i`. -/
theorem prefixLabel_apply_self (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (x : V → ZMod k) (i : Fin (Fintype.card V))
    (lam : V → ZMod k) :
    prefixLabel D σ x i lam (σ i) = lam (σ i) +
      ∑ j : Fin (Fintype.card V), if j < i ∧ D.Adj (σ j) (σ i) then x (σ j) else 0 := by
  rw [prefixLabel_apply_self_eq_add_prefixIncomingSum, prefixIncomingSum_def]

/-- If every earlier vertex `σ j` (`j < i`) dominating `σ i` has `x (σ j) = 0`, then
`prefixIncomingSum D σ x i = 0`. -/
theorem prefixIncomingSum_eq_zero_of_forall_lt {D : Digraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} {x : V → ZMod k} {i : Fin (Fintype.card V)}
    (h : ∀ j : Fin (Fintype.card V), j < i → D.Adj (σ j) (σ i) → x (σ j) = 0) :
    prefixIncomingSum D σ x i = 0 := by
  classical
  rw [prefixIncomingSum_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj
  · exact h j hj.1 hj.2
  · rfl

/-- For a non-head feedback vertex `σ i` of `feedbackArcSetOf D σ`, its final label under any
toggle vector `x` equals its prefix label `prefixLabel D σ x i lam (σ i)` plus `x (σ i)`. -/
theorem applyToggles_eq_prefixLabel_add_of_not_isHeadFeedbackVertex {D : Digraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (x lam : V → ZMod k) {i : Fin (Fintype.card V)}
    (hv : ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i)) :
    applyToggles D x lam (σ i) = prefixLabel D σ x i lam (σ i) + x (σ i) := by
  classical
  have hgt := not_isHeadFeedbackVertex_feedbackArcSetOf_iff.mp hv
  rw [applyToggles_apply, prefixLabel_apply_self, add_assoc]
  congr 1
  have hreindex : (∑ v : V, if v = σ i ∨ D.Adj v (σ i) then x v else 0) =
      ∑ j : Fin (Fintype.card V), if σ j = σ i ∨ D.Adj (σ j) (σ i) then x (σ j) else 0 :=
    (Fintype.sum_equiv σ _ _ fun j ↦ rfl).symm
  have hsingle : x (σ i) = ∑ j : Fin (Fintype.card V), if j = i then x (σ j) else 0 := by
    simp
  rw [hreindex, hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with hlt | rfl | hij
  · have hne : j ≠ i := hlt.ne
    have hneσ : σ j ≠ σ i := σ.injective.ne hne
    simp [hlt, hne, hneσ]
  · simp
  · have hnot_lt : ¬ j < i := not_lt_of_gt hij
    have hne : j ≠ i := hij.ne'
    have hneσ : σ j ≠ σ i := σ.injective.ne hne
    simp [hnot_lt, hne, hneσ, hgt j hij]

/-- **Forced toggle count at non-head feedback vertices (general form)**: if `σ i` is not a head
feedback vertex of `feedbackArcSetOf D σ` and ends with label `0` under `x`, then `x (σ i)` equals
`-prefixLabel D σ x i lam (σ i)`. -/
theorem eq_neg_prefixLabel_of_not_isHeadFeedbackVertex {D : Digraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} {x lam : V → ZMod k} {i : Fin (Fintype.card V)}
    (hv : ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i))
    (hzero : applyToggles D x lam (σ i) = 0) :
    x (σ i) = -prefixLabel D σ x i lam (σ i) := by
  rw [applyToggles_eq_prefixLabel_add_of_not_isHeadFeedbackVertex x lam hv, add_comm] at hzero
  exact add_eq_zero_iff_eq_neg.mp hzero

/-- **Forced toggle count at non-head feedback vertices (zero-initial-label `prefixIncomingSum`
form)**: if `lam (σ i) = 0`, `σ i` is not a head feedback vertex of `feedbackArcSetOf D σ`, and
`applyToggles D x lam (σ i) = 0`, then `x (σ i) = -prefixIncomingSum D σ x i`. -/
theorem eq_neg_prefixIncomingSum_of_not_isHeadFeedbackVertex {D : Digraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} {x lam : V → ZMod k} {i : Fin (Fintype.card V)}
    (hlam : lam (σ i) = 0) (hv : ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i))
    (hzero : applyToggles D x lam (σ i) = 0) :
    x (σ i) = -prefixIncomingSum D σ x i := by
  rw [eq_neg_prefixLabel_of_not_isHeadFeedbackVertex hv hzero,
    prefixLabel_apply_self_eq_add_prefixIncomingSum, hlam, zero_add]

/-- **Forced toggle count at non-head feedback vertices (explicit prefix sum form)**: under
decidable adjacency, if `lam (σ i) = 0`, `σ i` is not a head feedback vertex of
`feedbackArcSetOf D σ`, and `applyToggles D x lam (σ i) = 0`, then `x (σ i)` is the negation of the
sum of `x (σ j)` over earlier dominating vertices `j < i`. -/
theorem eq_neg_sum_lt_of_not_isHeadFeedbackVertex {D : Digraph V} [DecidableRel D.Adj] {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} {x lam : V → ZMod k} {i : Fin (Fintype.card V)}
    (hlam : lam (σ i) = 0) (hv : ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i))
    (hzero : applyToggles D x lam (σ i) = 0) :
    x (σ i) = -∑ j : Fin (Fintype.card V),
      if j < i ∧ D.Adj (σ j) (σ i) then x (σ j) else 0 := by
  rw [eq_neg_prefixIncomingSum_of_not_isHeadFeedbackVertex hlam hv hzero, prefixIncomingSum_def]

/-- If `P : V → Prop` contains every head feedback vertex of `feedbackArcSetOf D σ`, and a toggle
vector `d : V → ZMod k` vanishes on `P` while preserving label `0` outside `P` from the zero
initial labeling, then `d = 0`. -/
theorem eq_zero_of_applyToggles_zero_outside_superset {D : Digraph V} {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {P : V → Prop}
    (hP : ∀ v : V, IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → P v) {d : V → ZMod k}
    (hvan : ∀ v : V, P v → d v = 0)
    (hnon : ∀ v : V, ¬ P v → applyToggles D d 0 v = 0) :
    d = 0 := by
  have hall : ∀ (n : ℕ) (i : Fin (Fintype.card V)), i.1 = n → d (σ i) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      by_cases hv : P (σ i)
      · exact hvan (σ i) hv
      · have hnh : ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i) :=
          fun hhead ↦ hv (hP (σ i) hhead)
        rw [eq_neg_prefixIncomingSum_of_not_isHeadFeedbackVertex rfl hnh (hnon (σ i) hv),
          prefixIncomingSum_eq_zero_of_forall_lt fun j hj _ ↦ ih j.1 (hi ▸ hj) j rfl, neg_zero]
  ext v
  rw [← σ.apply_symm_apply v]
  exact hall (σ.symm v).1 (σ.symm v) rfl

/-- If `P : V → Prop` contains every head feedback vertex of `feedbackArcSetOf D σ`, and two toggle
vectors `x, y : V → ZMod k` agree on `P` while producing equal final labels outside `P` from an
initial labeling `lam`, then `x = y`. -/
theorem eq_of_applyToggles_eq_outside_superset {D : Digraph V} {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {P : V → Prop}
    (hP : ∀ v : V, IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → P v) {x y lam : V → ZMod k}
    (hagree : ∀ v : V, P v → x v = y v)
    (hnon : ∀ v : V, ¬ P v → applyToggles D x lam v = applyToggles D y lam v) :
    x = y := by
  suffices hdiff : x - y = 0 from sub_eq_zero.mp hdiff
  refine eq_zero_of_applyToggles_zero_outside_superset σ hP
    (fun v hv ↦ sub_eq_zero.mpr (hagree v hv)) fun v hv ↦ ?_
  have heq := hnon v hv
  rw [applyToggles_eq_add_vecMul, applyToggles_eq_add_vecMul] at heq
  rw [applyToggles_eq_add_vecMul, zero_add, Matrix.sub_vecMul, Pi.sub_apply,
    sub_eq_zero.mpr (add_left_cancel heq)]

/-- **Vanishing on head feedback vertices forces global vanishing**: if a toggle vector
`d : V → ZMod k` vanishes on every head feedback vertex of `feedbackArcSetOf D σ` and preserves
label `0` at every non-head feedback vertex from the zero initial labeling, then `d = 0`. -/
theorem eq_zero_of_applyToggles_zero_of_eq_zero_on_headFeedback {D : Digraph V} {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {d : V → ZMod k}
    (hhead : ∀ v : V, IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → d v = 0)
    (hnon : ∀ v : V, ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) v →
      applyToggles D d 0 v = 0) :
    d = 0 :=
  eq_zero_of_applyToggles_zero_outside_superset σ (fun _ hv ↦ hv) hhead hnon

/-- **Uniqueness of toggles from head feedback values**: if two toggle vectors `x, y : V → ZMod k`
agree on all head feedback vertices of `feedbackArcSetOf D σ` and produce equal final labels on all
non-head feedback vertices from an initial labeling `lam`, then `x = y`. -/
theorem eq_of_applyToggles_eq_on_not_isHeadFeedbackVertex {D : Digraph V} {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) {x y lam : V → ZMod k}
    (hhead : ∀ v : V, IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → x v = y v)
    (hnon : ∀ v : V, ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) v →
      applyToggles D x lam v = applyToggles D y lam v) :
    x = y :=
  eq_of_applyToggles_eq_outside_superset σ (fun _ hv ↦ hv) hhead hnon

end GreedyAndPrefixLabel

/-! ### 2. Arc-Disjoint $3$-Cycle Lower Bounds and Tournament Benchmark Witness -/

section DisjointThreeCycles
variable {V : Type*} [Fintype V]

/-- In a finite loopless digraph `D`, every directed $3$-cycle `a → b → c → a` contributes at least
one arc to `feedbackArcSetOf D τ` for every vertex ordering `τ`. -/
theorem exists_mem_feedbackArcSetOf_of_three_cycle {D : Digraph V} (hloop : D.IsLoopless)
    {a b c : V} (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a)
    (τ : Fin (Fintype.card V) ≃ V) :
    (a, b) ∈ feedbackArcSetOf D τ ∨ (b, c) ∈ feedbackArcSetOf D τ ∨
      (c, a) ∈ feedbackArcSetOf D τ := by
  by_contra hnone
  push Not at hnone
  simp only [mem_feedbackArcSetOf_iff] at hnone
  obtain ⟨h₁, h₂, h₃⟩ := hnone
  have hle₁ : τ.symm a ≤ τ.symm b := not_lt.mp fun hlt ↦ h₁ ⟨hab, hlt⟩
  have hle₂ : τ.symm b ≤ τ.symm c := not_lt.mp fun hlt ↦ h₂ ⟨hbc, hlt⟩
  have hle₃ : τ.symm c ≤ τ.symm a := not_lt.mp fun hlt ↦ h₃ ⟨hca, hlt⟩
  have hab_eq : a = b := τ.symm.injective (le_antisymm hle₁ (hle₂.trans hle₃))
  exact hloop.not_adj_self a (hab_eq ▸ hab)

/-- **Arc-disjoint $3$-cycle lower bound**: if a finite loopless digraph `D` contains `m` pairwise
arc-disjoint directed $3$-cycles `cyc : Fin m → V × V × V`, then `m ≤ (feedbackArcSetOf D τ).ncard`
for every vertex ordering `τ`. -/
theorem card_le_ncard_feedbackArcSetOf_of_disjoint_threeCycles {D : Digraph V}
    (hloop : D.IsLoopless) {m : ℕ} (cyc : Fin m → V × V × V)
    (hcyc : ∀ r : Fin m,
      D.Adj (cyc r).1 (cyc r).2.1 ∧ D.Adj (cyc r).2.1 (cyc r).2.2 ∧
        D.Adj (cyc r).2.2 (cyc r).1)
    (hdisj : ∀ ⦃r₁ r₂ : Fin m⦄, r₁ ≠ r₂ →
      Disjoint
        ({((cyc r₁).1, (cyc r₁).2.1), ((cyc r₁).2.1, (cyc r₁).2.2),
          ((cyc r₁).2.2, (cyc r₁).1)} : Set (V × V))
        {((cyc r₂).1, (cyc r₂).2.1), ((cyc r₂).2.1, (cyc r₂).2.2),
          ((cyc r₂).2.2, (cyc r₂).1)})
    (τ : Fin (Fintype.card V) ≃ V) :
    m ≤ (feedbackArcSetOf D τ).ncard := by
  let cycleSet : Fin m → Set (V × V) := fun r ↦
    {((cyc r).1, (cyc r).2.1), ((cyc r).2.1, (cyc r).2.2), ((cyc r).2.2, (cyc r).1)}
  have hex : ∀ r : Fin m, ∃ p : V × V, p ∈ feedbackArcSetOf D τ ∧ p ∈ cycleSet r := by
    intro r
    rcases exists_mem_feedbackArcSetOf_of_three_cycle hloop
        (hcyc r).1 (hcyc r).2.1 (hcyc r).2.2 τ with hab | hbc | hca
    · exact ⟨_, hab, .inl rfl⟩
    · exact ⟨_, hbc, .inr (.inl rfl)⟩
    · exact ⟨_, hca, .inr (.inr rfl)⟩
  let f : Fin m → V × V := fun r ↦ Classical.choose (hex r)
  have hf_fas : ∀ r : Fin m, f r ∈ feedbackArcSetOf D τ :=
    fun r ↦ (Classical.choose_spec (hex r)).1
  have hf_cyc : ∀ r : Fin m, f r ∈ cycleSet r :=
    fun r ↦ (Classical.choose_spec (hex r)).2
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hf_cyc r₁) (heq ▸ hf_cyc r₂)
  calc
    m = Nat.card (Fin m) := (Nat.card_fin m).symm
    _ = (Set.range f).ncard := (Set.ncard_range_of_injective hf_inj).symm
    _ ≤ (feedbackArcSetOf D τ).ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hf_fas) (Set.toFinite _)

/-- **Optimality certificate from arc-disjoint $3$-cycles**: if `(feedbackArcSetOf D σ).ncard ≤ m`
and `D` contains `m` pairwise arc-disjoint directed $3$-cycles, then `feedbackArcSetOf D σ` is a
minimum feedback arc set of `D` of cardinality `m`. -/
theorem isMinFeedbackArcSet_of_disjoint_threeCycles {D : Digraph V} (hloop : D.IsLoopless)
    {σ : Fin (Fintype.card V) ≃ V} {m : ℕ} (hle : (feedbackArcSetOf D σ).ncard ≤ m)
    (cyc : Fin m → V × V × V)
    (hcyc : ∀ r : Fin m,
      D.Adj (cyc r).1 (cyc r).2.1 ∧ D.Adj (cyc r).2.1 (cyc r).2.2 ∧
        D.Adj (cyc r).2.2 (cyc r).1)
    (hdisj : ∀ ⦃r₁ r₂ : Fin m⦄, r₁ ≠ r₂ →
      Disjoint
        ({((cyc r₁).1, (cyc r₁).2.1), ((cyc r₁).2.1, (cyc r₁).2.2),
          ((cyc r₁).2.2, (cyc r₁).1)} : Set (V × V))
        {((cyc r₂).1, (cyc r₂).2.1), ((cyc r₂).2.1, (cyc r₂).2.2),
          ((cyc r₂).2.2, (cyc r₂).1)}) :
    IsMinFeedbackArcSet D (feedbackArcSetOf D σ) ∧ (feedbackArcSetOf D σ).ncard = m := by
  have hge : ∀ τ : Fin (Fintype.card V) ≃ V, m ≤ (feedbackArcSetOf D τ).ncard :=
    card_le_ncard_feedbackArcSetOf_of_disjoint_threeCycles hloop cyc hcyc hdisj
  exact ⟨isMinFeedbackArcSet_iff.mpr
    ⟨isFeedbackArcSet_feedbackArcSetOf D σ, fun τ ↦ hle.trans (hge τ)⟩,
    le_antisymm hle (hge σ)⟩

end DisjointThreeCycles

section BenchmarkWitness

/-- Joint intended-domain benchmark witness on the strongly connected $3$-tournament
`cycTournamentFinThree` (`0 → 1 → 2 → 0`): for `σ = Equiv.refl (Fin 3)`, `S = {(2, 0)}` is a
minimum feedback arc set of size `1` with head feedback vertex `0`, tail-only feedback vertex `2`,
non-feedback vertex `1`, sharp index gap `2 - 0 = 2`, and verified greedy non-head elimination over
`ZMod 3`. -/
theorem cycTournamentFinThree_minFeedbackArcSet_witness :
    let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Equiv.refl (Fin 3)
    let S : Set (Fin 3 × Fin 3) := {(2, 0)}
    cycTournamentFinThree.IsTournament ∧
      @Quiver.IsStronglyConnected (Fin 3) ⟨cycTournamentFinThree.AdjHom⟩ ∧
      feedbackArcSetOf cycTournamentFinThree σ = S ∧
      IsMinFeedbackArcSet cycTournamentFinThree S ∧
      S.ncard = 1 ∧
      IsHeadFeedbackVertex S 0 ∧ ¬ IsTailFeedbackVertex S 0 ∧
      ¬ IsHeadFeedbackVertex S 1 ∧ ¬ IsTailFeedbackVertex S 1 ∧
      ¬ IsHeadFeedbackVertex S 2 ∧ IsTailFeedbackVertex S 2 ∧
      2 ≤ (2 : ℕ) - (0 : ℕ) ∧
      ∀ lam : Fin 3 → ZMod 3,
        applyToggles cycTournamentFinThree (greedyToggles cycTournamentFinThree σ lam) lam 1 = 0 ∧
          applyToggles cycTournamentFinThree (greedyToggles cycTournamentFinThree σ lam) lam 2 =
            0 := by
  dsimp only
  let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Equiv.refl (Fin 3)
  have hfas : feedbackArcSetOf cycTournamentFinThree σ = {(2, 0)} := by
    ext ⟨u, v⟩
    rw [mem_feedbackArcSetOf_iff]
    simp only [cycTournamentFinThree_adj, Set.mem_singleton_iff, Prod.mk.injEq, σ]
    fin_cases u <;> fin_cases v <;> decide
  have hcard : (feedbackArcSetOf cycTournamentFinThree σ).ncard = 1 := by
    rw [hfas, Set.ncard_singleton]
  obtain ⟨hmin, -⟩ := isMinFeedbackArcSet_of_disjoint_threeCycles
    isTournament_cycTournamentFinThree.isLoopless hcard.le (fun _ : Fin 1 ↦ (0, 1, 2))
    (fun _ ↦ by simp only [cycTournamentFinThree_adj]; decide)
    (fun r₁ r₂ hne ↦ (hne (Subsingleton.elim r₁ r₂)).elim)
  rw [hfas] at hmin
  have hnh1 : ¬ IsHeadFeedbackVertex ({(2, 0)} : Set (Fin 3 × Fin 3)) 1 := by simp
  have hnh2 : ¬ IsHeadFeedbackVertex ({(2, 0)} : Set (Fin 3 × Fin 3)) 2 := by simp
  refine ⟨isTournament_cycTournamentFinThree, isStronglyConnected_cycTournamentFinThree, hfas, hmin,
    Set.ncard_singleton _, isHeadFeedbackVertex_iff.mpr ⟨2, rfl⟩, by simp, hnh1, by simp, hnh2,
    isTailFeedbackVertex_iff.mpr ⟨0, rfl⟩, by decide, fun lam ↦ ⟨?_, ?_⟩⟩
  · exact applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex lam σ (hfas ▸ hnh1)
  · exact applyToggles_greedyToggles_eq_zero_of_not_isHeadFeedbackVertex lam σ (hfas ▸ hnh2)

end BenchmarkWitness

end Papers.arxiv_2306_06017
