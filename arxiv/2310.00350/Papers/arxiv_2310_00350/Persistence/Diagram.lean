module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Count
public import Papers.arxiv_2310_00350.Persistence.Betti

import Mathlib.Data.Finset.Sort

/-!
# Canonical $k$-Cluster Persistence Diagram and Bar-Counting Identities

This module defines the canonical finite 0-dimensional $k$-cluster persistence diagram
`kClusterDiagram` of any finite weighted simple graph `(G, W)` via Möbius inversion of
$\beta_0^{r, s}(G^{(k)})$ over the sorted candidate threshold grid (requiring no uniqueness of
edge weights), and proves:

1. **Exact bar-counting identities**: the rectangle inclusion-exclusion identity
   `card_kClusterDiagram_Ioc_Ioc` (and signed `ℤ` form `intCast_card_kClusterDiagram_Ioc_Ioc`) and
   the persistent-Betti decomposition `card_kClusterDiagram_Iic_Ioi_add_infiniteBars`.
2. **Cardinality and invariance**: $k \cdot |\mathrm{Dgm}^{(k)}(G, W)| \le |V|$
   (`card_kClusterDiagram_le`) and weighted-graph isomorphism invariance
   (`kClusterDiagram_congr_equiv`).
3. **Section 3 properties**: strict above-diagonal condition (`lt_of_mem_kClusterDiagram`),
   degenerate birth times at $k = 1$ (`fst_eq_zero_of_mem_kClusterDiagram_one`), birth lower
   bounds (`lt_fst_of_mem_kClusterDiagram`, `pos_fst_of_mem_kClusterDiagram`), death upper bounds
   under connectivity (`snd_le_of_mem_kClusterDiagram_of_connected`), and existence of long finite
   bars when $\beta_0^{r, R} \ge 2$ (`exists_mem_kClusterDiagram_of_two_le_betti`).

## Main declarations

- `Papers.arxiv_2310_00350.kClusterInfiniteBars`,
  `Papers.arxiv_2310_00350.kClusterInfiniteBars_le_one_of_connected`:
  count of infinitely persistent clusters born by time `r`.
- `Papers.arxiv_2310_00350.kClusterDiagram`: canonical finite $k$-cluster persistence diagram.
- `Papers.arxiv_2310_00350.card_kClusterDiagram_Ioc_Ioc`,
  `Papers.arxiv_2310_00350.intCast_card_kClusterDiagram_Ioc_Ioc`,
  `Papers.arxiv_2310_00350.card_kClusterDiagram_Iic_Ioi_add_infiniteBars`:
  exact Möbius / bar-counting identities.
- `Papers.arxiv_2310_00350.card_kClusterDiagram_le`,
  `Papers.arxiv_2310_00350.kClusterDiagram_congr_equiv`:
  total cardinality bound and isomorphism invariance.
- `Papers.arxiv_2310_00350.lt_of_mem_kClusterDiagram`,
  `Papers.arxiv_2310_00350.lt_fst_of_mem_kClusterDiagram`,
  `Papers.arxiv_2310_00350.pos_fst_of_mem_kClusterDiagram`,
  `Papers.arxiv_2310_00350.snd_le_of_mem_kClusterDiagram_of_connected`,
  `Papers.arxiv_2310_00350.exists_mem_kClusterDiagram_of_two_le_betti`:
  Section 3 structural bounds on birth and death times.

## Source correspondence

- `main.tex` Section 3 (`sec:filt`, lines 118–143): `kClusterDiagram`,
  `fst_eq_zero_of_mem_kClusterDiagram_one`, `lt_fst_of_mem_kClusterDiagram`,
  `snd_le_of_mem_kClusterDiagram_of_connected`.
- `main.tex` Section 4 (`sec:alg`, line 190): `lt_of_mem_kClusterDiagram`.
- `main.tex` Section 6.2 & Appendix B (lines 534–551, 662–714): `card_kClusterDiagram_Ioc_Ioc`,
  `card_kClusterDiagram_Iic_Ioi_add_infiniteBars`, `exists_mem_kClusterDiagram_of_two_le_betti`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u v

section KClusterDiagram

variable {V : Type u} [Fintype V]

/-- The number of infinitely persistent bars in the $k$-cluster filtration born at or before `r`:
connected components of `G` containing at least one vertex with $N_r(v) \ge k$. -/
noncomputable def kClusterInfiniteBars (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (r : ℝ≥0) : ℕ :=
  ({C : G.ConnectedComponent |
    ∃ v : V, G.connectedComponentMk v = C ∧ k ≤ clusterSize G W r v}).ncard

/-- Definitional equality for `kClusterInfiniteBars`. -/
theorem kClusterInfiniteBars_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (r : ℝ≥0) :
    kClusterInfiniteBars G W k r =
      ({C : G.ConnectedComponent |
        ∃ v : V, G.connectedComponentMk v = C ∧ k ≤ clusterSize G W r v}).ncard := by
  rfl

/-- When `G` is connected, there is at most one infinitely persistent bar. -/
theorem kClusterInfiniteBars_le_one_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (W : Sym2 V → ℝ≥0) (k : ℕ) (r : ℝ≥0) :
    kClusterInfiniteBars G W k r ≤ 1 := by
  classical
  have : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  calc
    kClusterInfiniteBars G W k r ≤ (Set.univ : Set G.ConnectedComponent).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card G.ConnectedComponent := Set.ncard_univ _
    _ = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
    _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr this

/-- The finite set of candidate thresholds `{0} ∪ W '' G.edgeFinset`. -/
private noncomputable def thresholdFinset (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) : Finset ℝ≥0 := by
  classical
  exact insert (0 : ℝ≥0) (G.edgeFinset.image W)

/-- The strictly increasing sorted list of candidate thresholds. -/
private noncomputable def thresholdList (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) : List ℝ≥0 :=
  (thresholdFinset G W).sort (· ≤ ·)

private lemma thresholdList_pairwise_lt (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    (thresholdList G W).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle : (thresholdList G W)[i] ≤ (thresholdList G W)[j] :=
    List.pairwise_iff_getElem.mp (Finset.pairwise_sort (thresholdFinset G W) (· ≤ ·)) i j hi hj hij
  have hne : (thresholdList G W)[i] ≠ (thresholdList G W)[j] := by
    intro hEq
    have hinj := List.nodup_iff_injective_getElem.mp
      (Finset.sort_nodup (thresholdFinset G W) (· ≤ ·))
    have hfin : (⟨i, hi⟩ : Fin (thresholdList G W).length) = ⟨j, hj⟩ := hinj hEq
    exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
  exact lt_of_le_of_ne hle hne

private lemma thresholdList_strictMono (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    {i j : ℕ} (hi : i < (thresholdList G W).length) (hj : j < (thresholdList G W).length)
    (hij : i < j) :
    (thresholdList G W)[i] < (thresholdList G W)[j] :=
  List.pairwise_iff_getElem.mp (thresholdList_pairwise_lt G W) i j hi hj hij

private lemma thresholdList_mono (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    {i j : ℕ} (hi : i < (thresholdList G W).length) (hj : j < (thresholdList G W).length)
    (hij : i ≤ j) :
    (thresholdList G W)[i] ≤ (thresholdList G W)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (thresholdList_strictMono G W hi hj hlt).le

private lemma thresholdList_length_pos (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    0 < (thresholdList G W).length := by
  rw [thresholdList, Finset.length_sort]
  exact Finset.card_pos.mpr ⟨0, by classical simp [thresholdFinset]⟩

private lemma thresholdList_getElem_zero (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    (thresholdList G W)[0]'(thresholdList_length_pos G W) = 0 := by
  have h0mem : (0 : ℝ≥0) ∈ thresholdList G W := by
    rw [thresholdList, Finset.mem_sort]
    classical simp [thresholdFinset]
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp h0mem
  refine le_antisymm ?_ bot_le
  rw [← hval]
  exact thresholdList_mono G W (thresholdList_length_pos G W) hi (Nat.zero_le i)

private lemma thresholdIndex_set_nonempty (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (r : ℝ≥0) :
    ((Finset.range (thresholdList G W).length).filter fun i ↦
      if h : i < (thresholdList G W).length then (thresholdList G W)[i] ≤ r else False).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (thresholdList_length_pos G W), by
    simp [thresholdList_length_pos G W, thresholdList_getElem_zero]⟩⟩

/-- The index of the largest element in `thresholdList G W` that is `≤ r`. -/
private noncomputable def thresholdIndex (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (r : ℝ≥0) : ℕ :=
  ((Finset.range (thresholdList G W).length).filter fun i ↦
    if h : i < (thresholdList G W).length then (thresholdList G W)[i] ≤ r else False).max'
    (thresholdIndex_set_nonempty G W r)

private lemma thresholdIndex_lt (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (r : ℝ≥0) :
    thresholdIndex G W r < (thresholdList G W).length := by
  have hmem := Finset.max'_mem _ (thresholdIndex_set_nonempty G W r)
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

private lemma thresholdList_le_iff_le_index (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (r : ℝ≥0)
    {i : ℕ} (hi : i < (thresholdList G W).length) :
    (thresholdList G W)[i] ≤ r ↔ i ≤ thresholdIndex G W r := by
  constructor
  · intro hle
    exact Finset.le_max' _ i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simp [hi, hle]⟩)
  · intro hle
    have hmax_mem : thresholdIndex G W r ∈
        (Finset.range (thresholdList G W).length).filter fun j ↦
          if h : j < (thresholdList G W).length then (thresholdList G W)[j] ≤ r else False :=
      Finset.max'_mem _ (thresholdIndex_set_nonempty G W r)
    have hmax_le : (thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r) ≤ r := by
      have h := (Finset.mem_filter.mp hmax_mem).2
      simpa [thresholdIndex_lt G W r] using h
    exact (thresholdList_mono G W hi (thresholdIndex_lt G W r) hle).trans hmax_le

private lemma thresholdIndex_mono (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {r s : ℝ≥0}
    (hrs : r ≤ s) : thresholdIndex G W r ≤ thresholdIndex G W s := by
  rw [← thresholdList_le_iff_le_index G W s (thresholdIndex_lt G W r)]
  exact ((thresholdList_le_iff_le_index G W r (thresholdIndex_lt G W r)).mpr le_rfl).trans hrs

private lemma standardSublevel_thresholdIndex (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (r : ℝ≥0) :
    standardSublevel G W ((thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r)) =
      standardSublevel G W r := by
  have hle : (thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r) ≤ r :=
    (thresholdList_le_iff_le_index G W r (thresholdIndex_lt G W r)).mpr le_rfl
  refine le_antisymm (standardSublevel_mono G W hle) fun a b hab ↦ ?_
  rw [standardSublevel_adj] at hab ⊢
  refine ⟨hab.1, ?_⟩
  have hmem : W s(a, b) ∈ thresholdList G W := by
    rw [thresholdList, Finset.mem_sort]
    classical
    simp only [thresholdFinset, Finset.mem_insert, Finset.mem_image, mem_edgeFinset]
    exact Or.inr ⟨s(a, b), hab.1, rfl⟩
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
  rw [← hval]
  exact thresholdList_mono G W hi (thresholdIndex_lt G W r)
    ((thresholdList_le_iff_le_index G W r hi).mp (hval.symm ▸ hab.2))

private lemma standardSublevel_last (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    standardSublevel G W
      ((thresholdList G W)[(thresholdList G W).length - 1]'(by
        have := thresholdList_length_pos G W; omega)) = G := by
  refine le_antisymm (standardSublevel_le G W _) fun a b hab ↦ ?_
  rw [standardSublevel_adj]
  refine ⟨hab, ?_⟩
  have hmem : W s(a, b) ∈ thresholdList G W := by
    rw [thresholdList, Finset.mem_sort]
    classical
    simp only [thresholdFinset, Finset.mem_insert, Finset.mem_image, mem_edgeFinset]
    exact Or.inr ⟨s(a, b), hab, rfl⟩
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
  rw [← hval]
  exact thresholdList_mono G W hi (by have := thresholdList_length_pos G W; omega) (by omega)

/-- Grid values of a persistence rank table `f : ℝ≥0 → ℝ≥0 → ℕ` shifted so `i = 0` is `0`. -/
private def bettiGrid (T : List ℝ≥0) (f : ℝ≥0 → ℝ≥0 → ℕ) (i j : ℕ) : ℕ :=
  if _ : i = 0 then 0
  else if h : i - 1 < T.length ∧ j < T.length then f (T[i - 1]'h.1) (T[j]'h.2)
  else 0

/-- First birth-difference `Δ_i(j) := bettiGrid (i + 1) j - bettiGrid i j`. -/
private def diffGrid (T : List ℝ≥0) (f : ℝ≥0 → ℝ≥0 → ℕ) (i j : ℕ) : ℕ :=
  bettiGrid T f (i + 1) j - bettiGrid T f i j

/-- Möbius multiplicity `μ(i, j)` of the bar `(T[i], T[j])` for `i < j`. -/
private def diagMult (T : List ℝ≥0) (f : ℝ≥0 → ℝ≥0 → ℕ) (i j : ℕ) : ℕ :=
  if i < j then diffGrid T f i (j - 1) - diffGrid T f i j else 0

/-- Multiset of finite bars constructed from threshold list `T` and rank table `f`. -/
private def diagramFromThresholds (T : List ℝ≥0) (f : ℝ≥0 → ℝ≥0 → ℕ) : Multiset (ℝ≥0 × ℝ≥0) :=
  ∑ i ∈ Finset.range T.length, ∑ j ∈ Finset.range T.length,
    if h : i < T.length ∧ j < T.length then
      Multiset.replicate (diagMult T f i j) (T[i]'h.1, T[j]'h.2)
    else 0

private lemma countP_finset_sum {α ι : Type*} (s : Finset ι) (g : ι → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, g x).countP P = ∑ x ∈ s, (g x).countP P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.countP_add, ih]

private lemma card_finset_sum {α ι : Type*} (s : Finset ι) (g : ι → Multiset α) :
    (∑ x ∈ s, g x).card = ∑ x ∈ s, (g x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

private lemma mem_finset_sum {α ι : Type*} (s : Finset ι) (g : ι → Multiset α) (x : α) :
    x ∈ ∑ i ∈ s, g i ↔ ∃ i ∈ s, x ∈ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma countP_replicate {α : Type*} (P : α → Prop) [DecidablePred P] (n : ℕ) (x : α) :
    (Multiset.replicate n x).countP P = if P x then n else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Multiset.replicate_succ, Multiset.countP_cons, ih]
    split_ifs <;> omega

private lemma diagramFromThresholds_countP (T : List ℝ≥0) (f : ℝ≥0 → ℝ≥0 → ℕ)
    (P : ℝ≥0 × ℝ≥0 → Prop) [DecidablePred P] :
    (diagramFromThresholds T f).countP P =
      ∑ i ∈ Finset.range T.length, ∑ j ∈ Finset.range T.length,
        if h : i < T.length ∧ j < T.length then
          if P (T[i]'h.1, T[j]'h.2) then diagMult T f i j else 0
        else 0 := by
  unfold diagramFromThresholds
  rw [countP_finset_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [countP_finset_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h : i < T.length ∧ j < T.length := ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩
  simp [h, countP_replicate]

/-- Restrict a 2D indicator sum over `range n × range n` to `Ico p q × Ico a b`. -/
private lemma sum_range_box_eq_Ico {T : List ℝ≥0} {g : ℕ → ℕ → ℕ}
    (P₁ P₂ : ℝ≥0 → Prop) [DecidablePred P₁] [DecidablePred P₂]
    {p q a b : ℕ} (hq : q ≤ T.length) (hb : b ≤ T.length)
    (hP₁ : ∀ (i : ℕ) (hi : i < T.length), P₁ (T[i]'hi) ↔ i ∈ Finset.Ico p q)
    (hP₂ : ∀ (j : ℕ) (hj : j < T.length), P₂ (T[j]'hj) ↔ j ∈ Finset.Ico a b) :
    (∑ i ∈ Finset.range T.length, ∑ j ∈ Finset.range T.length,
      if h : i < T.length ∧ j < T.length then
        if P₁ (T[i]'h.1) ∧ P₂ (T[j]'h.2) then g i j else 0
      else 0) =
    ∑ i ∈ Finset.Ico p q, ∑ j ∈ Finset.Ico a b, g i j := by
  rw [← Finset.sum_subset
    (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hq))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i < T.length := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hq
    have h1 : P₁ (T[i]'hiT) := (hP₁ i hiT).mpr hi
    rw [← Finset.sum_subset
      (fun j hj ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjT : j < T.length := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb
      have h2 : P₂ (T[j]'hjT) := (hP₂ j hjT).mpr hj
      simp only [hiT, hjT, and_self, ↓reduceDIte, h1, h2, ↓reduceIte]
    · intro j hjT hjnot
      have hjT' : j < T.length := Finset.mem_range.mp hjT
      have hn2 : ¬ P₂ (T[j]'hjT') := fun h ↦ hjnot ((hP₂ j hjT').mp h)
      simp only [hiT, hjT', and_self, ↓reduceDIte, hn2, and_false, ↓reduceIte]
  · intro i hiT hinot
    have hiT' : i < T.length := Finset.mem_range.mp hiT
    have hn1 : ¬ P₁ (T[i]'hiT') := fun h ↦ hinot ((hP₁ i hiT').mp h)
    refine Finset.sum_eq_zero fun j hjT ↦ ?_
    have hjT' : j < T.length := Finset.mem_range.mp hjT
    simp only [hiT', hjT', and_self, ↓reduceDIte, hn1, false_and, ↓reduceIte]

private lemma diagramFromThresholds_telescoping (T : List ℝ≥0) (f : ℝ≥0 → ℝ≥0 → ℕ)
    (hT : ∀ {i j : ℕ} (hi : i < T.length) (hj : j < T.length), i ≤ j → T[i] ≤ T[j])
    (hmonoL : ∀ {r₁ r₂ s}, r₁ ≤ r₂ → f r₁ s ≤ f r₂ s)
    (hmonoR : ∀ {r s₁ s₂}, s₁ ≤ s₂ → f r s₂ ≤ f r s₁)
    (hsubmod : ∀ {r₁ r₂ s₁ s₂}, r₁ ≤ r₂ → s₁ ≤ s₂ →
      f r₂ s₂ - f r₁ s₂ ≤ f r₂ s₁ - f r₁ s₁)
    {p q a b : ℕ} (hpq : p ≤ q) (hqa : q ≤ a + 1) (hab : a ≤ b) (hb : b < T.length) :
    ∑ i ∈ Finset.Ico p q, ∑ j ∈ Finset.Ico (a + 1) (b + 1), diagMult T f i j =
      (bettiGrid T f q a - bettiGrid T f p a) - (bettiGrid T f q b - bettiGrid T f p b) := by
  have hB_mono : ∀ i₁ i₂ j, i₁ ≤ i₂ → i₂ ≤ T.length → j < T.length →
      bettiGrid T f i₁ j ≤ bettiGrid T f i₂ j := by
    intro i₁ i₂ j hle hi₂ hj
    rcases eq_or_ne i₁ 0 with rfl | hi₁0
    · simp [bettiGrid]
    · have hi₂0 : i₂ ≠ 0 := by omega
      have h1 : i₁ - 1 < T.length := by omega
      have h2 : i₂ - 1 < T.length := by omega
      simp only [bettiGrid, hi₁0, hi₂0, h1, h2, hj, and_self, ↓reduceDIte]
      exact hmonoL (hT h1 h2 (by omega))
  have hD_anti : ∀ i j₁ j₂, i < T.length → j₁ ≤ j₂ → j₂ < T.length →
      diffGrid T f i j₂ ≤ diffGrid T f i j₁ := by
    intro i j₁ j₂ hi hj hj₂
    have hj₁ : j₁ < T.length := by omega
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [diffGrid, bettiGrid, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, hi, hj₁, hj₂, and_self, Nat.sub_zero]
      exact hmonoR (hT hj₁ hj₂ hj)
    · have hi' : i - 1 < T.length := by omega
      simp only [diffGrid, bettiGrid, Nat.add_eq_zero_iff, one_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel, hi, hi0, hi', hj₁, hj₂, and_self]
      exact hsubmod (hT hi' hi (by omega)) (hT hj₁ hj₂ hj)
  have houter :
      ∑ i ∈ Finset.Ico p q, (diffGrid T f i a - diffGrid T f i b) =
        (bettiGrid T f q a - bettiGrid T f p a) - (bettiGrid T f q b - bettiGrid T f p b) := by
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ m hpm ih =>
      have hmT : m < T.length := by omega
      have haT : a < T.length := by omega
      rw [Finset.sum_Ico_succ_top hpm, ih (by omega)]
      have hDa : diffGrid T f m a = bettiGrid T f (m + 1) a - bettiGrid T f m a := rfl
      have hDb : diffGrid T f m b = bettiGrid T f (m + 1) b - bettiGrid T f m b := rfl
      have h1 := hB_mono p m a hpm hmT.le haT
      have h2 := hB_mono m (m + 1) a (Nat.le_succ m) (by omega) haT
      have h3 := hB_mono p m b hpm hmT.le hb
      have h4 := hB_mono m (m + 1) b (Nat.le_succ m) (by omega) hb
      have h5 := hD_anti m a b hmT hab hb
      have h6 : bettiGrid T f m b - bettiGrid T f p b ≤
          bettiGrid T f m a - bettiGrid T f p a := by
        rcases eq_or_ne p 0 with rfl | hp0
        · rcases eq_or_ne m 0 with rfl | hm0
          · simp [bettiGrid]
          · have hm' : m - 1 < T.length := by omega
            simp only [bettiGrid, ↓reduceDIte, hm0, hm', haT, hb, and_self, Nat.sub_zero]
            exact hmonoR (hT haT hb hab)
        · have hp' : p - 1 < T.length := by omega
          have hm0 : m ≠ 0 := by omega
          have hm' : m - 1 < T.length := by omega
          simp only [bettiGrid, hp0, hm0, hp', hm', haT, hb, and_self, ↓reduceDIte]
          exact hsubmod (hT hp' hm' (by omega)) (hT haT hb hab)
      rw [hDa, hDb] at h5 ⊢
      omega
  have hinner : ∀ i, i < q →
      ∑ j ∈ Finset.Ico (a + 1) (b + 1), diagMult T f i j =
        diffGrid T f i a - diffGrid T f i b := by
    intro i hiq
    have hiT : i < T.length := by omega
    clear houter
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m ham ih =>
      have hmT : m < T.length := by omega
      rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ m + 1), ih hmT]
      have hlt : i < m + 1 := by omega
      have hdiag : diagMult T f i (m + 1) = diffGrid T f i m - diffGrid T f i (m + 1) := by
        simp [diagMult, hlt]
      rw [hdiag]
      have h1 := hD_anti i m (m + 1) hiT (Nat.le_succ m) hb
      have h2 := hD_anti i a m hiT ham hmT
      omega
  rw [Finset.sum_congr rfl fun i hi ↦ hinner i (Finset.mem_Ico.mp hi).2, houter]

/-- The **canonical finite $k$-cluster persistence diagram** of `(G, W)`, defined via Möbius
inversion of $\beta_0^{r, s}(G^{(k)})$ over the sorted candidate threshold grid (requiring no
uniqueness of edge weights). -/
noncomputable def kClusterDiagram (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    Multiset (ℝ≥0 × ℝ≥0) :=
  diagramFromThresholds (thresholdList G W)
    (fun r s ↦ (kClusterActiveComponents G W k r s).ncard)

private lemma mem_kClusterDiagram_iff (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (p : ℝ≥0 × ℝ≥0) :
    p ∈ kClusterDiagram G W k ↔
      ∃ (i j : ℕ) (hi : i < (thresholdList G W).length) (hj : j < (thresholdList G W).length),
        i < j ∧
        0 < diagMult (thresholdList G W)
          (fun r s ↦ (kClusterActiveComponents G W k r s).ncard) i j ∧
        p = ((thresholdList G W)[i], (thresholdList G W)[j]) := by
  unfold kClusterDiagram diagramFromThresholds
  rw [mem_finset_sum]
  simp only [Finset.mem_range, mem_finset_sum]
  constructor
  · rintro ⟨i, hi, j, hj, hp⟩
    simp only [hi, hj, and_self, ↓reduceDIte, Multiset.mem_replicate] at hp
    have hij : i < j := by
      by_contra h
      simp [diagMult, h] at hp
    exact ⟨i, j, hi, hj, hij, Nat.pos_of_ne_zero hp.1, hp.2⟩
  · rintro ⟨i, j, hi, hj, _, hpos, hp⟩
    refine ⟨i, hi, j, hj, ?_⟩
    simp only [hi, hj, and_self, ↓reduceDIte, Multiset.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, hp⟩

/-- Every point `(b, d)` in `kClusterDiagram G W k` lies strictly above the diagonal (`b < d`). -/
theorem lt_of_mem_kClusterDiagram {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ kClusterDiagram G W k) : p.1 < p.2 := by
  obtain ⟨i, j, hi, hj, hij, _, rfl⟩ := (mem_kClusterDiagram_iff G W k p).mp hp
  exact thresholdList_strictMono G W hi hj hij

/-- Every birth time in `kClusterDiagram G W k` is either `0` or an edge weight of `G`. -/
theorem fst_mem_thresholds_of_mem_kClusterDiagram {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ kClusterDiagram G W k) :
    p.1 = 0 ∨ ∃ u v : V, G.Adj u v ∧ W s(u, v) = p.1 := by
  obtain ⟨i, _, hi, _, _, _, rfl⟩ := (mem_kClusterDiagram_iff G W k p).mp hp
  have hmem : (thresholdList G W)[i] ∈ thresholdFinset G W := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    exact List.getElem_mem hi
  classical
  simp only [thresholdFinset, Finset.mem_insert, Finset.mem_image, mem_edgeFinset] at hmem
  rcases hmem with h0 | ⟨e, he, hWe⟩
  · exact Or.inl h0
  · induction e using Sym2.ind with
    | _ u v => exact Or.inr ⟨u, v, he, hWe⟩

/-- Every death time in `kClusterDiagram G W k` is an edge weight of `G`. -/
theorem snd_mem_weights_of_mem_kClusterDiagram {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ kClusterDiagram G W k) :
    ∃ u v : V, G.Adj u v ∧ W s(u, v) = p.2 := by
  have hpos : 0 < p.2 := lt_of_le_of_lt bot_le (lt_of_mem_kClusterDiagram hp)
  obtain ⟨_, j, _, hj, _, _, rfl⟩ := (mem_kClusterDiagram_iff G W k p).mp hp
  have hmem : (thresholdList G W)[j] ∈ thresholdFinset G W := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    exact List.getElem_mem hj
  classical
  simp only [thresholdFinset, Finset.mem_insert, Finset.mem_image, mem_edgeFinset] at hmem
  rcases hmem with h0 | ⟨e, he, hWe⟩
  · exact absurd h0 (ne_of_gt hpos)
  · induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, he, hWe⟩

/-- For $k = 1$, every point in the persistence diagram has birth time `0` (`main.tex:120`). -/
theorem fst_eq_zero_of_mem_kClusterDiagram_one {G : SimpleGraph V} {W : Sym2 V → ℝ≥0}
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ kClusterDiagram G W 1) : p.1 = 0 := by
  obtain ⟨i, j, hi, hj, hij, hpos, rfl⟩ := (mem_kClusterDiagram_iff G W 1 p).mp hp
  rcases eq_or_ne i 0 with rfl | hi0
  · exact thresholdList_getElem_zero G W
  · exfalso
    have hactive : ∀ r s : ℝ≥0, kClusterActiveComponents G W 1 r s = Set.univ := by
      intro r s
      ext C
      simp only [mem_kClusterActiveComponents_iff, Set.mem_univ, iff_true]
      exact C.ind fun v ↦ ⟨v, rfl, one_le_clusterSize G W r v⟩
    have hi' : i - 1 < (thresholdList G W).length := by omega
    have hj' : j - 1 < (thresholdList G W).length := by omega
    have hdiff0 : ∀ m, m < (thresholdList G W).length →
        diffGrid (thresholdList G W) (fun r s ↦ (kClusterActiveComponents G W 1 r s).ncard)
          i m = 0 := by
      intro m hm
      simp [diffGrid, bettiGrid, hi0, hi, hi', hm, hactive]
    simp only [diagMult, hij, ↓reduceIte, hdiff0 (j - 1) hj', Nat.zero_sub] at hpos
    exact Nat.lt_irrefl 0 hpos

private lemma ncard_activeComponents_thresholdIndex (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (k : ℕ) (r s : ℝ≥0) :
    (kClusterActiveComponents G W k
      ((thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r))
      ((thresholdList G W)[thresholdIndex G W s]'(thresholdIndex_lt G W s))).ncard =
      (kClusterActiveComponents G W k r s).ncard := by
  have hsz : ∀ v : V,
      clusterSize G W ((thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r)) v =
        clusterSize G W r v := by
    intro v
    rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, standardSublevel_thresholdIndex]
  have h1 : kClusterActiveComponents G W k
      ((thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r))
      ((thresholdList G W)[thresholdIndex G W s]'(thresholdIndex_lt G W s)) =
      {C | ∃ v : V,
        SimpleGraph.connectedComponentMk
          (standardSublevel G W
            ((thresholdList G W)[thresholdIndex G W s]'(thresholdIndex_lt G W s))) v = C ∧
        k ≤ clusterSize G W
          ((thresholdList G W)[thresholdIndex G W r]'(thresholdIndex_lt G W r)) v} :=
    Set.ext fun _ ↦ mem_kClusterActiveComponents_iff
  have h2 : kClusterActiveComponents G W k r s =
      {C | ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧
        k ≤ clusterSize G W r v} := Set.ext fun _ ↦ mem_kClusterActiveComponents_iff
  rw [h1, h2]
  exact ncard_activeComponents_congr_graph (standardSublevel_thresholdIndex G W s)
    fun v ↦ by rw [hsz v]

/-- **Fundamental Rectangle Identity (in `ℕ`)**: for all $r_1 \le r_2 \le s_1 \le s_2$, the number
of bars in `kClusterDiagram G W k` lying in $(r_1, r_2] \times (s_1, s_2]$ equals the
inclusion-exclusion difference of persistent Betti numbers. -/
theorem card_kClusterDiagram_Ioc_Ioc (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hmid : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
    (kClusterDiagram G W k).countP (fun p ↦ r₁ < p.1 ∧ p.1 ≤ r₂ ∧ s₁ < p.2 ∧ p.2 ≤ s₂) =
      (kClusterPersistentBetti G W k r₂ s₁ hmid -
          kClusterPersistentBetti G W k r₁ s₁ (hr.trans hmid)) -
        (kClusterPersistentBetti G W k r₂ s₂ (hmid.trans hs) -
          kClusterPersistentBetti G W k r₁ s₂ ((hr.trans hmid).trans hs)) := by
  have hir₁ := thresholdIndex_lt G W r₁
  have hir₂ := thresholdIndex_lt G W r₂
  have his₁ := thresholdIndex_lt G W s₁
  have his₂ := thresholdIndex_lt G W s₂
  have hle1 := thresholdIndex_mono G W hr
  have hle2 := thresholdIndex_mono G W hmid
  have hle3 := thresholdIndex_mono G W hs
  rw [kClusterDiagram, diagramFromThresholds_countP]
  have hsum_congr :
      (∑ i ∈ Finset.range (thresholdList G W).length,
        ∑ j ∈ Finset.range (thresholdList G W).length,
          if h : i < (thresholdList G W).length ∧ j < (thresholdList G W).length then
            if r₁ < ((thresholdList G W)[i]'h.1, (thresholdList G W)[j]'h.2).1 ∧
                ((thresholdList G W)[i]'h.1, (thresholdList G W)[j]'h.2).1 ≤ r₂ ∧
                s₁ < ((thresholdList G W)[i]'h.1, (thresholdList G W)[j]'h.2).2 ∧
                ((thresholdList G W)[i]'h.1, (thresholdList G W)[j]'h.2).2 ≤ s₂ then
              diagMult (thresholdList G W)
                (fun r s ↦ (kClusterActiveComponents G W k r s).ncard) i j else 0
          else 0) =
      ∑ i ∈ Finset.range (thresholdList G W).length,
        ∑ j ∈ Finset.range (thresholdList G W).length,
          if h : i < (thresholdList G W).length ∧ j < (thresholdList G W).length then
            if (r₁ < (thresholdList G W)[i]'h.1 ∧ (thresholdList G W)[i]'h.1 ≤ r₂) ∧
                (s₁ < (thresholdList G W)[j]'h.2 ∧ (thresholdList G W)[j]'h.2 ≤ s₂) then
              diagMult (thresholdList G W)
                (fun r s ↦ (kClusterActiveComponents G W k r s).ncard) i j else 0
          else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have h : i < (thresholdList G W).length ∧ j < (thresholdList G W).length :=
      ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩
    simp only [h]
    exact if_congr and_assoc.symm rfl rfl
  have hbox := sum_range_box_eq_Ico
    (T := thresholdList G W)
    (g := diagMult (thresholdList G W) (fun r s ↦ (kClusterActiveComponents G W k r s).ncard))
    (fun x ↦ r₁ < x ∧ x ≤ r₂) (fun y ↦ s₁ < y ∧ y ≤ s₂)
    (p := thresholdIndex G W r₁ + 1) (q := thresholdIndex G W r₂ + 1)
    (a := thresholdIndex G W s₁ + 1) (b := thresholdIndex G W s₂ + 1)
    (by omega) (by omega)
    (fun i hi ↦ by
      rw [← not_le, thresholdList_le_iff_le_index G W r₁ hi,
        thresholdList_le_iff_le_index G W r₂ hi, Finset.mem_Ico]; omega)
    (fun j hj ↦ by
      rw [← not_le, thresholdList_le_iff_le_index G W s₁ hj,
        thresholdList_le_iff_le_index G W s₂ hj, Finset.mem_Ico]; omega)
  rw [hsum_congr, hbox]
  rw [diagramFromThresholds_telescoping (thresholdList G W)
    (fun r s ↦ (kClusterActiveComponents G W k r s).ncard)
    (fun hi hj h ↦ thresholdList_mono G W hi hj h)
    (fun h ↦ ncard_activeComponents_mono_left G W k h _)
    (fun h ↦ ncard_activeComponents_mono_right G W k _ h)
    (fun hr' hs' ↦ ncard_activeComponents_submodular G W k hr' hs')
    (by omega) (by omega) hle3 his₂]
  simp only [bettiGrid, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel, hir₁, hir₂, his₁, his₂, and_self,
    kClusterPersistentBetti_eq_ncard_activeComponents,
    ncard_activeComponents_thresholdIndex]

/-- **Fundamental Rectangle Identity (in `ℤ`)**: signed inclusion-exclusion count of bars in
$(r_1, r_2] \times (s_1, s_2]$. -/
theorem intCast_card_kClusterDiagram_Ioc_Ioc (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hmid : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
    ((kClusterDiagram G W k).countP
        (fun p ↦ r₁ < p.1 ∧ p.1 ≤ r₂ ∧ s₁ < p.2 ∧ p.2 ≤ s₂) : ℤ) =
      ((kClusterPersistentBetti G W k r₂ s₁ hmid : ℤ) -
          (kClusterPersistentBetti G W k r₁ s₁ (hr.trans hmid) : ℤ)) -
        ((kClusterPersistentBetti G W k r₂ s₂ (hmid.trans hs) : ℤ) -
          (kClusterPersistentBetti G W k r₁ s₂ ((hr.trans hmid).trans hs) : ℤ)) := by
  rw [card_kClusterDiagram_Ioc_Ioc G W k hr hmid hs]
  have h1 := kClusterPersistentBetti_mono_left G W k hr hmid
  have h2 := kClusterPersistentBetti_mono_left G W k hr (hmid.trans hs)
  have h3 := kClusterPersistentBetti_submodular G W k hr hmid hs
  omega

/-- **Fundamental Bar-Counting Identity**: for all `r ≤ s`, the number of finite bars in
`kClusterDiagram G W k` alive across `[r, s]` plus the number of infinite bars born by `r` equals
$\beta_0^{r, s}(G^{(k)})$. -/
theorem card_kClusterDiagram_Iic_Ioi_add_infiniteBars (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    (kClusterDiagram G W k).countP (fun p ↦ p.1 ≤ r ∧ s < p.2) +
      kClusterInfiniteBars G W k r = kClusterPersistentBetti G W k r s hrs := by
  have hTpos := thresholdList_length_pos G W
  have hir := thresholdIndex_lt G W r
  have his := thresholdIndex_lt G W s
  have hle := thresholdIndex_mono G W hrs
  have hlast : (thresholdList G W).length - 1 < (thresholdList G W).length := by omega
  have hinf : (kClusterActiveComponents G W k
      ((thresholdList G W)[thresholdIndex G W r]'hir)
      ((thresholdList G W)[(thresholdList G W).length - 1]'hlast)).ncard =
      kClusterInfiniteBars G W k r := by
    have hsz : ∀ v : V,
        clusterSize G W ((thresholdList G W)[thresholdIndex G W r]'hir) v =
          clusterSize G W r v := by
      intro v
      rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, standardSublevel_thresholdIndex]
    have h1 : kClusterActiveComponents G W k
        ((thresholdList G W)[thresholdIndex G W r]'hir)
        ((thresholdList G W)[(thresholdList G W).length - 1]'hlast) =
        {C | ∃ v : V,
          SimpleGraph.connectedComponentMk
            (standardSublevel G W
              ((thresholdList G W)[(thresholdList G W).length - 1]'hlast)) v = C ∧
          k ≤ clusterSize G W ((thresholdList G W)[thresholdIndex G W r]'hir) v} :=
      Set.ext fun _ ↦ mem_kClusterActiveComponents_iff
    rw [h1, kClusterInfiniteBars]
    exact ncard_activeComponents_congr_graph (standardSublevel_last G W) fun v ↦ by rw [hsz v]
  rw [kClusterDiagram, diagramFromThresholds_countP]
  dsimp only
  have hbox := sum_range_box_eq_Ico
    (T := thresholdList G W)
    (g := diagMult (thresholdList G W) (fun a b ↦ (kClusterActiveComponents G W k a b).ncard))
    (fun x ↦ x ≤ r) (fun y ↦ s < y)
    (p := 0) (q := thresholdIndex G W r + 1)
    (a := thresholdIndex G W s + 1) (b := (thresholdList G W).length - 1 + 1)
    (by omega) (by omega)
    (fun i hi ↦ by
      rw [thresholdList_le_iff_le_index G W r hi, Finset.mem_Ico]; omega)
    (fun j hj ↦ by
      rw [← not_le, thresholdList_le_iff_le_index G W s hj, Finset.mem_Ico]; omega)
  rw [hbox]
  rw [diagramFromThresholds_telescoping (thresholdList G W)
    (fun a b ↦ (kClusterActiveComponents G W k a b).ncard)
    (fun hi hj h ↦ thresholdList_mono G W hi hj h)
    (fun h ↦ ncard_activeComponents_mono_left G W k h _)
    (fun h ↦ ncard_activeComponents_mono_right G W k _ h)
    (fun hr' hs' ↦ ncard_activeComponents_submodular G W k hr' hs')
    (Nat.zero_le _) (by omega) (by omega) hlast]
  simp only [bettiGrid, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel, hir, his, hlast, and_self, Nat.sub_zero]
  have hinf_le := ncard_activeComponents_mono_right G W k
    ((thresholdList G W)[thresholdIndex G W r]'hir)
    (thresholdList_mono G W his hlast (by omega))
  rw [kClusterPersistentBetti_eq_ncard_activeComponents,
    ← ncard_activeComponents_thresholdIndex G W k r s, ← hinf]
  exact Nat.sub_add_cancel hinf_le

/-- Newly born components at threshold index `i`. -/
private noncomputable def newlyBornSet (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k i : ℕ)
    (hi : i < (thresholdList G W).length) :
    Set (standardSublevel G W (thresholdList G W)[i]).ConnectedComponent :=
  if h0 : i = 0 then
    kClusterActiveComponents G W k (thresholdList G W)[i] (thresholdList G W)[i]
  else
    kClusterActiveComponents G W k (thresholdList G W)[i] (thresholdList G W)[i] \
      kClusterActiveComponents G W k (thresholdList G W)[i - 1] (thresholdList G W)[i]

/-- Total cardinality bound on newly born components (`c * card ≤ |V|` for `c ≤ max k 1`). -/
private lemma mul_card_kClusterDiagram_le (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k c : ℕ)
    (hc : c ≤ max k 1) :
    c * (kClusterDiagram G W k).card ≤ Fintype.card V := by
  classical
  have hTpos := thresholdList_length_pos G W
  have hlast : (thresholdList G W).length - 1 < (thresholdList G W).length := by omega
  let f := fun a b ↦ (kClusterActiveComponents G W k a b).ncard
  have hcard_le_sum : (kClusterDiagram G W k).card ≤
      ∑ i ∈ Finset.range (thresholdList G W).length, diffGrid (thresholdList G W) f i i := by
    unfold kClusterDiagram diagramFromThresholds
    rw [card_finset_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiT : i < (thresholdList G W).length := Finset.mem_range.mp hi
    rw [card_finset_sum]
    have hsplit :
        ∑ j ∈ Finset.range (thresholdList G W).length,
          (if h : i < (thresholdList G W).length ∧ j < (thresholdList G W).length then
            Multiset.replicate (diagMult (thresholdList G W) f i j)
              ((thresholdList G W)[i]'h.1, (thresholdList G W)[j]'h.2) else 0).card =
        ∑ j ∈ Finset.Ico (i + 1) ((thresholdList G W).length - 1 + 1),
          diagMult (thresholdList G W) f i j := by
      have hlen : (thresholdList G W).length - 1 + 1 = (thresholdList G W).length := by omega
      rw [hlen, ← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjT : j < (thresholdList G W).length := (Finset.mem_Ico.mp hj).2
        simp [hiT, hjT]
      · intro j hjT hjnot
        have hjT' : j < (thresholdList G W).length := Finset.mem_range.mp hjT
        have hnlt : ¬ i < j := by
          simp only [Finset.mem_Ico, hjT', and_true, not_le] at hjnot; omega
        simp [hiT, hjT', diagMult, hnlt]
    rw [hsplit]
    have htele := diagramFromThresholds_telescoping (thresholdList G W) f
      (fun hi' hj' h ↦ thresholdList_mono G W hi' hj' h)
      (fun h ↦ ncard_activeComponents_mono_left G W k h _)
      (fun h ↦ ncard_activeComponents_mono_right G W k _ h)
      (fun hr' hs' ↦ ncard_activeComponents_submodular G W k hr' hs')
      (Nat.le_succ i) le_rfl (by omega : i ≤ (thresholdList G W).length - 1) hlast
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add] at htele
    rw [htele]
    exact Nat.sub_le _ _
  let α := Σ i : Fin (thresholdList G W).length,
    (standardSublevel G W (thresholdList G W)[i.1]).ConnectedComponent
  let S : Finset α := Finset.univ.filter fun x ↦ x.2 ∈ newlyBornSet G W k x.1.1 x.1.2
  have hS_card : S.card =
      ∑ i ∈ Finset.range (thresholdList G W).length, diffGrid (thresholdList G W) f i i := by
    have h1 : S.card = ∑ i : Fin (thresholdList G W).length,
        (newlyBornSet G W k i.1 i.2).ncard := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.card_filter]
      have hset : newlyBornSet G W k i.1 i.2 =
          ((Finset.univ.filter fun C ↦ C ∈ newlyBornSet G W k i.1 i.2 : Finset _) : Set _) := by
        ext C; simp
      rw [hset, Set.ncard_coe_finset]
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun i ↦ diffGrid (thresholdList G W) f i i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases i with ⟨iv, hiv⟩
    rcases eq_or_ne iv 0 with rfl | h0
    · simp only [newlyBornSet, ↓reduceDIte, diffGrid, bettiGrid, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel, hiv, and_self, Nat.sub_zero, f]
    · have hi' : iv - 1 < (thresholdList G W).length := by omega
      have hsub := activeComponents_mono_left G W k
        (thresholdList_mono G W hi' hiv (by omega)) (thresholdList G W)[iv]
      simp only [newlyBornSet, h0, ↓reduceDIte]
      rw [Set.ncard_sdiff hsub (Set.toFinite _)]
      simp only [diffGrid, bettiGrid, Nat.add_eq_zero_iff, one_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel, hiv, h0, hi', and_self, f]
  have hdisj : Set.PairwiseDisjoint (S : Set α) fun x ↦ x.2.supp.toFinset := by
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    refine Finset.disjoint_left.mpr fun v hvx hvy ↦ ?_
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hvx hvy
    by_cases hij : x.1 = y.1
    · rcases x with ⟨ix, Cx⟩
      rcases y with ⟨iy, Cy⟩
      dsimp only at hij hvx hvy
      subst hij
      exact hne (Sigma.ext rfl (heq_of_eq (hvx.symm.trans hvy)))
    · have hact : ∀ (a : Fin (thresholdList G W).length)
          (Ca : (standardSublevel G W (thresholdList G W)[a.1]).ConnectedComponent),
          Ca ∈ newlyBornSet G W k a.1 a.2 →
          (standardSublevel G W (thresholdList G W)[a.1]).connectedComponentMk v = Ca →
          k ≤ clusterSize G W (thresholdList G W)[a.1] v ∧
            (∀ h0 : a.1 ≠ 0, clusterSize G W (thresholdList G W)[a.1 - 1] v < k) := by
        intro a Ca hCa hvCa
        rcases a with ⟨av, hav⟩
        rcases eq_or_ne av 0 with rfl | h0
        · simp only [newlyBornSet, ↓reduceDIte] at hCa
          obtain ⟨w, hw, hkw⟩ := mem_kClusterActiveComponents_iff.mp hCa
          have hreach : (standardSublevel G W (thresholdList G W)[0]).Reachable w v :=
            ConnectedComponent.exact (hw.trans hvCa.symm)
          exact ⟨(clusterSize_eq_of_reachable hreach) ▸ hkw, fun hc ↦ absurd rfl hc⟩
        · simp only [newlyBornSet, h0, ↓reduceDIte, Set.mem_sdiff] at hCa
          obtain ⟨w, hw, hkw⟩ := mem_kClusterActiveComponents_iff.mp hCa.1
          have hreach : (standardSublevel G W (thresholdList G W)[av]).Reachable w v :=
            ConnectedComponent.exact (hw.trans hvCa.symm)
          refine ⟨(clusterSize_eq_of_reachable hreach) ▸ hkw, fun _ ↦ ?_⟩
          by_contra hge
          push Not at hge
          exact hCa.2 (mem_kClusterActiveComponents_iff.mpr ⟨v, hvCa, hge⟩)
      obtain ⟨hx_ge, hx_lt⟩ := hact x.1 x.2 hx.2 hvx
      obtain ⟨hy_ge, hy_lt⟩ := hact y.1 y.2 hy.2 hvy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hle := thresholdList_mono G W x.1.2 (by omega : y.1.1 - 1 < _) (by omega)
        have := hx_ge.trans (clusterSize_mono_time G W hle v)
        have := hy_lt (by omega)
        omega
      · have hle := thresholdList_mono G W y.1.2 (by omega : x.1.1 - 1 < _) (by omega)
        have := hy_ge.trans (clusterSize_mono_time G W hle v)
        have := hx_lt (by omega)
        omega
  have hc_le : ∀ x ∈ S, c ≤ x.2.supp.toFinset.card := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases x with ⟨⟨iv, hiv⟩, Cx⟩
    have hact : Cx ∈ kClusterActiveComponents G W k
        (thresholdList G W)[iv] (thresholdList G W)[iv] := by
      rcases eq_or_ne iv 0 with rfl | h0
      · have hx' := hx.2
        simp only [newlyBornSet, ↓reduceDIte] at hx'
        exact hx'
      · have hx' := hx.2
        simp only [newlyBornSet, h0, ↓reduceDIte, Set.mem_sdiff] at hx'
        exact hx'.1
    obtain ⟨v, hv, hkv⟩ := mem_kClusterActiveComponents_iff.mp hact
    have hsz : clusterSize G W (thresholdList G W)[iv] v = Cx.supp.toFinset.card := by
      rw [← hv, clusterSize_eq_ncard_supp, Set.ncard_eq_toFinset_card']
    have h1 : 1 ≤ Cx.supp.toFinset.card := hsz ▸ one_le_clusterSize G W _ v
    have hk : k ≤ Cx.supp.toFinset.card := hsz ▸ hkv
    exact hc.trans (max_le hk h1)
  calc
    c * (kClusterDiagram G W k).card
        ≤ c * ∑ i ∈ Finset.range (thresholdList G W).length,
            diffGrid (thresholdList G W) f i i := Nat.mul_le_mul_left c hcard_le_sum
    _ = c * S.card := by rw [hS_card]
    _ = ∑ _x ∈ S, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, x.2.supp.toFinset.card := Finset.sum_le_sum hc_le
    _ = (S.biUnion fun x ↦ x.2.supp.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-- **Total cardinality bound**: $k \cdot |\mathrm{Dgm}^{(k)}(G, W)| \le |V|$. -/
theorem card_kClusterDiagram_le (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    k * (kClusterDiagram G W k).card ≤ Fintype.card V :=
  mul_card_kClusterDiagram_le G W k k (le_max_left k 1)

/-- Linear total cardinality bound: $|\mathrm{Dgm}^{(k)}(G, W)| \le |V|$ for all `k : ℕ`. -/
theorem card_kClusterDiagram_le_card (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    (kClusterDiagram G W k).card ≤ Fintype.card V := by
  simpa using mul_card_kClusterDiagram_le G W k 1 (le_max_right k 1)

/-- **Graph-isomorphism invariance of `kClusterDiagram`**: isomorphic weighted graphs have
identical $k$-cluster persistence diagrams. -/
theorem kClusterDiagram_congr_equiv {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {W₁ : Sym2 V₁ → ℝ≥0} {G₂ : SimpleGraph V₂} {W₂ : Sym2 V₂ → ℝ≥0}
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hW : ∀ u v, G₁.Adj u v → W₁ s(u, v) = W₂ s(e u, e v)) (k : ℕ) :
    kClusterDiagram G₁ W₁ k = kClusterDiagram G₂ W₂ k := by
  have hTfin : thresholdFinset G₁ W₁ = thresholdFinset G₂ W₂ := by
    classical
    ext x
    simp only [thresholdFinset, Finset.mem_insert, Finset.mem_image, mem_edgeFinset]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · induction a using Sym2.ind with
        | _ u v => exact Or.inr ⟨s(e u, e v), (hG u v).mp ha, (hW u v ha).symm⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · induction a using Sym2.ind with
        | _ u v =>
          have hadj1 : G₁.Adj (e.symm u) (e.symm v) := by
            rw [hG]; simpa using ha
          refine Or.inr ⟨s(e.symm u, e.symm v), hadj1, ?_⟩
          rw [hW _ _ hadj1]
          simp
  have hT : thresholdList G₁ W₁ = thresholdList G₂ W₂ := by
    rw [thresholdList, thresholdList, hTfin]
  have hf : (fun r s ↦ (kClusterActiveComponents G₁ W₁ k r s).ncard) =
      (fun r s ↦ (kClusterActiveComponents G₂ W₂ k r s).ncard) := by
    funext r s
    exact ncard_activeComponents_congr_equiv e hG hW k r s
  rw [kClusterDiagram, kClusterDiagram, hT, hf]

/-- **Section 3 birth lower bound**: if $\mathcal{G}^*_r$ has no component of size $\ge k$, then
every bar $(b, d) \in \mathrm{Dgm}^{(k)}(G, W)$ satisfies $r < b$. -/
theorem lt_fst_of_mem_kClusterDiagram {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ} {r : ℝ≥0}
    (hsmall : ∀ v : V, clusterSize G W r v < k) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ kClusterDiagram G W k) : r < p.1 := by
  obtain ⟨i, j, hi, hj, hij, hpos, rfl⟩ := (mem_kClusterDiagram_iff G W k p).mp hp
  by_contra hle
  push Not at hle
  have hempty : kClusterActiveComponents G W k
      (thresholdList G W)[i] (thresholdList G W)[j - 1] = ∅ := by
    ext C
    simp only [mem_kClusterActiveComponents_iff, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and, not_le]
    intro v _
    exact (clusterSize_mono_time G W hle v).trans_lt (hsmall v)
  have hj' : j - 1 < (thresholdList G W).length := by omega
  have hB0 : bettiGrid (thresholdList G W)
      (fun a b ↦ (kClusterActiveComponents G W k a b).ncard) (i + 1) (j - 1) = 0 := by
    simp [bettiGrid, hi, hj', hempty]
  simp only [diagMult, hij, ↓reduceIte, diffGrid, hB0, Nat.zero_sub] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- For $k \ge 2$ on a graph with strictly positive edge weights, every bar in
`kClusterDiagram G W k` has strictly positive birth time $0 < b$. -/
theorem pos_fst_of_mem_kClusterDiagram {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    (hk : 2 ≤ k) (hW : ∀ u v : V, G.Adj u v → 0 < W s(u, v)) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ kClusterDiagram G W k) : 0 < p.1 := by
  refine lt_fst_of_mem_kClusterDiagram (fun v ↦ ?_) hp
  have hbot : standardSublevel G W 0 = ⊥ := by
    ext a b
    simp only [standardSublevel_adj, bot_adj, iff_false, not_and, not_le]
    exact hW a b
  have hsz : clusterSize G W 0 v = 1 := by
    rw [clusterSize_eq_ncard_supp, hbot]
    have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
      ext u
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rcases h with ⟨p⟩; cases p with | nil => rfl | cons h _ => exact h.elim,
        fun h ↦ h ▸ Reachable.refl u⟩
    rw [hsupp, Set.ncard_singleton]
  omega

/-- **Section 3 death upper bound**: if $\mathcal{G}^*_R$ is connected, then every finite bar
$(b, d) \in \mathrm{Dgm}^{(k)}(G, W)$ satisfies $d \le R$. -/
theorem snd_le_of_mem_kClusterDiagram_of_connected {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {R : ℝ≥0} (hconn : (standardSublevel G W R).Connected) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ kClusterDiagram G W k) : p.2 ≤ R := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨i, j, hi, hj, hij, hpos, rfl⟩ := (mem_kClusterDiagram_iff G W k p).mp hp
  by_contra hlt
  push Not at hlt
  have hidx_lt : thresholdIndex G W R < j := by
    by_contra hge
    push Not at hge
    exact absurd ((thresholdList_le_iff_le_index G W R hj).mpr hge) (not_le_of_gt hlt)
  have hj' : j - 1 < (thresholdList G W).length := by omega
  have hle_j' : (thresholdList G W)[thresholdIndex G W R]'(thresholdIndex_lt G W R) ≤
      (thresholdList G W)[j - 1] :=
    thresholdList_mono G W (thresholdIndex_lt G W R) hj' (by omega)
  have hle_step : (thresholdList G W)[j - 1] ≤ (thresholdList G W)[j] :=
    thresholdList_mono G W hj' hj (by omega)
  have hconn_j' : (standardSublevel G W (thresholdList G W)[j - 1]).Connected := by
    have hR : (standardSublevel G W
        ((thresholdList G W)[thresholdIndex G W R]'(thresholdIndex_lt G W R))).Connected := by
      rwa [standardSublevel_thresholdIndex]
    exact ⟨fun a b ↦ (hR.preconnected a b).mono (standardSublevel_mono G W hle_j')⟩
  have hconn_j : (standardSublevel G W (thresholdList G W)[j]).Connected :=
    ⟨fun a b ↦ (hconn_j'.preconnected a b).mono (standardSublevel_mono G W hle_step)⟩
  have hconst : ∀ r : ℝ≥0,
      (kClusterActiveComponents G W k r (thresholdList G W)[j - 1]).ncard =
        (kClusterActiveComponents G W k r (thresholdList G W)[j]).ncard := by
    intro r
    have : Subsingleton (standardSublevel G W (thresholdList G W)[j - 1]).ConnectedComponent :=
      hconn_j'.preconnected.subsingleton_connectedComponent
    let φ := ConnectedComponent.map (Hom.ofLE (standardSublevel_mono G W hle_step))
    have hinj : Function.Injective φ := fun _ _ _ ↦ Subsingleton.elim _ _
    rw [← image_activeComponents_ofLE G W k r hle_step, Set.ncard_image_of_injective _ hinj]
  have hBeq : ∀ m : ℕ,
      bettiGrid (thresholdList G W) (fun a b ↦ (kClusterActiveComponents G W k a b).ncard) m
          (j - 1) =
        bettiGrid (thresholdList G W) (fun a b ↦ (kClusterActiveComponents G W k a b).ncard) m
          j := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [bettiGrid]
    · by_cases hm : m - 1 < (thresholdList G W).length
      · simp only [bettiGrid, hm0, ↓reduceDIte, hm, hj', hj, and_self]
        exact hconst _
      · simp [bettiGrid, hm0, hm]
  simp only [diagMult, hij, ↓reduceIte, diffGrid, hBeq (i + 1), hBeq i, Nat.sub_self] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- **Existence of a long finite bar**: if `G` is connected and $\beta_0^{r, R}(G^{(k)}) \ge 2$,
then `kClusterDiagram G W k` contains a bar $(b, d)$ with $b \le r$ and $R < d$. -/
theorem exists_mem_kClusterDiagram_of_two_le_betti {G : SimpleGraph V} (hG : G.Connected)
    (W : Sym2 V → ℝ≥0) (k : ℕ) {r R : ℝ≥0} (hrR : r ≤ R)
    (hbetti : 2 ≤ kClusterPersistentBetti G W k r R hrR) :
    ∃ p ∈ kClusterDiagram G W k, p.1 ≤ r ∧ R < p.2 := by
  have hcnt := card_kClusterDiagram_Iic_Ioi_add_infiniteBars G W k hrR
  have hinf := kClusterInfiniteBars_le_one_of_connected hG W k r
  have hpos : 0 < (kClusterDiagram G W k).countP (fun p ↦ p.1 ≤ r ∧ R < p.2) := by omega
  exact Multiset.countP_pos.mp hpos

end KClusterDiagram

end Papers.arxiv_2310_00350
