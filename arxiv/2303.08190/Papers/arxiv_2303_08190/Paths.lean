module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Brewster, C. M. Mynhardt, L. E.
   Teshima, "The $i$-Graphs of Paths and Cycles", arXiv:2303.08190,
   https://arxiv.org/abs/2303.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08190.IndepDomNumbers

import Mathlib.Algebra.BigOperators.Fin

/-!
# The $i$-Graphs of Paths

Formalization of Section 2: the interval-gap bijection for $i$-sets of the
path $P_n$, small/large interval sizes, Lemma 2.2, the single-token
slide criterion, Theorem 2.3, and explicit $P_{10}$ / $\mathfrak{L}_3$
checks from Figures 1–3 of Brewster, Mynhardt, and Teshima, *The $i$-Graphs of Paths and Cycles*
(`arXiv:2303.08190`), proved under standard Lean axioms.

## Main declarations

- **Interval gaps & small/large intervals**: `pathGapMax`, `IsValidPathGapSeq`, `pathGaps`,
  `pathGapInterval`, `pathGapInterval_card`, `card_add_sum_pathGaps`, `IsSmallPathInterval`,
  `IsLargePathInterval`, `isSmallPathInterval_iff_not_isLarge`, `smallGapSet`,
  `indepDomSetPathEquivGapSeq`.
- **Lemma 2.2**: `card_indepDomSet_pathGraph_mod_zero`,
  `card_indepDomSet_pathGraph_mod_one`, `card_indepDomSet_pathGraph_mod_two`,
  `card_indepDomSet_pathGraph`.
- **Token slides & Theorem 2.3**: `iGraph_pathGraph_adj_iff_pathGaps`,
  `iGraph_pathGraph_adj_iff_smallGapSet`, `iGraph_pathGraph_mod_zero`, `iGraph_pathGraph_mod_one`,
  `iGraph_pathGraph_mod_two`, `iGraph_pathGraph_classification`.
- **Concrete $P_{10}$ checks (Figures 1–3)**: `p10SetA`, `p10SetB`, `p10SetC`,
  `p10SetA_frozen_five`, `p10SetA_adj_p10SetB`, `p10SetC_degree_four`.

## Formalization Notes

None for Section 2 (`lem:i:pathSize` and `thm:i:Pn` hold for all $n \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph Combinatorics.Grid

/-! ### 1. Interval Partition and Gap Bijection for $P_n$ -/

section PathIntervals

/-- Maximum allowed size of the `j`-th gap interval `X_j` for a path with `k = i(P_n)` tokens:
`1` at the two ends (`j = 0` or `j = k`) and `2` in the interior (`0 < j < k`). -/
def pathGapMax (k : ℕ) (j : Fin (k + 1)) : ℕ :=
  if j.val = 0 ∨ j.val = k then 1 else 2

lemma pathGapMax_def (k : ℕ) (j : Fin (k + 1)) :
    pathGapMax k j = if j.val = 0 ∨ j.val = k then 1 else 2 :=
  rfl

/-- Sum of `pathGapMax k j` over `j : Fin (k + 1)` is `2 * k` when `1 ≤ k`. -/
lemma sum_pathGapMax {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin (k + 1), pathGapMax k j = 2 * k := by
  rw [Fin.sum_univ_succ]
  have h0 : pathGapMax k 0 = 1 := by simp [pathGapMax_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.sum_univ_castSucc]
  have hmid : ∀ j : Fin m, pathGapMax (m + 1) j.castSucc.succ = 2 := fun j ↦ by
    have hj := j.isLt
    have hv : j.castSucc.succ.val = j.val + 1 := by simp [Fin.val_succ, Fin.val_castSucc]
    rw [pathGapMax_def, hv, ite_eq_right_iff]
    rintro (h0' | hm') <;> omega
  have hlast : pathGapMax (m + 1) (Fin.last m).succ = 1 := by simp [pathGapMax_def]
  rw [h0, Finset.sum_congr rfl (fun j _ ↦ hmid j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hlast]
  omega

/-- Predicate characterizing valid `(i(P_n) + 1)`-tuple interval sizes of an $i$-set of `P_n`. -/
def IsValidPathGapSeq (n : ℕ) (g : Fin ((n + 2) / 3 + 1) → ℕ) : Prop :=
  (∀ j : Fin ((n + 2) / 3 + 1),
    (if j.val = 0 ∨ j.val = (n + 2) / 3 then g j ≤ 1 else 1 ≤ g j ∧ g j ≤ 2)) ∧
    (n + 2) / 3 + ∑ j : Fin ((n + 2) / 3 + 1), g j = n

/-- Gap sequence `(x_1, ..., x_t)` of `X : IndepDomSet (pathGraph n)` (`t = i(P_n) + 1`). -/
def pathGaps {n : ℕ} (X : IndepDomSet (pathGraph n))
    (j : Fin ((n + 2) / 3 + 1)) : ℕ :=
  let L := sortedVals X.carrier
  let k := (n + 2) / 3
  if j.val = 0 then L.getD 0 0
  else if j.val = k then n - 1 - L.getD (k - 1) 0
  else L.getD j.val 0 - L.getD (j.val - 1) 0 - 1

/-- The `j`-th non-$i$-set interval `X_j ⊆ V(P_n) \ X` determined by `X`. -/
def pathGapInterval {n : ℕ} (X : IndepDomSet (pathGraph n))
    (j : Fin ((n + 2) / 3 + 1)) : Finset (Fin n) :=
  let L := sortedVals X.carrier
  let k := (n + 2) / 3
  Finset.univ.filter fun v : Fin n ↦
    if j.val = 0 then v.val < L.getD 0 0
    else if j.val = k then L.getD (k - 1) 0 < v.val
    else L.getD (j.val - 1) 0 < v.val ∧ v.val < L.getD j.val 0

/-- An interval `X_j` is *small* when its size equals `pathGapMax _ j - 1`. -/
def IsSmallPathInterval {n : ℕ} (X : IndepDomSet (pathGraph n))
    (j : Fin ((n + 2) / 3 + 1)) : Prop :=
  pathGaps X j = pathGapMax ((n + 2) / 3) j - 1

/-- An interval `X_j` is *large* when its size equals `pathGapMax _ j`. -/
def IsLargePathInterval {n : ℕ} (X : IndepDomSet (pathGraph n))
    (j : Fin ((n + 2) / 3 + 1)) : Prop :=
  pathGaps X j = pathGapMax ((n + 2) / 3) j

instance instDecidablePredIsSmallPathInterval {n : ℕ} (X : IndepDomSet (pathGraph n)) :
    DecidablePred (IsSmallPathInterval X) :=
  fun j ↦ inferInstanceAs (Decidable (pathGaps X j = pathGapMax ((n + 2) / 3) j - 1))

/-- Finset of indices `j` whose gap interval `X_j` is small. -/
def smallGapSet {n : ℕ} (X : IndepDomSet (pathGraph n)) : Finset (Fin ((n + 2) / 3 + 1)) :=
  Finset.univ.filter fun j ↦ IsSmallPathInterval X j

@[simp]
lemma mem_smallGapSet {n : ℕ} {X : IndepDomSet (pathGraph n)} {j : Fin ((n + 2) / 3 + 1)} :
    j ∈ smallGapSet X ↔ IsSmallPathInterval X j := by
  simp [smallGapSet]

private lemma sortedVals_indepDomSet_pathGraph_length {n : ℕ}
    (X : IndepDomSet (pathGraph n)) :
    (sortedVals X.carrier).length = (n + 2) / 3 := by
  rw [sortedVals_length, X.card_eq, indepDominationNumber_pathGraph]

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma getD_sortedVals_eq {n : ℕ} (X : IndepDomSet (pathGraph n)) {i : ℕ}
    (hi : i < (sortedVals X.carrier).length) :
    (sortedVals X.carrier).getD i 0 = (sortedVals X.carrier)[i] :=
  list_getD_eq_getElem _ _ _ hi

private lemma sum_fin_le_zero {k : ℕ} (g : Fin (k + 1) → ℕ) :
    (∑ r : Fin (k + 1), if r.val ≤ 0 then g r else 0) = g 0 := by
  have hite : ∀ r : Fin (k + 1),
      (if r.val ≤ 0 then g r else 0) = if r = 0 then g r else 0 := fun r ↦ by
    by_cases hr : r = 0
    · subst hr; simp
    · have hne : ¬ r.val ≤ 0 := fun h ↦ hr (Fin.ext (Nat.le_zero.mp h))
      simp [hr, hne]
  rw [Finset.sum_congr rfl fun r _ ↦ hite r, Finset.sum_ite_eq']
  simp

private lemma partial_sum_fin_add_one {k : ℕ} (g : Fin (k + 1) → ℕ) (m : ℕ) (hm : m + 1 ≤ k) :
    (∑ r : Fin (k + 1), if r.val ≤ m + 1 then g r else 0) =
      (∑ r : Fin (k + 1), if r.val ≤ m then g r else 0) + g ⟨m + 1, by omega⟩ := by
  have hdecomp : ∀ r : Fin (k + 1),
      (if r.val ≤ m + 1 then g r else 0) =
        (if r.val ≤ m then g r else 0) +
          (if r = ⟨m + 1, by omega⟩ then g r else 0) := fun r ↦ by
    by_cases h1 : r.val = m + 1
    · have hr : r = ⟨m + 1, by omega⟩ := Fin.ext h1; rw [hr]; simp
    · have hr : r ≠ ⟨m + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      by_cases h2 : r.val ≤ m
      · simp [show r.val ≤ m + 1 by omega, h2, hr]
      · simp [show ¬ (r.val ≤ m + 1) by omega, h2, hr]
  rw [Finset.sum_congr rfl fun r _ ↦ hdecomp r, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma sum_le_fin_last {k : ℕ} (g : Fin (k + 1) → ℕ) (hk : 1 ≤ k) :
    (∑ r : Fin (k + 1), if r.val ≤ k - 1 then g r else 0) + g ⟨k, by omega⟩ =
      ∑ r : Fin (k + 1), g r := by
  have hdecomp : ∀ r : Fin (k + 1),
      (if r.val ≤ k - 1 then g r else 0) + (if r = ⟨k, by omega⟩ then g r else 0) = g r := by
    intro r; have hr := r.isLt
    by_cases h1 : r.val = k
    · have heq : r = ⟨k, by omega⟩ := Fin.ext h1
      rw [heq]; simp [show ¬ (k ≤ k - 1) by omega]
    · simp [show r.val ≤ k - 1 by omega,
        show r ≠ ⟨k, by omega⟩ from fun h ↦ h1 (congrArg Fin.val h)]
  have hlast : (∑ r : Fin (k + 1), if r = ⟨k, by omega⟩ then g r else 0) = g ⟨k, by omega⟩ := by
    rw [Finset.sum_ite_eq']; simp
  rw [← hlast, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ hdecomp r

private lemma sortedVals_getElem_eq_partial_sum {n : ℕ} (_hn : 1 ≤ n)
    (X : IndepDomSet (pathGraph n)) :
    ∀ m : ℕ, (hm : m < (n + 2) / 3) →
      (sortedVals X.carrier)[m]'(by rw [sortedVals_indepDomSet_pathGraph_length]; exact hm) =
        m + ∑ r : Fin ((n + 2) / 3 + 1), if r.val ≤ m then pathGaps X r else 0 := by
  have hlen := sortedVals_indepDomSet_pathGraph_length X
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : pathGaps X 0 = (sortedVals X.carrier).getD 0 0 := by simp [pathGaps]
    have hget : (sortedVals X.carrier).getD 0 0 =
        (sortedVals X.carrier)[0]'(by omega) := getD_sortedVals_eq X (by omega)
    rw [sum_fin_le_zero (pathGaps X), zero_add, h0, hget]
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hps := partial_sum_fin_add_one (pathGaps X) m (by omega)
    have hgap : pathGaps X ⟨m + 1, by omega⟩ =
        (sortedVals X.carrier)[m + 1]'(by omega) - (sortedVals X.carrier)[m]'(by omega) - 1 := by
      simp only [pathGaps, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show m + 1 ≠ (n + 2) / 3 by omega, Nat.add_sub_cancel]
      rw [getD_sortedVals_eq X (by omega), getD_sortedVals_eq X (by omega)]
    have hinc :=
      sortedVals_strictlyIncreasing X.carrier (by omega) (by omega) (Nat.lt_add_one m)
    rw [hps]; omega

/-- Every `X : IndepDomSet (pathGraph n)` (`1 ≤ n`) yields a valid gap sequence `pathGaps X`. -/
theorem pathGaps_isValid {n : ℕ} (hn : 1 ≤ n) (X : IndepDomSet (pathGraph n)) :
    IsValidPathGapSeq n (pathGaps X) := by
  obtain ⟨hpos, hfirst, hlast, hstep⟩ :=
    (isIndepDominatingSet_pathGraph_iff_sortedVals hn X.carrier).mp X.isIndepDominating
  have hlen := sortedVals_indepDomSet_pathGraph_length X
  let k := (n + 2) / 3
  have hk_pos : 1 ≤ k := by omega
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj0 : j.val = 0
    · simp only [hj0, true_or, ↓reduceIte, pathGaps]
      rw [getD_sortedVals_eq X (by omega)]; exact hfirst
    · by_cases hjk : j.val = k
      · have hjk' : j.val = (n + 2) / 3 := hjk
        have hkne : (n + 2) / 3 ≠ 0 := by omega
        simp only [hjk', hkne, or_true, ↓reduceIte, pathGaps]
        rw [getD_sortedVals_eq X (by omega)]
        have hlt := sortedVals_lt X.carrier
          (List.getElem_mem (l := sortedVals X.carrier) (n := k - 1) (by omega))
        have hlast' : n - 2 ≤ (sortedVals X.carrier)[(n + 2) / 3 - 1]'(by omega) := by
          simp only [hlen] at hlast; exact hlast
        dsimp only [k] at hlt
        omega
      · have hj_lt : j.val < k := by have := j.isLt; omega
        have hjk' : j.val ≠ (n + 2) / 3 := hjk
        simp only [hj0, hjk', or_self, ↓reduceIte, pathGaps]
        rw [getD_sortedVals_eq X (by omega), getD_sortedVals_eq X (by omega)]
        have hs := hstep (j.val - 1) (by omega)
        simp only [show j.val - 1 + 1 = j.val by omega] at hs; omega
  · have hlast_eq := sortedVals_getElem_eq_partial_sum hn X (k - 1) (by omega)
    have hgap_k : pathGaps X ⟨k, by omega⟩ =
        n - 1 - (sortedVals X.carrier)[k - 1]'(by omega) := by
      simp only [pathGaps, k, show (n + 2) / 3 ≠ 0 by omega, ↓reduceIte]
      rw [getD_sortedVals_eq X (by omega)]
    have hlt_last := sortedVals_lt X.carrier
      (List.getElem_mem (l := sortedVals X.carrier) (n := k - 1) (by omega))
    have hlast' : n - 2 ≤ (sortedVals X.carrier)[k - 1]'(by omega) := by
      simp only [hlen] at hlast; exact hlast
    have htot := sum_le_fin_last (pathGaps X) hk_pos
    dsimp only [k] at hlast_eq hgap_k htot hlt_last hlast'
    omega

/-- Basic sum identity: `|X| + ∑ j, |X_j| = n` for `X : IndepDomSet (pathGraph n)` (`1 ≤ n`). -/
theorem card_add_sum_pathGaps {n : ℕ} (hn : 1 ≤ n) (X : IndepDomSet (pathGraph n)) :
    X.carrier.card + ∑ j : Fin ((n + 2) / 3 + 1), pathGaps X j = n := by
  rw [X.card_eq, indepDominationNumber_pathGraph]; exact (pathGaps_isValid hn X).2

/-- The cardinality of `pathGapInterval X j` equals `pathGaps X j` for `1 ≤ n`. -/
theorem pathGapInterval_card {n : ℕ} (hn : 1 ≤ n) (X : IndepDomSet (pathGraph n))
    (j : Fin ((n + 2) / 3 + 1)) :
    (pathGapInterval X j).card = pathGaps X j := by
  have hlen := sortedVals_indepDomSet_pathGraph_length X
  let k := (n + 2) / 3
  have hk_pos : 1 ≤ k := by omega
  by_cases hj0 : j.val = 0
  · have hlt0 := sortedVals_lt X.carrier
      (List.getElem_mem (l := sortedVals X.carrier) (n := 0) (by omega))
    have hget0 := getD_sortedVals_eq X (by omega : 0 < (sortedVals X.carrier).length)
    have heq : pathGapInterval X j =
        (Finset.range ((sortedVals X.carrier)[0]'(by omega))).attach.image
          fun a ↦ ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ := by
      ext v
      simp only [pathGapInterval, hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, hget0]
      exact ⟨fun hv ↦ ⟨v.val, hv, Fin.ext rfl⟩, fun ⟨a, ha, hv⟩ ↦ by subst hv; exact ha⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
    simp only [pathGaps, hj0, ↓reduceIte, hget0]
  · by_cases hjk : j.val = k
    · have hjk' : j.val = (n + 2) / 3 := hjk
      have hkne : (n + 2) / 3 ≠ 0 := by omega
      have hgetk := getD_sortedVals_eq X
        (by omega : (n + 2) / 3 - 1 < (sortedVals X.carrier).length)
      set a := (sortedVals X.carrier)[(n + 2) / 3 - 1]'(by omega)
      have heq : pathGapInterval X j =
          (Finset.Ioo a n).attach.image
            fun x ↦ ⟨x.1, by have := Finset.mem_Ioo.mp x.2; exact this.2⟩ := by
        ext v
        simp only [pathGapInterval, hjk', hkne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ioo, hgetk]
        exact ⟨fun hv ↦ ⟨v.val, ⟨hv, v.isLt⟩, Fin.ext rfl⟩,
          fun ⟨x, ⟨hax, _⟩, hv⟩ ↦ by subst hv; exact hax⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ioo]
      simp only [pathGaps, hjk', hkne, ↓reduceIte, hgetk]; omega
    · have hj_lt : j.val < k := by have := j.isLt; omega
      have hjk' : j.val ≠ (n + 2) / 3 := hjk
      have hlt_j := sortedVals_lt X.carrier
        (List.getElem_mem (l := sortedVals X.carrier) (n := j.val) (by omega))
      have hget_prev := getD_sortedVals_eq X
        (by omega : j.val - 1 < (sortedVals X.carrier).length)
      have hget_cur := getD_sortedVals_eq X (by omega : j.val < (sortedVals X.carrier).length)
      set a := (sortedVals X.carrier)[j.val - 1]'(by omega)
      set b := (sortedVals X.carrier)[j.val]'(by omega)
      have heq : pathGapInterval X j =
          (Finset.Ioo a b).attach.image
            fun x ↦ ⟨x.1, by have := Finset.mem_Ioo.mp x.2; omega⟩ := by
        ext v
        simp only [pathGapInterval, hj0, hjk', ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ioo,
          hget_prev, hget_cur]
        exact ⟨fun hv ↦ ⟨v.val, hv, Fin.ext rfl⟩, fun ⟨x, hx, hv⟩ ↦ by subst hv; exact hx⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ioo]
      simp only [pathGaps, hj0, hjk', ↓reduceIte, hget_prev, hget_cur]

/-- Every interval `X_j` of `X : IndepDomSet (pathGraph n)` (`1 ≤ n`) is either small or large,
and never both. -/
theorem isSmallPathInterval_iff_not_isLarge {n : ℕ} (hn : 1 ≤ n)
    (X : IndepDomSet (pathGraph n)) (j : Fin ((n + 2) / 3 + 1)) :
    IsSmallPathInterval X j ↔ ¬ IsLargePathInterval X j := by
  have hval := (pathGaps_isValid hn X).1 j
  dsimp only [IsSmallPathInterval, IsLargePathInterval, pathGapMax] at *
  split_ifs at hval ⊢ <;> omega

/-- Every `pathGaps X j` is determined by whether `j ∈ smallGapSet X`. -/
lemma pathGaps_eq_sub_smallGapSet {n : ℕ} (hn : 1 ≤ n) (X : IndepDomSet (pathGraph n))
    (j : Fin ((n + 2) / 3 + 1)) :
    pathGaps X j = pathGapMax ((n + 2) / 3) j - (if j ∈ smallGapSet X then 1 else 0) := by
  by_cases hj : j ∈ smallGapSet X
  · simp only [hj, ↓reduceIte]; exact mem_smallGapSet.mp hj
  · simp only [hj, ↓reduceIte, Nat.sub_zero]
    exact (isSmallPathInterval_iff_not_isLarge hn X j).not_left.mp
      (fun hs ↦ hj (mem_smallGapSet.mpr hs))

/-- Vertex-index list reconstructed from a gap sequence `g : Fin (k + 1) → ℕ`. -/
def pathPositionsList (k : ℕ) (g : Fin (k + 1) → ℕ) : List ℕ :=
  (List.finRange k).map fun m ↦
    m.val + ∑ r : Fin (k + 1), if r.val ≤ m.val then g r else 0

private lemma pathPositionsList_getElem {k : ℕ} (g : Fin (k + 1) → ℕ) {i : ℕ}
    (hi : i < (pathPositionsList k g).length) :
    (pathPositionsList k g)[i] =
      i + ∑ r : Fin (k + 1), if r.val ≤ i then g r else 0 := by
  simp [pathPositionsList]

/-- Every entry of `pathPositionsList ((n + 2) / 3) g` is strictly less than `n` when `g` is
valid. -/
lemma pathPositionsList_lt {n : ℕ} (hn : 1 ≤ n)
    {g : Fin ((n + 2) / 3 + 1) → ℕ} (hg : IsValidPathGapSeq n g) :
    ∀ x ∈ pathPositionsList ((n + 2) / 3) g, x < n := by
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  have hm := m.isLt
  have hk_pos : 1 ≤ (n + 2) / 3 := by omega
  have hsub : (∑ r : Fin ((n + 2) / 3 + 1), if r.val ≤ m.val then g r else 0) ≤
      ∑ r : Fin ((n + 2) / 3 + 1), g r :=
    Finset.sum_le_sum fun r _ ↦ by split_ifs <;> omega
  have hsum := hg.2
  omega

/-- Reconstruct `IndepDomSet (pathGraph n)` from a valid gap sequence `g`. -/
def indepDomSetOfPathGaps {n : ℕ} (hn : 1 ≤ n)
    (g : Fin ((n + 2) / 3 + 1) → ℕ) (hg : IsValidPathGapSeq n g) :
    IndepDomSet (pathGraph n) :=
  let k := (n + 2) / 3
  let L := pathPositionsList k g
  have hL : ∀ x ∈ L, x < n := pathPositionsList_lt hn hg
  have hk_pos : 1 ≤ k := by omega
  have hlen : L.length = k := by simp [L, pathPositionsList]
  have hlen' : (pathPositionsList ((n + 2) / 3) g).length = (n + 2) / 3 := hlen
  have hinc : ∀ i (hi : i + 1 < L.length), L[i] < L[i + 1] := fun i hi ↦ by
    dsimp only [L, k] at hi ⊢
    rw [pathPositionsList_getElem g (by omega), pathPositionsList_getElem g hi,
      partial_sum_fin_add_one g i (by omega)]
    have hg1 := hg.1 ⟨i + 1, by omega⟩
    have h0k : ¬ (i + 1 = 0 ∨ i + 1 = (n + 2) / 3) := by omega
    simp only [h0k, ↓reduceIte] at hg1
    omega
  have hsorted : sortedVals (finsetOfSortedVals L hL) = L :=
    sortedVals_finsetOfSortedVals_of_succ_lt hL hinc
  have hdom : (pathGraph n).IsIndepDominatingSet ((finsetOfSortedVals L hL : Finset (Fin n)) :
      Set (Fin n)) := by
    rw [isIndepDominatingSet_pathGraph_iff_sortedVals hn]
    simp only [hsorted]
    have hposL : 0 < L.length := by omega
    refine ⟨hposL, ?_, ?_, fun i hi ↦ ?_⟩
    · rw [pathPositionsList_getElem g hposL]
      have hg0 := hg.1 0; simp only [Fin.val_zero, true_or, ↓reduceIte] at hg0
      rw [sum_fin_le_zero g]; omega
    · dsimp only [L, k]
      rw [pathPositionsList_getElem g (by omega)]
      have hgk : g ⟨(n + 2) / 3, by omega⟩ ≤ 1 := by
        have h := hg.1 ⟨(n + 2) / 3, by omega⟩
        dsimp only at h
        split_ifs at h with hif
        · exact h
        · exfalso; exact hif (Or.inr rfl)
      have htot := sum_le_fin_last g hk_pos
      have hsum := hg.2
      rw [hlen']
      omega
    · dsimp only [L, k] at hi ⊢
      rw [pathPositionsList_getElem g (by omega), pathPositionsList_getElem g hi,
        partial_sum_fin_add_one g i (by omega)]
      have hg1 := hg.1 ⟨i + 1, by omega⟩
      have h0k : ¬ (i + 1 = 0 ∨ i + 1 = (n + 2) / 3) := by omega
      simp only [h0k, ↓reduceIte] at hg1
      omega
  ⟨finsetOfSortedVals L hL, hdom, by
    rw [indepDominationNumber_pathGraph, card_finsetOfSortedVals hL (sortedLT_of_succ_lt hinc),
      hlen]⟩

/-- The sorted vertex list of `indepDomSetOfPathGaps hn g hg` is `pathPositionsList _ g`. -/
lemma sortedVals_indepDomSetOfPathGaps {n : ℕ} (hn : 1 ≤ n)
    (g : Fin ((n + 2) / 3 + 1) → ℕ) (hg : IsValidPathGapSeq n g) :
    sortedVals (indepDomSetOfPathGaps hn g hg).carrier =
      pathPositionsList ((n + 2) / 3) g := by
  dsimp only [indepDomSetOfPathGaps]
  refine sortedVals_finsetOfSortedVals_of_succ_lt (pathPositionsList_lt hn hg) fun i hi ↦ ?_
  have hlen : (pathPositionsList ((n + 2) / 3) g).length = (n + 2) / 3 := by
    simp [pathPositionsList]
  rw [pathPositionsList_getElem g (by omega), pathPositionsList_getElem g hi,
    partial_sum_fin_add_one g i (by omega)]
  have hg1 := hg.1 ⟨i + 1, by omega⟩
  have h0k : ¬ (i + 1 = 0 ∨ i + 1 = (n + 2) / 3) := by omega
  simp only [h0k, ↓reduceIte] at hg1
  omega

/-- Equivalence between `IndepDomSet (pathGraph n)` and valid gap sequences (`1 ≤ n`). -/
def indepDomSetPathEquivGapSeq {n : ℕ} (hn : 1 ≤ n) :
    IndepDomSet (pathGraph n) ≃
      {g : Fin ((n + 2) / 3 + 1) → ℕ // IsValidPathGapSeq n g} where
  toFun X := ⟨pathGaps X, pathGaps_isValid hn X⟩
  invFun g := indepDomSetOfPathGaps hn g.1 g.2
  left_inv X := by
    apply IndepDomSet.ext; apply sortedVals_inj
    rw [sortedVals_indepDomSetOfPathGaps hn]
    refine List.ext_getElem (by
      rw [sortedVals_indepDomSet_pathGraph_length]; simp [pathPositionsList]) fun m hm1 _ ↦ ?_
    rw [pathPositionsList_getElem _ hm1]
    have hm2 : m < (n + 2) / 3 := by
      have hm' := hm1
      rw [pathPositionsList, List.length_map, List.length_finRange] at hm'
      exact hm'
    exact (sortedVals_getElem_eq_partial_sum hn X m hm2).symm
  right_inv g := by
    obtain ⟨g, hg⟩ := g; ext j; dsimp only
    let k := (n + 2) / 3; have hk_pos : 1 ≤ k := by omega
    have hsorted := sortedVals_indepDomSetOfPathGaps hn g hg
    have hlen : (pathPositionsList ((n + 2) / 3) g).length = (n + 2) / 3 := by
      simp [pathPositionsList]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      simp only [pathGaps, Fin.val_zero, ↓reduceIte, hsorted]
      rw [list_getD_eq_getElem _ _ _ (by omega), pathPositionsList_getElem g (by omega),
        sum_fin_le_zero g]
      omega
    · by_cases hjk : j.val = k
      · have hjk' : j.val = (n + 2) / 3 := hjk
        have hkne : (n + 2) / 3 ≠ 0 := by omega
        simp only [pathGaps, hjk', hkne, ↓reduceIte, hsorted]
        rw [list_getD_eq_getElem _ _ _ (by omega), pathPositionsList_getElem g (by omega)]
        have htot := sum_le_fin_last g hk_pos; have hsum := hg.2
        have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
        rw [hj_eq]; dsimp only [k] at htot ⊢; omega
      · have hj_lt : j.val < (n + 2) / 3 := by have := j.isLt; dsimp only [k] at hjk; omega
        have hjk' : j.val ≠ (n + 2) / 3 := hjk
        simp only [pathGaps, hj0, hjk', ↓reduceIte, hsorted]
        rw [list_getD_eq_getElem _ _ _ (by omega), list_getD_eq_getElem _ _ _ (by omega),
          pathPositionsList_getElem g (by omega), pathPositionsList_getElem g (by omega)]
        have hps := partial_sum_fin_add_one g (j.val - 1) (by omega)
        simp only [show j.val - 1 + 1 = j.val by omega] at hps
        rw [hps, show (⟨j.val, by omega⟩ : Fin ((n + 2) / 3 + 1)) = j from Fin.ext rfl]
        omega

end PathIntervals

/-! ### 2. Lemma 2.2: Order of $\mathscr{I}(P_n)$ -/

section PathOrder

private lemma validPathGapSeq_iff_slack_le_one {n : ℕ} (hn : 1 ≤ n)
    (g : Fin ((n + 2) / 3 + 1) → ℕ) :
    IsValidPathGapSeq n g ↔
      (∀ j, g j ≤ pathGapMax ((n + 2) / 3) j ∧ pathGapMax ((n + 2) / 3) j - g j ≤ 1) ∧
        ∑ j, (pathGapMax ((n + 2) / 3) j - g j) = 3 * ((n + 2) / 3) - n := by
  let k := (n + 2) / 3
  have hmax_sum : ∑ j : Fin (k + 1), pathGapMax k j = 2 * k := sum_pathGapMax (by omega)
  constructor
  · rintro ⟨hbnd, hsum⟩
    have hle : ∀ j, g j ≤ pathGapMax k j ∧ pathGapMax k j - g j ≤ 1 := fun j ↦ by
      have h := hbnd j; dsimp only [k, pathGapMax] at *; split_ifs at h ⊢ <;> omega
    refine ⟨hle, ?_⟩
    have hadd : ∑ j : Fin (k + 1), (g j + (pathGapMax k j - g j)) =
        ∑ j : Fin (k + 1), pathGapMax k j :=
      Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_cancel' (hle j).1
    rw [Finset.sum_add_distrib, hmax_sum] at hadd
    dsimp only [k] at hadd ⊢; omega
  · rintro ⟨hle, hslack⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h := hle j; dsimp only [k, pathGapMax] at *; split_ifs at h ⊢ <;> omega
    · have hadd : ∑ j : Fin (k + 1), (g j + (pathGapMax k j - g j)) =
          ∑ j : Fin (k + 1), pathGapMax k j :=
        Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_cancel' (hle j).1
      rw [Finset.sum_add_distrib, hmax_sum] at hadd
      dsimp only [k] at hadd ⊢; omega

private def validGap_equiv_slack_subset {n : ℕ} (hn : 1 ≤ n) :
    {g : Fin ((n + 2) / 3 + 1) → ℕ // IsValidPathGapSeq n g} ≃
      {S : Finset (Fin ((n + 2) / 3 + 1)) // S.card = 3 * ((n + 2) / 3) - n} :=
  let k := (n + 2) / 3
  { toFun := fun g ↦
      ⟨Finset.univ.filter fun j ↦ pathGapMax k j - g.1 j = 1, by
        have h := (validPathGapSeq_iff_slack_le_one hn g.1).mp g.2
        have hsum : ∑ j : Fin (k + 1), (pathGapMax k j - g.1 j) =
            (Finset.univ.filter fun j ↦ pathGapMax k j - g.1 j = 1).card := by
          have h01 : ∀ j : Fin (k + 1),
              pathGapMax k j - g.1 j =
                if pathGapMax k j - g.1 j = 1 then 1 else 0 := fun j ↦ by
            have hj := (h.1 j).2; dsimp only [k] at hj ⊢; split_ifs <;> omega
          rw [Finset.sum_congr rfl fun j _ ↦ h01 j, Finset.sum_boole, Nat.cast_id]
        rw [← hsum]; exact h.2⟩
    invFun := fun S ↦
      ⟨fun j ↦ if j ∈ S.1 then pathGapMax k j - 1 else pathGapMax k j, by
        rw [validPathGapSeq_iff_slack_le_one hn]
        have hpos_m : ∀ j : Fin (k + 1), 1 ≤ pathGapMax k j := fun j ↦ by
          dsimp [pathGapMax]; split_ifs <;> omega
        refine ⟨fun j ↦ ?_, ?_⟩
        · have := hpos_m j; dsimp only [k] at *; split_ifs <;> omega
        · have heq : ∀ j : Fin (k + 1),
              pathGapMax k j - (if j ∈ S.1 then pathGapMax k j - 1 else pathGapMax k j) =
                if j ∈ S.1 then 1 else 0 := fun j ↦ by
            have := hpos_m j; split_ifs <;> omega
          dsimp only [k] at heq ⊢
          rw [Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_boole, Nat.cast_id,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact S.2⟩
    left_inv := fun g ↦ by
      obtain ⟨g, hg⟩ := g; ext j
      have hj := ((validPathGapSeq_iff_slack_le_one hn g).mp hg).1 j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [k] at *; split_ifs <;> omega
    right_inv := fun S ↦ by
      obtain ⟨S, hS⟩ := S; ext j
      have hpos_m : 1 ≤ pathGapMax k j := by dsimp [pathGapMax]; split_ifs <;> omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [k] at *
      by_cases hj : j ∈ S <;> simp only [hj, ↓reduceIte, Nat.sub_self, iff_true, iff_false] <;>
        omega }

/-- Equivalence between `IndepDomSet (pathGraph n)` (`1 ≤ n`) and `smallGapSet` subsets of size
`3 * ((n + 2) / 3) - n`. -/
lemma card_smallGapSet {n : ℕ} (hn : 1 ≤ n) (X : IndepDomSet (pathGraph n)) :
    (smallGapSet X).card = 3 * ((n + 2) / 3) - n := by
  have h := (validGap_equiv_slack_subset hn ⟨pathGaps X, pathGaps_isValid hn X⟩).2
  rw [← h]
  congr 1
  ext j
  change j ∈ smallGapSet X ↔
    j ∈ Finset.univ.filter (fun j ↦ pathGapMax ((n + 2) / 3) j - pathGaps X j = 1)
  simp only [mem_smallGapSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle := ((validPathGapSeq_iff_slack_le_one hn (pathGaps X)).mp (pathGaps_isValid hn X)).1 j
  dsimp only [IsSmallPathInterval, pathGapMax] at *
  split_ifs at hle ⊢ <;> constructor <;> intro <;> omega

/-- Order of `iGraph (pathGraph (3 * k))` for `1 ≤ k`: `|V(I(P_{3k}))| = 1`. -/
theorem card_indepDomSet_pathGraph_mod_zero {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (IndepDomSet (pathGraph (3 * k))) = 1 := by
  have hn : 1 ≤ 3 * k := by omega
  have he := (indepDomSetPathEquivGapSeq hn).trans (validGap_equiv_slack_subset hn)
  rw [Fintype.card_congr he]
  have hzero : 3 * ((3 * k + 2) / 3) - 3 * k = 0 := by omega
  have he2 : {S : Finset (Fin ((3 * k + 2) / 3 + 1)) //
      S.card = 3 * ((3 * k + 2) / 3) - 3 * k} ≃ Finset.powersetCard 0 (Finset.univ :
        Finset (Fin ((3 * k + 2) / 3 + 1))) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.trans hzero⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2.trans hzero.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he2, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_zero_right]

/-- Order of `iGraph (pathGraph (3 * k + 1))`: `|V(I(P_{3k+1}))| = choose (k + 2) 2`. -/
theorem card_indepDomSet_pathGraph_mod_one (k : ℕ) :
    Fintype.card (IndepDomSet (pathGraph (3 * k + 1))) = (k + 2).choose 2 := by
  have hn : 1 ≤ 3 * k + 1 := by omega
  have he := (indepDomSetPathEquivGapSeq hn).trans (validGap_equiv_slack_subset hn)
  rw [Fintype.card_congr he]
  have hdiv : (3 * k + 1 + 2) / 3 = k + 1 := by omega
  have htwo : 3 * ((3 * k + 1 + 2) / 3) - (3 * k + 1) = 2 := by omega
  have he2 : {S : Finset (Fin ((3 * k + 1 + 2) / 3 + 1)) //
      S.card = 3 * ((3 * k + 1 + 2) / 3) - (3 * k + 1)} ≃ Finset.powersetCard 2 (Finset.univ :
        Finset (Fin ((3 * k + 1 + 2) / 3 + 1))) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.trans htwo⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2.trans htwo.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he2, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hdiv]

/-- Order of `iGraph (pathGraph (3 * k + 2))`: `|V(I(P_{3k+2}))| = k + 2`. -/
theorem card_indepDomSet_pathGraph_mod_two (k : ℕ) :
    Fintype.card (IndepDomSet (pathGraph (3 * k + 2))) = k + 2 := by
  have hn : 1 ≤ 3 * k + 2 := by omega
  have he := (indepDomSetPathEquivGapSeq hn).trans (validGap_equiv_slack_subset hn)
  rw [Fintype.card_congr he]
  have hdiv : (3 * k + 2 + 2) / 3 = k + 1 := by omega
  have hone : 3 * ((3 * k + 2 + 2) / 3) - (3 * k + 2) = 1 := by omega
  have he2 : {S : Finset (Fin ((3 * k + 2 + 2) / 3 + 1)) //
      S.card = 3 * ((3 * k + 2 + 2) / 3) - (3 * k + 2)} ≃ Finset.powersetCard 1 (Finset.univ :
        Finset (Fin ((3 * k + 2 + 2) / 3 + 1))) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.trans hone⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2.trans hone.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he2, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hdiv, Nat.choose_one_right]

/-- Combined order formula for `iGraph (pathGraph n)` for all `n ≥ 1`, split modulo `3`. -/
theorem card_indepDomSet_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (n % 3 = 0 → Fintype.card (IndepDomSet (pathGraph n)) = 1) ∧
    (n % 3 = 1 → Fintype.card (IndepDomSet (pathGraph n)) = (n / 3 + 2).choose 2) ∧
    (n % 3 = 2 → Fintype.card (IndepDomSet (pathGraph n)) = n / 3 + 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hnk : n = 3 * (n / 3) := by omega
    rw [hnk]; exact card_indepDomSet_pathGraph_mod_zero (by omega)
  · let q := n / 3
    have hnk : n = 3 * q + 1 := by omega
    conv_lhs => rw [hnk]
    exact card_indepDomSet_pathGraph_mod_one q
  · let q := n / 3
    have hnk : n = 3 * q + 2 := by omega
    conv_lhs => rw [hnk]
    exact card_indepDomSet_pathGraph_mod_two q

end PathOrder

/-! ### 3. Token Slides and Theorem 2.3 ($\mathscr{I}(P_n)$ Structure) -/

section PathIGraph

private lemma finset_insert_erase_sorted {n : ℕ} (X : IndepDomSet (pathGraph n))
    {m : ℕ} (hm : m < (sortedVals X.carrier).length) {y : Fin n}
    (hy_lo : ∀ (_ : 0 < m), (sortedVals X.carrier)[m - 1]'(by omega) < y.val)
    (hy_hi : ∀ (hmp : m + 1 < (sortedVals X.carrier).length),
      y.val < (sortedVals X.carrier)[m + 1]) :
    let L' := (sortedVals X.carrier).set m y.val
    let x : Fin n := ⟨(sortedVals X.carrier)[m], sortedVals_lt X.carrier (List.getElem_mem hm)⟩
    sortedVals (insert y (X.carrier.erase x)) = L' := by
  intro L' x
  have hL'_len : L'.length = (sortedVals X.carrier).length := List.length_set
  have hL'_lt : ∀ z ∈ L', z < n := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    by_cases hjm : j = m
    · subst hjm; simp [L', y.isLt]
    · simp only [L', List.getElem_set_ne (Ne.symm hjm)]
      exact sortedVals_lt X.carrier (List.getElem_mem (by rw [List.length_set] at hj; omega))
  have hL'_inc : ∀ i (hi : i + 1 < L'.length), L'[i] < L'[i + 1] := fun i hi ↦ by
    have hi_len : i + 1 < (sortedVals X.carrier).length := by omega
    by_cases him : i = m
    · subst him
      simp only [L', List.getElem_set_self, List.getElem_set_ne (by omega : i ≠ i + 1)]
      exact hy_hi hi_len
    · by_cases hipm : i + 1 = m
      · subst hipm
        simp only [L', List.getElem_set_ne (by omega : i + 1 ≠ i), List.getElem_set_self]
        simpa using hy_lo (by omega)
      · simp only [L', List.getElem_set_ne (Ne.symm him), List.getElem_set_ne (Ne.symm hipm)]
        exact sortedVals_strictlyIncreasing X.carrier (by omega) hi_len (Nat.lt_succ_self i)
  have hset_eq : insert y (X.carrier.erase x) = finsetOfSortedVals L' hL'_lt := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase, mem_finsetOfSortedVals, L']
    rw [← mem_sortedVals_val X.carrier z]
    constructor
    · rintro (rfl | ⟨hne, hz⟩)
      · rw [List.mem_iff_getElem]
        exact ⟨m, by rw [List.length_set]; exact hm, by simp⟩
      · obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
        have hjm : j ≠ m := fun h ↦ hne (Fin.ext (by subst h; exact hjz.symm))
        rw [List.mem_iff_getElem]
        exact ⟨j, by rw [List.length_set]; exact hj,
          by rw [List.getElem_set_ne (Ne.symm hjm), hjz]⟩
    · intro hz
      obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
      rw [List.length_set] at hj
      by_cases hjm : j = m
      · subst hjm; simp only [List.getElem_set_self] at hjz
        exact Or.inl (Fin.ext hjz.symm)
      · rw [List.getElem_set_ne (Ne.symm hjm)] at hjz
        refine Or.inr ⟨fun hzx ↦ ?_, hjz ▸ List.getElem_mem hj⟩
        have hzeq : z.val = x.val := congrArg Fin.val hzx; rw [← hjz] at hzeq
        rcases Nat.lt_or_gt_of_ne hjm with hlt | hgt
        · exact absurd hzeq (ne_of_lt (sortedVals_strictlyIncreasing X.carrier hj hm hlt))
        · exact absurd hzeq (ne_of_gt (sortedVals_strictlyIncreasing X.carrier hm hj hgt))
  rw [hset_eq]; exact sortedVals_finsetOfSortedVals_of_succ_lt hL'_lt hL'_inc

/-- Token-slide adjacency in `iGraph (pathGraph n)` (`1 ≤ n`) in terms of `pathGaps`. -/
theorem iGraph_pathGraph_adj_iff_pathGaps {n : ℕ} (hn : 1 ≤ n)
    (X Y : IndepDomSet (pathGraph n)) :
    (iGraph (pathGraph n)).Adj X Y ↔
      ∃ m : Fin ((n + 2) / 3),
        ((pathGaps Y m.castSucc = pathGaps X m.castSucc + 1 ∧
            pathGaps X m.succ = pathGaps Y m.succ + 1) ∨
          (pathGaps X m.castSucc = pathGaps Y m.castSucc + 1 ∧
            pathGaps Y m.succ = pathGaps X m.succ + 1)) ∧
        ∀ r : Fin ((n + 2) / 3 + 1), r ≠ m.castSucc → r ≠ m.succ →
          pathGaps Y r = pathGaps X r := by
  let k := (n + 2) / 3
  have hk_pos : 1 ≤ k := by omega
  have hlenX : (sortedVals X.carrier).length = k := sortedVals_indepDomSet_pathGraph_length X
  have hlenY : (sortedVals Y.carrier).length = k := sortedVals_indepDomSet_pathGraph_length Y
  have hcharX := (isIndepDominatingSet_pathGraph_iff_sortedVals hn X.carrier).mp
    X.isIndepDominating
  constructor
  · rintro ⟨x, y, hx, hadj, hY⟩
    obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem ((mem_sortedVals_val X.carrier x).mpr hx)
    have hy_lo : ∀ (_ : 0 < m), (sortedVals X.carrier)[m - 1]'(by omega) < y.val := fun hpos ↦ by
      have hgap := (hcharX.2.2.2 (m - 1) (by omega)).1
      simp only [show m - 1 + 1 = m by omega] at hgap
      rw [pathGraph_adj] at hadj; omega
    have hy_hi : ∀ (hmp : m + 1 < (sortedVals X.carrier).length),
        y.val < (sortedVals X.carrier)[m + 1] := fun hmp ↦ by
      have hgap := (hcharX.2.2.2 m hmp).1; rw [pathGraph_adj] at hadj; omega
    have hx_eq : x = ⟨(sortedVals X.carrier)[m], sortedVals_lt X.carrier (List.getElem_mem hm)⟩ :=
      Fin.ext hmx.symm
    have hsortedY : sortedVals Y.carrier = (sortedVals X.carrier).set m y.val := by
      have hYc : Y.carrier = insert y (X.carrier.erase x) := hY
      rw [hYc, hx_eq]; exact finset_insert_erase_sorted X hm hy_lo hy_hi
    have hgapY_eq : ∀ i (hi : i < k), (sortedVals Y.carrier)[i]'(by omega) =
        if i = m then y.val else (sortedVals X.carrier)[i]'(by omega) := fun i hi ↦ by
      simp only [hsortedY]; split_ifs with him
      · subst him; simp
      · exact List.getElem_set_ne (Ne.symm him) (by rw [List.length_set]; omega)
    have hAt : ∀ r : Fin (k + 1),
        (r.val = 0 → pathGaps Y r = if m = 0 then y.val else pathGaps X r) ∧
        (r.val = k → pathGaps Y r = if m + 1 = k then n - 1 - y.val else pathGaps X r) ∧
        (0 < r.val → ∀ (hr2 : r.val < k), pathGaps Y r =
          (if r.val = m then y.val else (sortedVals X.carrier)[r.val]'(by omega)) -
            (if r.val - 1 = m then y.val
              else (sortedVals X.carrier)[r.val - 1]'(by omega)) - 1) :=
      fun r ↦ by
      refine ⟨fun hr0 ↦ ?_, fun hrk ↦ ?_, fun hr1 hr2 ↦ ?_⟩
      · simp only [pathGaps, hr0, ↓reduceIte]
        rw [getD_sortedVals_eq Y (by omega), getD_sortedVals_eq X (by omega),
          hgapY_eq 0 (by omega)]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · simp [hm0, Ne.symm hm0]
      · have hrk' : r.val = (n + 2) / 3 := hrk
        simp only [pathGaps, hrk', show (n + 2) / 3 ≠ 0 by omega, ↓reduceIte]
        rw [getD_sortedVals_eq Y (by omega), getD_sortedVals_eq X (by omega)]
        dsimp only [k] at hgapY_eq
        rw [hgapY_eq ((n + 2) / 3 - 1) (by omega)]
        have heq_iff : (n + 2) / 3 - 1 = m ↔ m + 1 = k := by dsimp only [k]; omega
        simp only [heq_iff]
        split_ifs <;> rfl
      · have hr0' : r.val ≠ 0 := by omega
        have hrk' : r.val ≠ (n + 2) / 3 := by dsimp only [k] at hr2; omega
        simp only [pathGaps, hr0', hrk', ↓reduceIte]
        rw [getD_sortedVals_eq Y (by omega), getD_sortedVals_eq Y (by omega),
          hgapY_eq r.val hr2, hgapY_eq (r.val - 1) (by omega)]
    refine ⟨⟨m, by omega⟩, ?_, fun r hr1 hr2 ↦ ?_⟩
    · have hr1' := (hAt ⟨m, by omega⟩)
      have hr2' := (hAt ⟨m + 1, by omega⟩)
      have hc0 : pathGaps Y ⟨m, by omega⟩ =
          if m = 0 then y.val else y.val - (sortedVals X.carrier)[m - 1]'(by omega) - 1 := by
        by_cases hm0 : m = 0
        · rw [hr1'.1 hm0]; simp [hm0]
        · rw [hr1'.2.2 (by dsimp; omega) (by dsimp; omega)]
          simp [hm0, show m - 1 ≠ m by omega]
      have hx0 : pathGaps X ⟨m, by omega⟩ =
          if m = 0 then x.val else x.val - (sortedVals X.carrier)[m - 1]'(by omega) - 1 := by
        have hmk' : m ≠ (n + 2) / 3 := by dsimp only [k] at hlenX; omega
        simp only [pathGaps, hmk', ↓reduceIte]
        split_ifs with hm0
        · subst hm0; rw [getD_sortedVals_eq X (by omega), hmx]
        · rw [getD_sortedVals_eq X (by omega), getD_sortedVals_eq X (by omega), hmx]
      have hcs : pathGaps Y ⟨m + 1, by omega⟩ =
          if hmk : m + 1 = k then n - 1 - y.val
          else (sortedVals X.carrier)[m + 1]'(by omega) - y.val - 1 := by
        by_cases hmk : m + 1 = k
        · rw [hr2'.2.1 hmk]; simp [hmk]
        · rw [hr2'.2.2 (by dsimp; omega) (by dsimp; omega)]
          simp [hmk]
      have hxs : pathGaps X ⟨m + 1, by omega⟩ =
          if hmk : m + 1 = k then n - 1 - x.val
          else (sortedVals X.carrier)[m + 1]'(by omega) - x.val - 1 := by
        simp only [pathGaps, show m + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hmk : m + 1 = k
        · have hmk1 : (n + 2) / 3 - 1 = m := by dsimp only [k] at hmk; omega
          have hmk2 : m + 1 = (n + 2) / 3 := hmk
          simp only [eq_true hmk, eq_true hmk2, ↓reduceIte, ↓reduceDIte]
          rw [getD_sortedVals_eq X (by omega)]
          simp only [hmk1, hmx]
        · have hmk2 : m + 1 ≠ (n + 2) / 3 := hmk
          simp only [eq_false hmk, eq_false hmk2, ↓reduceIte, ↓reduceDIte]
          rw [getD_sortedVals_eq X (by omega), getD_sortedVals_eq X (by omega), hmx]
      rw [pathGraph_adj] at hadj
      rcases hadj with hxy | hyx
      · left; refine ⟨?_, ?_⟩
        · change pathGaps Y ⟨m, by omega⟩ = pathGaps X ⟨m, by omega⟩ + 1
          rw [hc0, hx0]; split_ifs with hm0
          · omega
          · have hg := (hcharX.2.2.2 (m - 1) (by omega)).1
            simp only [show m - 1 + 1 = m by omega] at hg; omega
        · change pathGaps X ⟨m + 1, by omega⟩ = pathGaps Y ⟨m + 1, by omega⟩ + 1
          rw [hcs, hxs]; split_ifs with hmk
          · have hlast := hcharX.2.2.1; simp only [hlenX] at hlast
            dsimp only [k] at hlast hmk; omega
          · have hg := (hcharX.2.2.2 m (by omega)).1; omega
      · right; refine ⟨?_, ?_⟩
        · change pathGaps X ⟨m, by omega⟩ = pathGaps Y ⟨m, by omega⟩ + 1
          rw [hc0, hx0]; split_ifs with hm0
          · omega
          · have hg := (hcharX.2.2.2 (m - 1) (by omega)).1
            simp only [show m - 1 + 1 = m by omega] at hg; omega
        · change pathGaps Y ⟨m + 1, by omega⟩ = pathGaps X ⟨m + 1, by omega⟩ + 1
          rw [hcs, hxs]; split_ifs with hmk
          · have hlast := hcharX.2.2.1; simp only [hlenX] at hlast
            dsimp only [k] at hlast hmk; omega
          · have hg := (hcharX.2.2.2 m (by omega)).1; omega
    · have hr1' : r.val ≠ m := fun h ↦ hr1 (Fin.ext h)
      have hr2' : r.val ≠ m + 1 := fun h ↦ hr2 (Fin.ext h)
      by_cases hr0 : r.val = 0
      · rw [(hAt r).1 hr0]; simp [show m ≠ 0 by omega]
      · by_cases hrk : r.val = k
        · rw [(hAt r).2.1 hrk]; simp [show m + 1 ≠ k by omega]
        · have hr_lt : r.val < k := by have := r.isLt; omega
          have hrk' : r.val ≠ (n + 2) / 3 := hrk
          rw [(hAt r).2.2 (by omega) hr_lt]
          simp only [hr1', show r.val - 1 ≠ m by omega, ↓reduceIte]
          simp only [pathGaps, hr0, hrk', ↓reduceIte]
          rw [getD_sortedVals_eq X (by omega), getD_sortedVals_eq X (by omega)]
  · rintro ⟨m, hdiff, hrest⟩
    have hm := m.isLt
    have hmc : m.castSucc.val = m.val := Fin.val_castSucc m
    have hms : m.succ.val = m.val + 1 := Fin.val_succ m
    have hps_eq : ∀ i (hi : i < k), i ≠ m.val →
        (sortedVals Y.carrier)[i]'(by omega) = (sortedVals X.carrier)[i]'(by omega) := by
      intro i hi him
      rw [sortedVals_getElem_eq_partial_sum hn Y i hi,
        sortedVals_getElem_eq_partial_sum hn X i hi]
      congr 1
      by_cases hlt : i < m.val
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hri
        · rw [hrest r (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
        · rfl
      · have hgt : m.val < i := by omega
        have hsum_eq : ∀ (g : Fin ((n + 2) / 3 + 1) → ℕ),
            (∑ r : Fin ((n + 2) / 3 + 1), if r.val ≤ i then g r else 0) =
              (∑ r : Fin ((n + 2) / 3 + 1),
                if r.val ≤ i ∧ r ≠ m.castSucc ∧ r ≠ m.succ then g r else 0) +
                (g m.castSucc + g m.succ) := fun g ↦ by
          have hd : ∀ r : Fin ((n + 2) / 3 + 1), (if r.val ≤ i then g r else 0) =
              (if r.val ≤ i ∧ r ≠ m.castSucc ∧ r ≠ m.succ then g r else 0) +
                ((if r = m.castSucc then g r else 0) +
                  (if r = m.succ then g r else 0)) := fun r ↦ by
            by_cases h1 : r = m.castSucc
            · subst h1
              have hne : m.castSucc ≠ m.succ := Fin.ne_of_val_ne (by omega)
              simp [show m.val ≤ i by omega, hne]
            · by_cases h2 : r = m.succ
              · subst h2; simp [show m.val + 1 ≤ i by omega, h1]
              · simp [h1, h2]
          rw [Finset.sum_congr rfl fun r _ ↦ hd r, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp
        rw [hsum_eq (pathGaps Y), hsum_eq (pathGaps X)]
        have hother : (∑ r : Fin ((n + 2) / 3 + 1),
            if r.val ≤ i ∧ r ≠ m.castSucc ∧ r ≠ m.succ then pathGaps Y r else 0) =
            ∑ r : Fin ((n + 2) / 3 + 1),
              if r.val ≤ i ∧ r ≠ m.castSucc ∧ r ≠ m.succ then pathGaps X r else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            split_ifs with h
            · exact hrest r h.2.1 h.2.2
            · rfl
        rw [hother]; rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hm_diff :
        ((sortedVals Y.carrier)[m.val]'(by omega) =
            (sortedVals X.carrier)[m.val]'(by omega) + 1) ∨
          ((sortedVals X.carrier)[m.val]'(by omega) =
            (sortedVals Y.carrier)[m.val]'(by omega) + 1) := by
      rw [sortedVals_getElem_eq_partial_sum hn Y m.val hm,
        sortedVals_getElem_eq_partial_sum hn X m.val hm]
      have hdecomp : ∀ (g : Fin ((n + 2) / 3 + 1) → ℕ),
          (∑ r : Fin ((n + 2) / 3 + 1), if r.val ≤ m.val then g r else 0) =
            (∑ r : Fin ((n + 2) / 3 + 1),
              if r.val ≤ m.val ∧ r ≠ m.castSucc then g r else 0) +
              g m.castSucc := fun g ↦ by
        have hd : ∀ r : Fin ((n + 2) / 3 + 1), (if r.val ≤ m.val then g r else 0) =
            (if r.val ≤ m.val ∧ r ≠ m.castSucc then g r else 0) +
              (if r = m.castSucc then g r else 0) := fun r ↦ by
          by_cases h1 : r = m.castSucc <;> simp [h1]
        rw [Finset.sum_congr rfl fun r _ ↦ hd r, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hdecomp (pathGaps Y), hdecomp (pathGaps X)]
      have hprev : (∑ r : Fin ((n + 2) / 3 + 1),
          if r.val ≤ m.val ∧ r ≠ m.castSucc then pathGaps Y r else 0) =
          ∑ r : Fin ((n + 2) / 3 + 1),
            if r.val ≤ m.val ∧ r ≠ m.castSucc then pathGaps X r else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          split_ifs with h
          · exact hrest r h.2 (Fin.ne_of_val_ne (by omega))
          · rfl
      rw [hprev]; rcases hdiff with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    let x : Fin n :=
      ⟨(sortedVals X.carrier)[m.val], sortedVals_lt X.carrier (List.getElem_mem (by omega))⟩
    let y : Fin n :=
      ⟨(sortedVals Y.carrier)[m.val], sortedVals_lt Y.carrier (List.getElem_mem (by omega))⟩
    have hadj : (pathGraph n).Adj x y := by
      rw [pathGraph_adj]
      rcases hm_diff with h | h
      · left; exact h.symm
      · right; exact h.symm
    refine ⟨x, y, (mem_sortedVals_val X.carrier x).mp (List.getElem_mem (by omega)), hadj, ?_⟩
    ext v
    simp only [Finset.mem_insert, Finset.mem_erase]
    rw [← mem_sortedVals_val Y.carrier v, ← mem_sortedVals_val X.carrier v,
      List.mem_iff_getElem, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, hiv⟩
      by_cases him : i = m.val
      · left; exact Fin.ext (by simp only [← hiv, him]; rfl)
      · right
        have hne_vx : v ≠ x := fun hvx ↦ by
          have hvx_val : v.val = x.val := congrArg Fin.val hvx
          rw [← hiv, hps_eq i (by omega) him] at hvx_val
          rcases Nat.lt_or_gt_of_ne him with hlt | hgt
          · exact absurd hvx_val (ne_of_lt (sortedVals_strictlyIncreasing X.carrier (by omega)
              (by omega) hlt))
          · exact absurd hvx_val (ne_of_gt (sortedVals_strictlyIncreasing X.carrier (by omega)
              (by omega) hgt))
        exact ⟨hne_vx, i, by omega, by rw [← hps_eq i (by omega) him, hiv]⟩
    · rintro (rfl | ⟨hne, i, hi, hiv⟩)
      · exact ⟨m.val, by omega, rfl⟩
      · have him : i ≠ m.val := fun h ↦ hne (Fin.ext (by simp only [← hiv, h]; rfl))
        exact ⟨i, by omega, by rw [hps_eq i (by omega) him, hiv]⟩

/-- Small-gap-set reformulation of `iGraph (pathGraph n)` adjacency (`1 ≤ n`). -/
theorem iGraph_pathGraph_adj_iff_smallGapSet {n : ℕ} (hn : 1 ≤ n)
    (X Y : IndepDomSet (pathGraph n)) :
    (iGraph (pathGraph n)).Adj X Y ↔
      ∃ m : Fin ((n + 2) / 3),
        ((m.castSucc ∈ smallGapSet X ∧ m.succ ∉ smallGapSet X ∧
            m.castSucc ∉ smallGapSet Y ∧ m.succ ∈ smallGapSet Y) ∨
          (m.castSucc ∉ smallGapSet X ∧ m.succ ∈ smallGapSet X ∧
            m.castSucc ∈ smallGapSet Y ∧ m.succ ∉ smallGapSet Y)) ∧
        ∀ r : Fin ((n + 2) / 3 + 1), r ≠ m.castSucc → r ≠ m.succ →
          (r ∈ smallGapSet Y ↔ r ∈ smallGapSet X) := by
  rw [iGraph_pathGraph_adj_iff_pathGaps hn]
  refine exists_congr fun m ↦ ?_
  have hmax : ∀ r : Fin ((n + 2) / 3 + 1), 1 ≤ pathGapMax ((n + 2) / 3) r := fun r ↦ by
    dsimp [pathGapMax]; split_ifs <;> omega
  simp_rw [pathGaps_eq_sub_smallGapSet hn X, pathGaps_eq_sub_smallGapSet hn Y]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun r hr1 hr2 ↦ ?_⟩
    · have hm1 := hmax m.castSucc; have hm2 := hmax m.succ
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hcx : m.castSucc ∈ smallGapSet X := by
          by_contra h; simp only [h, ↓reduceIte, Nat.sub_zero] at ha
          split_ifs at ha <;> omega
        have hcy : m.castSucc ∉ smallGapSet Y := by
          intro h; simp only [hcx, h, ↓reduceIte] at ha; omega
        have hsx : m.succ ∉ smallGapSet X := by
          intro h; simp only [h, ↓reduceIte] at hb
          split_ifs at hb <;> omega
        have hsy : m.succ ∈ smallGapSet Y := by
          by_contra h; simp only [hsx, h, ↓reduceIte, Nat.sub_zero] at hb; omega
        exact Or.inl ⟨hcx, hsx, hcy, hsy⟩
      · have hcy : m.castSucc ∈ smallGapSet Y := by
          by_contra h; simp only [h, ↓reduceIte, Nat.sub_zero] at ha
          split_ifs at ha <;> omega
        have hcx : m.castSucc ∉ smallGapSet X := by
          intro h; simp only [hcy, h, ↓reduceIte] at ha; omega
        have hsy : m.succ ∉ smallGapSet Y := by
          intro h; simp only [h, ↓reduceIte] at hb
          split_ifs at hb <;> omega
        have hsx : m.succ ∈ smallGapSet X := by
          by_contra h; simp only [hsy, h, ↓reduceIte, Nat.sub_zero] at hb; omega
        exact Or.inr ⟨hcx, hsx, hcy, hsy⟩
    · have hr := hmax r; have he := h2 r hr1 hr2
      by_cases hx : r ∈ smallGapSet X <;> by_cases hy : r ∈ smallGapSet Y
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceIte, Nat.sub_zero] at he; omega
      · simp only [hx, hy, ↓reduceIte, Nat.sub_zero] at he; omega
      · simp [hx, hy]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun r hr1 hr2 ↦ ?_⟩
    · have hm1 := hmax m.castSucc; have hm2 := hmax m.succ
      rcases h1 with ⟨hcx, hsx, hcy, hsy⟩ | ⟨hcx, hsx, hcy, hsy⟩ <;>
        simp only [hcx, hsx, hcy, hsy, ↓reduceIte, Nat.sub_zero] <;> omega
    · simp [h2 r hr1 hr2]

/-- Isomorphism $\mathscr{I}(P_{3k}) \cong K_1$ for all `k : ℕ`. -/
theorem iGraph_pathGraph_mod_zero (k : ℕ) :
    Nonempty (iGraph (pathGraph (3 * k)) ≃g completeGraph (Fin 1)) := by
  by_cases hk : k = 0
  · subst hk
    let uniqueSet : IndepDomSet (pathGraph 0) :=
      ⟨∅, by simp, by simp⟩
    have hsub : Subsingleton (IndepDomSet (pathGraph 0)) :=
      ⟨fun x y ↦ IndepDomSet.ext
        ((Finset.eq_empty_of_isEmpty x.carrier).trans
          (Finset.eq_empty_of_isEmpty y.carrier).symm)⟩
    exact ⟨{
      toEquiv :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ uniqueSet,
          left_inv := fun _ ↦ Subsingleton.elim _ _,
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }⟩
  · have hcard : Fintype.card (IndepDomSet (pathGraph (3 * k))) = 1 :=
      card_indepDomSet_pathGraph_mod_zero (Nat.pos_of_ne_zero hk)
    obtain ⟨u, _⟩ := Fintype.card_eq_one_iff.mp hcard
    have hsub : Subsingleton (IndepDomSet (pathGraph (3 * k))) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨{
      toEquiv :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ u,
          left_inv := fun _ ↦ Subsingleton.elim _ _,
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }⟩

private def twoSetToHalfLattice (k : ℕ) :
    {S : Finset (Fin (k + 2)) // S.card = 2} ≃ halfLatticeSet k where
  toFun S :=
    let L := S.1.sort (· ≤ ·)
    have hlen : L.length = 2 := by simp [L, S.2]
    have hinc : L[0]'(by omega) < L[1]'(by omega) :=
      List.sortedLT_iff_getElem_lt_getElem_of_lt.mp S.1.sortedLT_sort (by omega)
    ⟨((L[0]'(by omega)).val + 1, (L[1]'(by omega)).val + 1), by
      have h1 := (L[0]'(by omega)).isLt; have h2 := (L[1]'(by omega)).isLt
      have h12 : (L[0]'(by omega)).val < (L[1]'(by omega)).val := hinc
      change (1 : ℤ) ≤ _ ∧ _ < _ ∧ _ ≤ (k : ℤ) + 2; omega⟩
  invFun p :=
    have hp : (1 : ℤ) ≤ p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ (k : ℤ) + 2 := p.2
    let a : Fin (k + 2) := ⟨(p.1.1 - 1).toNat, by omega⟩
    let b : Fin (k + 2) := ⟨(p.1.2 - 1).toNat, by omega⟩
    ⟨{a, b}, Finset.card_pair (Fin.ne_of_val_ne (by dsimp [a, b]; omega))⟩
  left_inv S := by
    apply Subtype.ext
    let L := S.1.sort (· ≤ ·)
    have hlen : L.length = 2 := by simp [L, S.2]
    have ha : L[0]'(by omega) ∈ S.1 := (S.1.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hb : L[1]'(by omega) ∈ S.1 := (S.1.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (rfl | rfl)
      · convert ha using 1; exact Fin.ext (by dsimp [L]; omega)
      · convert hb using 1; exact Fin.ext (by dsimp [L]; omega)
    · obtain ⟨i, hi, hix⟩ := List.getElem_of_mem ((S.1.mem_sort (· ≤ ·)).mpr hx)
      have hi2 : i < 2 := by rw [← hlen]; exact hi
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · left; exact Fin.ext (by
          have hv := congrArg Fin.val hix; dsimp [L] at hv ⊢; omega)
      · right; exact Fin.ext (by
          have hv := congrArg Fin.val hix; dsimp [L] at hv ⊢; omega)
  right_inv p := by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    have hp' : (1 : ℤ) ≤ x ∧ x < y ∧ y ≤ (k : ℤ) + 2 := hp
    let a : Fin (k + 2) := ⟨(x - 1).toNat, by omega⟩
    let b : Fin (k + 2) := ⟨(y - 1).toNat, by omega⟩
    have hab : a < b := by change (x - 1).toNat < (y - 1).toNat; omega
    have hsort : ({a, b} : Finset (Fin (k + 2))).sort (· ≤ ·) = [a, b] := by
      refine List.Subset.antisymm_of_sortedLT ?_ ?_ (Finset.sortedLT_sort _)
        (List.sortedLT_cons.mpr
          ⟨by simp [hab], List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩⟩)
      · intro z hz; rw [Finset.mem_sort] at hz; simpa using hz
      · intro z hz; rw [Finset.mem_sort]; simpa using hz
    apply Subtype.ext; apply Prod.ext
    · change (((({a, b} : Finset (Fin (k + 2))).sort (· ≤ ·))[0]'(by
        simp [hsort])).val : ℤ) + 1 = x
      simp only [hsort, List.getElem_cons_zero]
      dsimp only [a]; omega
    · change (((({a, b} : Finset (Fin (k + 2))).sort (· ≤ ·))[1]'(by
        simp [hsort])).val : ℤ) + 1 = y
      simp only [hsort, List.getElem_cons_succ, List.getElem_cons_zero]
      dsimp only [b]; omega

private lemma mem_twoSetToHalfLattice_symm {k : ℕ} (p : halfLatticeSet k) (r : Fin (k + 2)) :
    r ∈ ((twoSetToHalfLattice k).symm p).1 ↔
      (r.val : ℤ) + 1 = p.1.1 ∨ (r.val : ℤ) + 1 = p.1.2 := by
  have hp : (1 : ℤ) ≤ p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ (k : ℤ) + 2 := p.2
  dsimp [twoSetToHalfLattice]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Isomorphism $\mathscr{I}(P_{3k+1}) \cong \mathfrak{L}_k$ for all `k : ℕ`. -/
theorem iGraph_pathGraph_mod_one (k : ℕ) :
    Nonempty (iGraph (pathGraph (3 * k + 1)) ≃g halfLatticeGraph k) := by
  have hn : 1 ≤ 3 * k + 1 := by omega
  have hdiv : (3 * k + 1 + 2) / 3 = k + 1 := by omega
  let e1 := (indepDomSetPathEquivGapSeq hn).trans (validGap_equiv_slack_subset hn)
  let castDiv : {S : Finset (Fin ((3 * k + 1 + 2) / 3 + 1)) //
      S.card = 3 * ((3 * k + 1 + 2) / 3) - (3 * k + 1)} ≃
      {S : Finset (Fin (k + 2)) // S.card = 2} :=
    Equiv.subtypeEquiv (Equiv.finsetCongr (finCongr (by omega))) fun S ↦ by
      simp; omega
  let φ : IndepDomSet (pathGraph (3 * k + 1)) ≃ halfLatticeSet k :=
    (e1.trans castDiv).trans (twoSetToHalfLattice k)
  have hmem_φ : ∀ Z : IndepDomSet (pathGraph (3 * k + 1)), ∀ r : Fin (k + 2),
      r.cast (by omega) ∈ smallGapSet Z ↔
        (r.val : ℤ) + 1 = (φ Z).1.1 ∨ (r.val : ℤ) + 1 = (φ Z).1.2 := fun Z r ↦ by
    have hinv : (twoSetToHalfLattice k).symm (φ Z) = castDiv (e1 Z) :=
      (twoSetToHalfLattice k).symm_apply_apply _
    rw [← mem_twoSetToHalfLattice_symm (φ Z) r, hinv]
    have hmem_cast : r ∈ (castDiv (e1 Z)).1 ↔
        ∃ a : Fin ((3 * k + 1 + 2) / 3 + 1),
          pathGapMax ((3 * k + 1 + 2) / 3) a - pathGaps Z a = 1 ∧ a.val = r.val := by
      change r ∈ Equiv.finsetCongr (finCongr (by omega)) (e1 Z).1 ↔ _
      rw [Equiv.finsetCongr_apply, Finset.mem_map]
      have he1 : ∀ a, a ∈ (e1 Z).1 ↔
          pathGapMax ((3 * k + 1 + 2) / 3) a - pathGaps Z a = 1 := fun a ↦ by
        change a ∈ Finset.univ.filter
          (fun j ↦ pathGapMax ((3 * k + 1 + 2) / 3) j - pathGaps Z j = 1) ↔ _
        simp
      simp only [he1, Equiv.toEmbedding_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
    rw [hmem_cast]
    constructor
    · intro h
      refine ⟨r.cast (by omega), ?_, rfl⟩
      rw [mem_smallGapSet, IsSmallPathInterval] at h
      have hle := ((validPathGapSeq_iff_slack_le_one hn (pathGaps Z)).mp
        (pathGaps_isValid hn Z)).1 (r.cast (by omega))
      dsimp only [pathGapMax] at h hle ⊢; split_ifs at h hle ⊢ <;> omega
    · rintro ⟨a, ha, har⟩
      rw [mem_smallGapSet, IsSmallPathInterval]
      have har' : a = r.cast (by omega) := Fin.ext har
      rw [har'] at ha
      have hle := ((validPathGapSeq_iff_slack_le_one hn (pathGaps Z)).mp
        (pathGaps_isValid hn Z)).1 (r.cast (by omega))
      dsimp only [pathGapMax] at ha hle ⊢; split_ifs at ha hle ⊢ <;> omega
  refine ⟨{ toEquiv := φ, map_rel_iff' := fun {X Y} ↦ ?_ }⟩
  rw [halfLatticeGraph_adj, gridGraphZ2_adj_iff, iGraph_pathGraph_adj_iff_smallGapSet hn]
  have hX := (φ X).2; change (1 : ℤ) ≤ _ ∧ _ < _ ∧ _ ≤ (k : ℤ) + 2 at hX
  have hY := (φ Y).2; change (1 : ℤ) ≤ _ ∧ _ < _ ∧ _ ≤ (k : ℤ) + 2 at hY
  set x1 := (φ X).1.1; set x2 := (φ X).1.2
  set y1 := (φ Y).1.1; set y2 := (φ Y).1.2
  have hS : ∀ (Z : IndepDomSet (pathGraph (3 * k + 1))) (r : Fin ((3 * k + 1 + 2) / 3 + 1)),
      r ∈ smallGapSet Z ↔
        (r.val : ℤ) + 1 = (φ Z).1.1 ∨ (r.val : ℤ) + 1 = (φ Z).1.2 := fun Z r ↦ by
    have heq : (r.cast (by omega : (3 * k + 1 + 2) / 3 + 1 = k + 2)).cast (by omega) = r :=
      Fin.ext rfl
    have h := hmem_φ Z (r.cast (by omega))
    rw [heq] at h
    exact h
  constructor
  · rintro ((⟨hx, hy | hy⟩) | (⟨hx, hy | hy⟩))
    · refine ⟨⟨(y2 - 1).toNat, by omega⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩, fun r hr1 hr2 ↦ ?_⟩
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr1 hr2; omega
    · refine ⟨⟨(x2 - 1).toNat, by omega⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩, fun r hr1 hr2 ↦ ?_⟩
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr1 hr2; omega
    · refine ⟨⟨(y1 - 1).toNat, by omega⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩, fun r hr1 hr2 ↦ ?_⟩
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr1 hr2; omega
    · refine ⟨⟨(x1 - 1).toNat, by omega⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩, fun r hr1 hr2 ↦ ?_⟩
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]; dsimp; omega
      · simp only [hS]
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr1 hr2; omega
  · rintro ⟨m, hm, hrest⟩
    have hmc : m.castSucc.val = m.val := Fin.val_castSucc m
    have hms : m.succ.val = m.val + 1 := Fin.val_succ m
    have hm1 := (hS X m.castSucc); have hm2 := (hS X m.succ)
    have hn1 := (hS Y m.castSucc); have hn2 := (hS Y m.succ)
    have hrest_x1 : (⟨(x1 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) ∈
        smallGapSet X := (hS X _).mpr (Or.inl (by dsimp; omega))
    have hrest_x2 : (⟨(x2 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) ∈
        smallGapSet X := (hS X _).mpr (Or.inr (by dsimp; omega))
    by_cases hc1 : (⟨(x1 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) = m.castSucc
    · have hc1v : x1 = (m.val : ℤ) + 1 := by
        have := congrArg Fin.val hc1; dsimp at this; omega
      have hne1 : (⟨(x2 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) ≠ m.castSucc :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨(x2 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) ≠ m.succ := by
        intro h
        rcases hm with ⟨_, hns, _, _⟩ | ⟨hnc, _, _, _⟩
        · exact hns (h ▸ hrest_x2)
        · exact hnc (hc1 ▸ hrest_x1)
      have hne2v : (x2 - 1).toNat ≠ m.succ.val := by
        intro hv; exact hne2 (Fin.ext hv)
      have hy_has_x2 := (hrest _ hne1 hne2).mpr hrest_x2
      rw [hS Y] at hy_has_x2
      dsimp only at hy_has_x2
      rcases hm with ⟨_, hns, hny, hsy⟩ | ⟨hnc, _, _, _⟩
      · rw [hn2] at hsy
        rcases hy_has_x2 with h | h <;> rcases hsy with g | g <;> omega
      · exact False.elim (hnc (hc1 ▸ hrest_x1))
    · by_cases hc2 : (⟨(x1 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) = m.succ
      · have hc2v : x1 = (m.val : ℤ) + 2 := by
          have := congrArg Fin.val hc2; dsimp at this; omega
        have hne1 :
            (⟨(x2 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) ≠ m.castSucc := by
          intro h
          rcases hm with ⟨hc, hns, _, _⟩ | ⟨hnc, hs, _, _⟩
          · exact hns (hc2 ▸ hrest_x1)
          · exact hnc (h ▸ hrest_x2)
        have hne1v : (x2 - 1).toNat ≠ m.castSucc.val := by
          intro hv; exact hne1 (Fin.ext hv)
        have hne2 : (⟨(x2 - 1).toNat, by omega⟩ : Fin ((3 * k + 1 + 2) / 3 + 1)) ≠ m.succ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hy_has_x2 := (hrest _ hne1 hne2).mpr hrest_x2
        rw [hS Y] at hy_has_x2
        dsimp only at hy_has_x2
        rcases hm with ⟨_, hns, _, _⟩ | ⟨hnc, _, hcy, _⟩
        · exact False.elim (hns (hc2 ▸ hrest_x1))
        · rw [hn1] at hcy
          rcases hy_has_x2 with h | h <;> rcases hcy with g | g <;> omega
      · have hc1v : (x1 - 1).toNat ≠ m.castSucc.val := fun hv ↦ hc1 (Fin.ext hv)
        have hc2v : (x1 - 1).toNat ≠ m.succ.val := fun hv ↦ hc2 (Fin.ext hv)
        have hy_has_x1 := (hrest _ hc1 hc2).mpr hrest_x1
        rw [hS Y] at hy_has_x1
        dsimp only at hy_has_x1
        rcases hm with ⟨hc, _, _, hsy⟩ | ⟨_, hs, hcy, _⟩
        · rw [hn2] at hsy; rw [hm1] at hc
          rcases hy_has_x1 with h | h <;> rcases hsy with g | g <;> rcases hc with u | u <;> omega
        · rw [hn1] at hcy; rw [hm2] at hs
          rcases hy_has_x1 with h | h <;> rcases hcy with g | g <;> rcases hs with u | u <;> omega

/-- Isomorphism $\mathscr{I}(P_{3k+2}) \cong P_{k+2}$ for all `k : ℕ`. -/
theorem iGraph_pathGraph_mod_two (k : ℕ) :
    Nonempty (iGraph (pathGraph (3 * k + 2)) ≃g pathGraph (k + 2)) := by
  have hn : 1 ≤ 3 * k + 2 := by omega
  have hdiv : (3 * k + 2 + 2) / 3 = k + 1 := by omega
  let e1 := (indepDomSetPathEquivGapSeq hn).trans (validGap_equiv_slack_subset hn)
  let castDiv : {S : Finset (Fin ((3 * k + 2 + 2) / 3 + 1)) //
      S.card = 3 * ((3 * k + 2 + 2) / 3) - (3 * k + 2)} ≃
      {S : Finset (Fin (k + 2)) // S.card = 1} :=
    Equiv.subtypeEquiv (Equiv.finsetCongr (finCongr (by omega))) fun S ↦ by
      simp; omega
  let singEquiv : {S : Finset (Fin (k + 2)) // S.card = 1} ≃ Fin (k + 2) :=
    { toFun := fun S ↦ (Finset.card_eq_one.mp S.2).choose
      invFun := fun i ↦ ⟨{i}, Finset.card_singleton i⟩
      left_inv := fun S ↦ Subtype.ext (Finset.card_eq_one.mp S.2).choose_spec.symm
      right_inv := fun i ↦ by
        have hs := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact Finset.singleton_injective hs.symm }
  let φ : IndepDomSet (pathGraph (3 * k + 2)) ≃ Fin (k + 2) :=
    (e1.trans castDiv).trans singEquiv
  have hmem_φ : ∀ Z : IndepDomSet (pathGraph (3 * k + 2)), ∀ r : Fin ((3 * k + 2 + 2) / 3 + 1),
      r ∈ smallGapSet Z ↔ r.val = (φ Z).val := fun Z r ↦ by
    have hinv : singEquiv.symm (φ Z) = castDiv (e1 Z) := singEquiv.symm_apply_apply _
    have hmemS :
        (∃ a : Fin ((3 * k + 2 + 2) / 3 + 1),
          pathGapMax ((3 * k + 2 + 2) / 3) a - pathGaps Z a = 1 ∧ a.val = r.val) ↔
        r.val = (φ Z).val := by
      have h1 : r.cast (by omega) ∈ (castDiv (e1 Z)).1 ↔ r.cast (by omega) = φ Z := by
        rw [← hinv]; simp [singEquiv, Fin.ext_iff]
      have h2 : r.cast (by omega) ∈ (castDiv (e1 Z)).1 ↔
          ∃ a : Fin ((3 * k + 2 + 2) / 3 + 1),
            pathGapMax ((3 * k + 2 + 2) / 3) a - pathGaps Z a = 1 ∧ a.val = r.val := by
        change r.cast (by omega) ∈ Equiv.finsetCongr (finCongr (by omega)) (e1 Z).1 ↔ _
        rw [Equiv.finsetCongr_apply, Finset.mem_map]
        have he1 : ∀ a, a ∈ (e1 Z).1 ↔
            pathGapMax ((3 * k + 2 + 2) / 3) a - pathGaps Z a = 1 := fun a ↦ by
          change a ∈ Finset.univ.filter
            (fun j ↦ pathGapMax ((3 * k + 2 + 2) / 3) j - pathGaps Z j = 1) ↔ _
          simp
        simp only [he1, Equiv.toEmbedding_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
      rw [← h2, h1, Fin.ext_iff]
      rfl
    rw [mem_smallGapSet, IsSmallPathInterval]
    have hle := ((validPathGapSeq_iff_slack_le_one hn (pathGaps Z)).mp
      (pathGaps_isValid hn Z)).1 r
    constructor
    · intro h
      have hin : ∃ a : Fin ((3 * k + 2 + 2) / 3 + 1),
          pathGapMax ((3 * k + 2 + 2) / 3) a - pathGaps Z a = 1 ∧ a.val = r.val :=
        ⟨r, by dsimp only [pathGapMax] at h hle ⊢; split_ifs at h hle ⊢ <;> omega, rfl⟩
      exact hmemS.mp hin
    · intro h
      obtain ⟨a, ha, har⟩ := hmemS.mpr h
      have ha_eq : a = r := Fin.ext har; subst ha_eq
      dsimp only [pathGapMax] at ha hle ⊢; split_ifs at ha hle ⊢ <;> omega
  refine ⟨{ toEquiv := φ, map_rel_iff' := fun {X Y} ↦ ?_ }⟩
  rw [pathGraph_adj, iGraph_pathGraph_adj_iff_smallGapSet hn]
  constructor
  · rintro (hxy | hyx)
    · refine ⟨⟨(φ X).val, by omega⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩, fun r hr1 hr2 ↦ ?_⟩
      · simp only [hmem_φ]; rfl
      · simp only [hmem_φ]; dsimp; omega
      · simp only [hmem_φ]; dsimp; omega
      · simp only [hmem_φ]; dsimp; omega
      · simp only [hmem_φ]
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr1 hr2; omega
    · refine ⟨⟨(φ Y).val, by omega⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩, fun r hr1 hr2 ↦ ?_⟩
      · simp only [hmem_φ]; dsimp; omega
      · simp only [hmem_φ]; dsimp; omega
      · simp only [hmem_φ]; rfl
      · simp only [hmem_φ]; dsimp; omega
      · simp only [hmem_φ]
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr1 hr2; omega
  · rintro ⟨m, hm, _⟩
    rcases hm with ⟨hx, _, _, hy⟩ | ⟨_, hx, hy, _⟩
    · rw [hmem_φ X] at hx; rw [hmem_φ Y] at hy; left; dsimp at hx hy; omega
    · rw [hmem_φ X] at hx; rw [hmem_φ Y] at hy; right; dsimp at hx hy; omega

/-- Full classification of $\mathscr{I}(P_n)$ up to graph isomorphism for all `n ≥ 1`. -/
theorem iGraph_pathGraph_classification {n : ℕ} (hn : 1 ≤ n) :
    (n % 3 = 0 → Nonempty (iGraph (pathGraph n) ≃g completeGraph (Fin 1))) ∧
    (n % 3 = 1 → Nonempty (iGraph (pathGraph n) ≃g halfLatticeGraph (n / 3))) ∧
    (n % 3 = 2 → Nonempty (iGraph (pathGraph n) ≃g pathGraph (n / 3 + 2))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, _, hnk⟩ : ∃ q, 1 ≤ q ∧ n = 3 * q := ⟨n / 3, by omega, by omega⟩
    rw [hnk]; exact iGraph_pathGraph_mod_zero q
  · let q := n / 3
    have hnk : n = 3 * q + 1 := by omega
    change Nonempty (iGraph (pathGraph n) ≃g halfLatticeGraph q)
    rw [hnk]; exact iGraph_pathGraph_mod_one q
  · let q := n / 3
    have hnk : n = 3 * q + 2 := by omega
    change Nonempty (iGraph (pathGraph n) ≃g pathGraph (q + 2))
    rw [hnk]; exact iGraph_pathGraph_mod_two q

end PathIGraph

/-! ### 4. Concrete $P_{10}$ and $\mathfrak{L}_3$ Checks (Figures 1–3) -/

section ConcretePaths

/-- Concrete $i(P_{10})$-set `{0, 2, 5, 8}` (`{v_1, v_3, v_6, v_9}` in 1-based indexing). -/
def p10SetA : IndepDomSet (pathGraph 10) :=
  ⟨{0, 2, 5, 8}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩

/-- Adjacent $i(P_{10})$-set `{0, 3, 5, 8}` obtained from `p10SetA` by sliding `v_3 → v_4`. -/
def p10SetB : IndepDomSet (pathGraph 10) :=
  ⟨{0, 3, 5, 8}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩

/-- Concrete $i(P_{10})$-set `{1, 3, 6, 8}`, corresponding to `(2, 4)` in $\mathfrak{L}_3$. -/
def p10SetC : IndepDomSet (pathGraph 10) :=
  ⟨{1, 3, 6, 8}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩

/-- The token at `v_6` (`5 : Fin 10`) in `p10SetA` is frozen in `pathGraph 10`. -/
theorem p10SetA_frozen_five : IsFrozenToken (pathGraph 10) p10SetA 5 := by
  refine ⟨by decide, fun y hadj ↦ ?_⟩
  fin_cases y <;> revert hadj <;> decide

/-- Sliding `v_3 → v_4` connects `p10SetA` and `p10SetB` in $\mathscr{I}(P_{10})$. -/
theorem p10SetA_adj_p10SetB : (iGraph (pathGraph 10)).Adj p10SetA p10SetB :=
  ⟨2, 3, by decide, by decide, by decide⟩

/-- The vertex `p10SetC` has degree `4` in $\mathscr{I}(P_{10})$. -/
theorem p10SetC_degree_four : (iGraph (pathGraph 10)).degree p10SetC = 4 := by
  let c₁ : IndepDomSet (pathGraph 10) :=
    ⟨{0, 3, 6, 8}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩
  let c₂ : IndepDomSet (pathGraph 10) :=
    ⟨{1, 4, 6, 8}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩
  let c₃ : IndepDomSet (pathGraph 10) :=
    ⟨{1, 3, 5, 8}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩
  let c₄ : IndepDomSet (pathGraph 10) :=
    ⟨{1, 3, 6, 9}, by decide, by rw [indepDominationNumber_pathGraph]; decide⟩
  have hnf : (iGraph (pathGraph 10)).neighborFinset p10SetC = {c₁, c₂, c₃, c₄} := by
    ext Y
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, y, hx, hadj, hY⟩
      have hdom := Y.isIndepDominating
      rw [hY] at hdom
      fin_cases x
      · exact absurd hx (by decide)
      · fin_cases y <;> first
          | exact absurd hadj (by decide)
          | exact absurd hdom (by decide)
          | (left; exact IndepDomSet.ext (by rw [hY]; decide))
      · exact absurd hx (by decide)
      · fin_cases y <;> first
          | exact absurd hadj (by decide)
          | exact absurd hdom (by decide)
          | (right; left; exact IndepDomSet.ext (by rw [hY]; decide))
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · fin_cases y <;> first
          | exact absurd hadj (by decide)
          | exact absurd hdom (by decide)
          | (right; right; left; exact IndepDomSet.ext (by rw [hY]; decide))
      · exact absurd hx (by decide)
      · fin_cases y <;> first
          | exact absurd hadj (by decide)
          | exact absurd hdom (by decide)
          | (right; right; right; exact IndepDomSet.ext (by rw [hY]; decide))
      · exact absurd hx (by decide)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, by decide, by decide, by decide⟩
      · exact ⟨3, 4, by decide, by decide, by decide⟩
      · exact ⟨6, 5, by decide, by decide, by decide⟩
      · exact ⟨8, 9, by decide, by decide, by decide⟩
  have hcard : ({c₁, c₂, c₃, c₄} : Finset (IndepDomSet (pathGraph 10))).card = 4 := by decide
  rw [← card_neighborFinset_eq_degree, hnf, hcard]

end ConcretePaths

end Papers.arxiv_2303_08190
