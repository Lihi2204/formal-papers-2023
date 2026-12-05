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

public import Papers.arxiv_2303_08190.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Independent Domination Numbers and Gap Characterizations for Paths and Cycles

Formalization of Lemma 2.1 and the sorted-vertex gap characterizations of
independent dominating sets in paths $P_n$ and cycles $C_n$ from Brewster, Mynhardt, and Teshima,
*The $i$-Graphs of Paths and Cycles* (`arXiv:2303.08190`), proved under standard Lean axioms.

## Main declarations

- **Maximum degree bounds & canonical sets**: `pathGraph_degree_le`, `pathGraph_maxDegree_le`,
  `cycleGraph_maxDegree`, `canonicalIndepDomSet`, `mem_canonicalIndepDomSet`,
  `card_canonicalIndepDomSet`, `canonicalIndepDomSet_isIndepDominatingSet_pathGraph`,
  `canonicalIndepDomSet_isIndepDominatingSet_cycleGraph`.
- **Lemma 2.1**: `indepDominationNumber_pathGraph`,
  `indepDominationNumber_pathGraph_ceil`, `indepDominationNumber_cycleGraph`,
  `indepDominationNumber_cycleGraph_ceil`.
- **Sorted-vertex lists & inverse builder**: `sortedVals`, `sortedVals_def`, `sortedVals_length`,
  `mem_sortedVals`, `mem_sortedVals_val`, `sortedVals_lt`, `sortedVals_sortedLT`,
  `sortedVals_strictlyIncreasing`, `sortedVals_le_of_le`, `sortedVals_inj`,
  `finsetOfSortedVals`, `mem_finsetOfSortedVals`, `card_finsetOfSortedVals`,
  `sortedVals_finsetOfSortedVals`, `sortedLT_of_succ_lt`,
  `sortedVals_finsetOfSortedVals_of_succ_lt`.
- **Gap characterizations**: `cycleGraph_adj_iff`,
  `isIndepDominatingSet_pathGraph_iff_sortedVals`,
  `isIndepDominatingSet_cycleGraph_iff_sortedVals`.

## Formalization Notes

None for the results in this module (`lem:i:iPC` holds for all $n \ge 1$ on $P_n$ and $n \ge 3$
on $C_n$, and for $n = 0$ on `pathGraph 0`).
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph

/-! ### 1. Maximum Degree Bounds, Canonical Sets, and Lemma 2.1 -/

section Lemma21

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
lemma pathGraph_degree_le (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective ((pathGraph n).neighborFinset v) Fin.val_injective]
  refine (Finset.card_le_card (t := {v.val + 1, v.val - 1}) fun x hx ↦ ?_).trans
    (Finset.card_le_two)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  rw [mem_neighborFinset, pathGraph_adj] at hu
  rcases hu with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · left; exact h.symm
  · right; omega

/-- The maximum degree of `pathGraph n` is at most `2`. -/
theorem pathGraph_maxDegree_le (n : ℕ) : (pathGraph n).maxDegree ≤ 2 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le (pathGraph n) 2 (pathGraph_degree_le n)

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has maximum degree `2`. -/
theorem cycleGraph_maxDegree {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).maxDegree = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : Nonempty (Fin (m + 3)) := ⟨⟨0, by omega⟩⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le
  exact hreg.maxDegree_eq

/-- Explicit independent dominating set of size `(n + 2) / 3` for `pathGraph n` (`n ≥ 1`) and
`cycleGraph n` (`n ≥ 3`): vertices congruent to `1 (mod 3)`, together with `n - 1` when
`n ≡ 1 (mod 3)`. -/
def canonicalIndepDomSet (n : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun v : Fin n ↦ v.val % 3 = 1) ∪
    (if h : n % 3 = 1 then {⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h0 ↦ by omega)
      Nat.zero_lt_one⟩} else ∅)

lemma canonicalIndepDomSet_def (n : ℕ) :
    canonicalIndepDomSet n =
      (Finset.univ.filter fun v : Fin n ↦ v.val % 3 = 1) ∪
        (if h : n % 3 = 1 then {⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h0 ↦ by omega)
          Nat.zero_lt_one⟩} else ∅) :=
  rfl

/-- Membership characterization for `canonicalIndepDomSet n`. -/
@[simp]
lemma mem_canonicalIndepDomSet {n : ℕ} (v : Fin n) :
    v ∈ canonicalIndepDomSet n ↔ v.val % 3 = 1 ∨ (n % 3 = 1 ∧ v.val = n - 1) := by
  simp only [canonicalIndepDomSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs with h
  · simp [Fin.ext_iff, h]
  · simp [h]

private lemma card_filter_mod_three_eq_one (n : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦ v.val % 3 = 1).card = (n + 1) / 3 := by
  let A := Finset.univ.filter fun v : Fin n ↦ v.val % 3 = 1
  have hcoe : A.card = Fintype.card {v : Fin n // v ∈ A} := (Fintype.card_coe A).symm
  rw [hcoe]
  let e : Fin ((n + 1) / 3) ≃ {v : Fin n // v ∈ A} :=
    { toFun := fun j ↦ ⟨⟨3 * j.val + 1, by have hj := j.isLt; omega⟩, by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      invFun := fun v ↦ ⟨v.1.val / 3, by
        have hv1 := v.1.isLt
        have hv2 : v.1.val % 3 = 1 := (Finset.mem_filter.mp v.2).2
        omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun v ↦ Subtype.ext <| Fin.ext (by
        have hv2 : v.1.val % 3 = 1 := (Finset.mem_filter.mp v.2).2
        dsimp; omega) }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin ((n + 1) / 3))

/-- The canonical independent dominating set has cardinality `(n + 2) / 3`. -/
@[simp]
theorem card_canonicalIndepDomSet (n : ℕ) : (canonicalIndepDomSet n).card = (n + 2) / 3 := by
  unfold canonicalIndepDomSet
  split_ifs with h
  · have hdisj :
        Disjoint (Finset.univ.filter fun v : Fin n ↦ v.val % 3 = 1)
          {⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h0 ↦ by omega) Nat.zero_lt_one⟩} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      intro hmem
      have hmod := hmem.2
      dsimp at hmod
      omega
    rw [Finset.card_union_of_disjoint hdisj, card_filter_mod_three_eq_one, Finset.card_singleton]
    omega
  · rw [Finset.union_empty, card_filter_mod_three_eq_one]
    omega

/-- `canonicalIndepDomSet n` is an independent dominating set of `pathGraph n`. -/
theorem canonicalIndepDomSet_isIndepDominatingSet_pathGraph (n : ℕ) :
    (pathGraph n).IsIndepDominatingSet (canonicalIndepDomSet n : Set (Fin n)) := by
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_canonicalIndepDomSet] at hu hv
    rw [pathGraph_adj] at hadj
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    omega
  · simp only [Finset.mem_coe, mem_canonicalIndepDomSet, not_or, not_and] at hu
    have hu_lt := u.isLt
    have hmod : u.val % 3 = 0 ∨ u.val % 3 = 2 := by omega
    rcases hmod with h0 | h2
    · have hne : u.val + 1 ≠ n := fun heq ↦ hu.2 (by omega) (by omega)
      refine ⟨⟨u.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_canonicalIndepDomSet]; left; omega
      · rw [pathGraph_adj]; left; rfl
    · refine ⟨⟨u.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_canonicalIndepDomSet]; left; omega
      · rw [pathGraph_adj]; right; dsimp; omega

/-- Adjacency in `cycleGraph n` (`2 ≤ n`) splits into path adjacency and the wrap-around edge
between `0` and `n - 1`. -/
lemma cycleGraph_adj_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      (pathGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  rw [cycleGraph_adj', pathGraph_adj]
  have hu := u.isLt
  have hv := v.isLt
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    by_cases hba : b ≤ a
    · rw [Fin.sub_val_of_le hba]
      have hba' : b.val ≤ a.val := hba
      omega
    · have hab : a < b := lt_of_not_ge hba
      rw [Fin.coe_sub_iff_lt.mpr hab]
      have hab' : a.val < b.val := hab
      omega
  rw [hsub u v, hsub v u]
  tauto

/-- For `3 ≤ n`, `canonicalIndepDomSet n` is an independent dominating set of `cycleGraph n`. -/
theorem canonicalIndepDomSet_isIndepDominatingSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsIndepDominatingSet (canonicalIndepDomSet n : Set (Fin n)) := by
  have hpath := canonicalIndepDomSet_isIndepDominatingSet_pathGraph n
  refine ⟨fun u hu v hv hne hadj ↦ ?_, hpath.isDominatingSet.of_le pathGraph_le_cycleGraph⟩
  rw [cycleGraph_adj_iff (by omega)] at hadj
  rcases hadj with hp | ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
  · exact hpath.isIndepSet hu hv hne hp
  · simp only [Finset.mem_coe, mem_canonicalIndepDomSet] at hu
    omega
  · simp only [Finset.mem_coe, mem_canonicalIndepDomSet] at hv
    omega

private lemma nat_add_two_div_three_eq_ceil (n : ℕ) :
    (n + 2) / 3 = Nat.ceil ((n : ℚ) / 3) := by
  refine le_antisymm ?_ ?_
  · have hle : (n : ℚ) / 3 ≤ (Nat.ceil ((n : ℚ) / 3) : ℚ) := Nat.le_ceil _
    have hmul : (n : ℚ) ≤ (3 * Nat.ceil ((n : ℚ) / 3) : ℕ) := by push_cast; linarith
    have hnat : n ≤ 3 * Nat.ceil ((n : ℚ) / 3) := Nat.cast_le.mp hmul
    omega
  · rw [Nat.ceil_le]
    have hnat : (n : ℚ) ≤ (3 * ((n + 2) / 3) : ℕ) :=
      Nat.cast_le.mpr (by omega : n ≤ 3 * ((n + 2) / 3))
    push_cast at hnat
    linarith

/-- The independent domination number of the `n`-path `pathGraph n` equals `(n + 2) / 3` for all
`n : ℕ`. -/
theorem indepDominationNumber_pathGraph (n : ℕ) :
    (pathGraph n).indepDominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · exact (indepDominationNumber_le_of_isIndepDominatingSet
      (canonicalIndepDomSet_isIndepDominatingSet_pathGraph n)).trans_eq
      (card_canonicalIndepDomSet n)
  · have hberge := (pathGraph n).card_le_indepDominationNumber_mul_one_add_maxDegree
    have hdeg := pathGraph_maxDegree_le n
    rw [Fintype.card_fin] at hberge
    have hmul : n ≤ (pathGraph n).indepDominationNumber * 3 :=
      hberge.trans (Nat.mul_le_mul_left _ (by omega))
    omega

/-- Ceiling formula for the independent domination number of `pathGraph n`:
$i(P_n) = \lceil n / 3 \rceil$. -/
theorem indepDominationNumber_pathGraph_ceil (n : ℕ) :
    (pathGraph n).indepDominationNumber = Nat.ceil ((n : ℚ) / 3) :=
  (indepDominationNumber_pathGraph n).trans (nat_add_two_div_three_eq_ceil n)

/-- The independent domination number of the `n`-cycle `cycleGraph n` equals `(n + 2) / 3` for all
`3 ≤ n`. -/
theorem indepDominationNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).indepDominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · exact (indepDominationNumber_le_of_isIndepDominatingSet
      (canonicalIndepDomSet_isIndepDominatingSet_cycleGraph hn)).trans_eq
      (card_canonicalIndepDomSet n)
  · have hberge := (cycleGraph n).card_le_indepDominationNumber_mul_one_add_maxDegree
    have hdeg := cycleGraph_maxDegree hn
    rw [Fintype.card_fin, hdeg] at hberge
    omega

/-- Ceiling formula for the independent domination number of `cycleGraph n`:
$i(C_n) = \lceil n / 3 \rceil$ for `3 ≤ n`. -/
theorem indepDominationNumber_cycleGraph_ceil {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).indepDominationNumber = Nat.ceil ((n : ℚ) / 3) :=
  (indepDominationNumber_cycleGraph hn).trans (nat_add_two_div_three_eq_ceil n)

end Lemma21

/-! ### 2. Sorted Vertex Lists and Inverse Builder -/

section SortedVals

/-- The strictly increasing list of natural-number vertex indices belonging to `S : Finset (Fin n)`.
-/
def sortedVals {n : ℕ} (S : Finset (Fin n)) : List ℕ :=
  (S.sort (· ≤ ·)).map Fin.val

lemma sortedVals_def {n : ℕ} (S : Finset (Fin n)) :
    sortedVals S = (S.sort (· ≤ ·)).map Fin.val :=
  rfl

/-- The length of `sortedVals S` equals the cardinality of `S`. -/
@[simp]
theorem sortedVals_length {n : ℕ} (S : Finset (Fin n)) :
    (sortedVals S).length = S.card := by
  simp [sortedVals]

/-- Membership of a natural number `x` in `sortedVals S`. -/
theorem mem_sortedVals {n : ℕ} (S : Finset (Fin n)) (x : ℕ) :
    x ∈ sortedVals S ↔ ∃ v ∈ S, v.val = x := by
  simp [sortedVals]

/-- Membership of `v.val` in `sortedVals S` coincides with `v ∈ S`. -/
theorem mem_sortedVals_val {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    v.val ∈ sortedVals S ↔ v ∈ S := by
  rw [mem_sortedVals]
  exact ⟨fun ⟨w, hw, hvw⟩ ↦ (Fin.ext hvw) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- Every entry of `sortedVals S` is strictly less than `n`. -/
theorem sortedVals_lt {n : ℕ} (S : Finset (Fin n)) {x : ℕ} (hx : x ∈ sortedVals S) :
    x < n := by
  obtain ⟨v, _, rfl⟩ := (mem_sortedVals S x).mp hx
  exact v.isLt

/-- The list `sortedVals S` is strictly sorted (`List.SortedLT`). -/
theorem sortedVals_sortedLT {n : ℕ} (S : Finset (Fin n)) :
    (sortedVals S).SortedLT :=
  Fin.val_strictMono.sortedLT_listMap.mpr (S.sortedLT_sort)

/-- `sortedVals S` is strictly increasing in its index. -/
theorem sortedVals_strictlyIncreasing {n : ℕ} (S : Finset (Fin n)) {i j : ℕ}
    (hi : i < (sortedVals S).length) (hj : j < (sortedVals S).length) (hij : i < j) :
    (sortedVals S)[i] < (sortedVals S)[j] :=
  List.sortedLT_iff_getElem_lt_getElem_of_lt.mp (sortedVals_sortedLT S) hij

/-- `sortedVals S` is monotone in its index. -/
theorem sortedVals_le_of_le {n : ℕ} (S : Finset (Fin n)) {i j : ℕ}
    (hi : i < (sortedVals S).length) (hj : j < (sortedVals S).length) (hij : i ≤ j) :
    (sortedVals S)[i] ≤ (sortedVals S)[j] := by
  rcases Nat.lt_or_eq_of_le hij with hlt | rfl
  · exact le_of_lt (sortedVals_strictlyIncreasing S hi hj hlt)
  · exact le_rfl

/-- `sortedVals` is injective on `Finset (Fin n)`. -/
theorem sortedVals_inj {n : ℕ} {S T : Finset (Fin n)}
    (h : sortedVals S = sortedVals T) : S = T := by
  ext v
  rw [← mem_sortedVals_val S v, ← mem_sortedVals_val T v, h]

/-- Inverse builder sending a bounded list `L` of vertex indices to a `Finset (Fin n)`. -/
def finsetOfSortedVals {n : ℕ} (L : List ℕ) (hL : ∀ x ∈ L, x < n) : Finset (Fin n) :=
  (L.pmap (fun x hx ↦ (⟨x, hx⟩ : Fin n)) hL).toFinset

/-- Membership characterization for `finsetOfSortedVals L hL`. -/
@[simp]
theorem mem_finsetOfSortedVals {n : ℕ} (L : List ℕ) (hL : ∀ x ∈ L, x < n) (v : Fin n) :
    v ∈ finsetOfSortedVals L hL ↔ v.val ∈ L := by
  simp only [finsetOfSortedVals, List.mem_toFinset, List.mem_pmap]
  constructor
  · rintro ⟨x, hxL, rfl⟩
    exact hxL
  · intro hv
    exact ⟨v.val, hv, rfl⟩

/-- If `L` is strictly sorted, `finsetOfSortedVals L hL` has cardinality `L.length`. -/
theorem card_finsetOfSortedVals {n : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x < n) (hInc : L.SortedLT) :
    (finsetOfSortedVals L hL).card = L.length := by
  have hnodup : (L.pmap (fun x hx ↦ (⟨x, hx⟩ : Fin n)) hL).Nodup :=
    hInc.nodup.pmap fun _ _ _ _ h ↦ congrArg Fin.val h
  rw [finsetOfSortedVals, List.toFinset_card_of_nodup hnodup, List.length_pmap]

/-- Round-trip property: `sortedVals (finsetOfSortedVals L hL) = L` whenever `L` is strictly
sorted. -/
theorem sortedVals_finsetOfSortedVals {n : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x < n)
    (hInc : L.SortedLT) : sortedVals (finsetOfSortedVals L hL) = L := by
  refine List.Subset.antisymm_of_sortedLT ?_ ?_ (sortedVals_sortedLT _) hInc
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := (mem_sortedVals _ x).mp hx
    exact (mem_finsetOfSortedVals L hL v).mp hv
  · intro x hx
    exact (mem_sortedVals _ x).mpr ⟨⟨x, hL x hx⟩, (mem_finsetOfSortedVals L hL _).mpr hx, rfl⟩

/-- Adjacent strict inequality on list entries implies `List.SortedLT`. -/
theorem sortedLT_of_succ_lt :
    ∀ {L : List ℕ}, (∀ i (hi : i + 1 < L.length), L[i] < L[i + 1]) → L.SortedLT
  | [], _ => List.sortedLT_nil
  | [a], _ => List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩
  | a :: b :: rest, h => by
    have hab : a < b := h 0 (by simp)
    have hrest : (b :: rest).SortedLT := sortedLT_of_succ_lt fun i hi ↦ by
      have hi' : i + 1 + 1 < (a :: b :: rest).length := by simp at hi ⊢; omega
      exact h (i + 1) hi'
    refine List.sortedLT_cons.mpr ⟨fun y hy ↦ ?_, hrest⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hab
    · exact lt_trans hab ((List.sortedLT_cons.mp hrest).1 y hy')

/-- Round-trip property for lists verified strictly increasing via adjacent entries `L[i] < L[i+1]`.
-/
theorem sortedVals_finsetOfSortedVals_of_succ_lt {n : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x < n)
    (h : ∀ i (hi : i + 1 < L.length), L[i] < L[i + 1]) :
    sortedVals (finsetOfSortedVals L hL) = L :=
  sortedVals_finsetOfSortedVals hL (sortedLT_of_succ_lt h)

end SortedVals

/-! ### 3. Gap Characterizations of Independent Dominating Sets on Paths and Cycles -/

section GapCharacterizations

private lemma exists_gap_interval :
    ∀ {L : List ℕ}, L.SortedLT → (hpos : 0 < L.length) → ∀ {x : ℕ}, x ∉ L →
      L[0] ≤ x → x ≤ L[L.length - 1] →
      ∃ i, ∃ (_hi : i + 1 < L.length), L[i] < x ∧ x < L[i + 1]
  | [], _, hpos, _, _, _, _ => by simp at hpos
  | [a], _, _, x, hx, hlo, hhi => by
    simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hlo hhi
    have hax : x = a := by omega
    exact absurd (hax ▸ List.mem_singleton_self a) hx
  | a :: b :: rest, hsort, _, x, hx, hlo, hhi => by
    have hxa : x ≠ a := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hax : a < x := by
      simp only [List.getElem_cons_zero] at hlo
      omega
    by_cases hxb : x < b
    · exact ⟨0, by simp, hax, hxb⟩
    · have hbx : b ≤ x := Nat.le_of_not_lt hxb
      have hrest_sort : (b :: rest).SortedLT := (List.sortedLT_cons.mp hsort).2
      have hmem : x ∉ b :: rest := fun hm ↦ hx (List.mem_cons_of_mem a hm)
      have hhi' : x ≤ (b :: rest)[(b :: rest).length - 1] := by simpa using hhi
      obtain ⟨j, hj, h1, h2⟩ := exists_gap_interval hrest_sort (by simp) hmem hbx hhi'
      exact ⟨j + 1, by simpa using hj, h1, h2⟩

private lemma not_mem_of_strictly_between {n : ℕ} (S : Finset (Fin n)) {i : ℕ}
    (hi : i + 1 < (sortedVals S).length) {x : ℕ}
    (h1 : (sortedVals S)[i] < x) (h2 : x < (sortedVals S)[i + 1]) :
    x ∉ sortedVals S := by
  intro hx
  obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hx
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hlt := sortedVals_strictlyIncreasing S hj (by omega) hji
    rw [hval] at hlt
    omega
  · omega
  · have hij' : i + 1 ≤ j := hij
    have hle := sortedVals_le_of_le S hi hj hij'
    rw [hval] at hle
    omega

private lemma pathGraph_indep_of_gap {n : ℕ} (S : Finset (Fin n))
    (hstep : ∀ i (hi : i + 1 < (sortedVals S).length),
      (sortedVals S)[i] + 2 ≤ (sortedVals S)[i + 1]) :
    (pathGraph n).IsIndepSet (S : Set (Fin n)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, ← mem_sortedVals_val] at hu hv
  obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
  rw [pathGraph_adj] at hadj
  rcases hadj with huv | hvu
  · have hij : i < j := by
      by_contra hji
      have hle := sortedVals_le_of_le S hj hi (Nat.le_of_not_lt hji)
      omega
    have hstep_i := hstep i (by omega)
    have hle := sortedVals_le_of_le S (by omega : i + 1 < (sortedVals S).length) hj (by omega)
    omega
  · have hji : j < i := by
      by_contra hij
      have hle := sortedVals_le_of_le S hi hj (Nat.le_of_not_lt hij)
      omega
    have hstep_j := hstep j (by omega)
    have hle := sortedVals_le_of_le S (by omega : j + 1 < (sortedVals S).length) hi (by omega)
    omega

private lemma pathGraph_interior_dom {n : ℕ} (S : Finset (Fin n))
    (hpos : 0 < (sortedVals S).length)
    (hstep : ∀ i (hi : i + 1 < (sortedVals S).length),
      (sortedVals S)[i + 1] ≤ (sortedVals S)[i] + 3)
    {u : Fin n} (hu : u ∉ S)
    (hlo : (sortedVals S)[0] ≤ u.val) (hhi : u.val ≤ (sortedVals S)[(sortedVals S).length - 1]) :
    ∃ v ∈ S, (pathGraph n).Adj u v := by
  have huL : u.val ∉ sortedVals S := fun hm ↦ hu ((mem_sortedVals_val S u).mp hm)
  obtain ⟨i, hi, h1, h2⟩ := exists_gap_interval (sortedVals_sortedLT S) hpos huL hlo hhi
  have h3 := hstep i hi
  have hlt1 : (sortedVals S)[i] < n := sortedVals_lt S (List.getElem_mem _)
  have hlt2 : (sortedVals S)[i + 1] < n := sortedVals_lt S (List.getElem_mem _)
  have hmem1 : ⟨(sortedVals S)[i], hlt1⟩ ∈ S :=
    (mem_sortedVals_val S ⟨(sortedVals S)[i], hlt1⟩).mp (List.getElem_mem _)
  have hmem2 : ⟨(sortedVals S)[i + 1], hlt2⟩ ∈ S :=
    (mem_sortedVals_val S ⟨(sortedVals S)[i + 1], hlt2⟩).mp (List.getElem_mem _)
  rcases show u.val = (sortedVals S)[i] + 1 ∨ u.val + 1 = (sortedVals S)[i + 1] by omega with
    hleft | hright
  · exact ⟨⟨(sortedVals S)[i], hlt1⟩, hmem1, (pathGraph_adj).mpr (Or.inr hleft.symm)⟩
  · exact ⟨⟨(sortedVals S)[i + 1], hlt2⟩, hmem2, (pathGraph_adj).mpr (Or.inl hright)⟩

/-- Sorted-vertex gap characterization of independent dominating sets in `pathGraph n` (`1 ≤ n`).
-/
theorem isIndepDominatingSet_pathGraph_iff_sortedVals {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    (pathGraph n).IsIndepDominatingSet (S : Set (Fin n)) ↔
      ∃ hpos : 0 < (sortedVals S).length,
        (sortedVals S)[0] ≤ 1 ∧ n - 2 ≤ (sortedVals S)[(sortedVals S).length - 1] ∧
        ∀ i (hi : i + 1 < (sortedVals S).length),
          (sortedVals S)[i] + 2 ≤ (sortedVals S)[i + 1] ∧
            (sortedVals S)[i + 1] ≤ (sortedVals S)[i] + 3 := by
  constructor
  · intro hS
    have hneFin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hnonempty : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.coe_empty, isIndepDominatingSet_empty_iff] at hS
      exact (not_isEmpty_of_nonempty (Fin n)) hS
    have hpos : 0 < (sortedVals S).length := by rw [sortedVals_length]; exact hnonempty.card_pos
    refine ⟨hpos, ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
    · by_contra hgt
      have hge2 : 2 ≤ (sortedVals S)[0] := by omega
      have hu0 : ⟨0, hn⟩ ∉ S := fun hm ↦ by
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((mem_sortedVals_val S ⟨0, hn⟩).mpr hm)
        have hle := sortedVals_le_of_le S hpos hj (Nat.zero_le j)
        dsimp at hjv
        omega
      obtain ⟨v, hvS, hadj⟩ := hS.isDominatingSet ⟨0, hn⟩ hu0
      rw [pathGraph_adj] at hadj
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((mem_sortedVals_val S v).mpr hvS)
      have hle := sortedVals_le_of_le S hpos hj (Nat.zero_le j)
      dsimp at hadj
      omega
    · by_contra hlt
      have hlt_last : (sortedVals S)[(sortedVals S).length - 1] < n - 2 := by omega
      have hu1 : ⟨n - 1, by omega⟩ ∉ S := fun hm ↦ by
        obtain ⟨j, hj, hjv⟩ :=
          List.getElem_of_mem ((mem_sortedVals_val S ⟨n - 1, by omega⟩).mpr hm)
        have hle := sortedVals_le_of_le S hj (Nat.sub_lt hpos Nat.zero_lt_one) (by omega)
        dsimp at hjv
        omega
      obtain ⟨v, hvS, hadj⟩ := hS.isDominatingSet ⟨n - 1, by omega⟩ hu1
      rw [pathGraph_adj] at hadj
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((mem_sortedVals_val S v).mpr hvS)
      have hle := sortedVals_le_of_le S hj (Nat.sub_lt hpos Nat.zero_lt_one) (by omega)
      have hv_lt := v.isLt
      dsimp at hadj
      omega
    · have hlt_inc := sortedVals_strictlyIncreasing S (by omega) hi (Nat.lt_succ_self i)
      by_contra hnot
      have heq : (sortedVals S)[i + 1] = (sortedVals S)[i] + 1 := by omega
      have hlt_i : (sortedVals S)[i] < n := sortedVals_lt S (List.getElem_mem _)
      have hlt_s : (sortedVals S)[i + 1] < n := sortedVals_lt S (List.getElem_mem _)
      have ha : ⟨(sortedVals S)[i], hlt_i⟩ ∈ S :=
        (mem_sortedVals_val S _).mp (List.getElem_mem _)
      have hb : ⟨(sortedVals S)[i + 1], hlt_s⟩ ∈ S :=
        (mem_sortedVals_val S _).mp (List.getElem_mem _)
      have hne : (⟨(sortedVals S)[i], hlt_i⟩ : Fin n) ≠ ⟨(sortedVals S)[i + 1], hlt_s⟩ := by
        simp [Fin.ext_iff, heq]
      exact hS.isIndepSet ha hb hne (pathGraph_adj.mpr (Or.inl heq.symm))
    · by_contra hgt
      have hlt_s : (sortedVals S)[i + 1] < n := sortedVals_lt S (List.getElem_mem _)
      let u : Fin n := ⟨(sortedVals S)[i] + 2, by omega⟩
      have huS : u ∉ S := fun hm ↦
        not_mem_of_strictly_between S hi (by dsimp [u]; omega) (by dsimp [u]; omega)
          ((mem_sortedVals_val S u).mpr hm)
      obtain ⟨v, hvS, hadj⟩ := hS.isDominatingSet u huS
      rw [pathGraph_adj] at hadj
      have hv_mem : v.val ∈ sortedVals S := (mem_sortedVals_val S v).mpr hvS
      exact not_mem_of_strictly_between S hi (by dsimp [u] at hadj; omega)
        (by dsimp [u] at hadj; omega) hv_mem
  · rintro ⟨hpos, hfirst, hlast, hstep⟩
    refine ⟨pathGraph_indep_of_gap S fun i hi ↦ (hstep i hi).1, fun u hu ↦ ?_⟩
    simp only [Finset.mem_coe] at hu
    by_cases hlt0 : u.val < (sortedVals S)[0]
    · have hu0 : u.val = 0 ∧ (sortedVals S)[0] = 1 := by omega
      have h1_lt : 1 < n := by
        have := sortedVals_lt S (List.getElem_mem (l := sortedVals S) (n := 0) hpos)
        omega
      have h1_mem : (⟨1, h1_lt⟩ : Fin n) ∈ S := (mem_sortedVals_val S ⟨1, h1_lt⟩).mp (by
        change 1 ∈ sortedVals S; rw [← hu0.2]; exact List.getElem_mem _)
      refine ⟨⟨1, h1_lt⟩, h1_mem, pathGraph_adj.mpr (Or.inl (by dsimp; omega))⟩
    · by_cases hgtlast : (sortedVals S)[(sortedVals S).length - 1] < u.val
      · have hlast_lt := sortedVals_lt S
          (List.getElem_mem (l := sortedVals S) (n := (sortedVals S).length - 1)
            (Nat.sub_lt hpos Nat.zero_lt_one))
        have hu_lt := u.isLt
        have hu_eq : (sortedVals S)[(sortedVals S).length - 1] = n - 2 ∧ u.val = n - 1 := by omega
        have hn2_mem : (⟨n - 2, by omega⟩ : Fin n) ∈ S :=
          (mem_sortedVals_val S ⟨n - 2, by omega⟩).mp (by
            change n - 2 ∈ sortedVals S; rw [← hu_eq.1]; exact List.getElem_mem _)
        refine ⟨⟨n - 2, by omega⟩, hn2_mem, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
      · exact pathGraph_interior_dom S hpos (fun i hi ↦ (hstep i hi).2) hu
          (Nat.le_of_not_lt hlt0) (Nat.le_of_not_lt hgtlast)

/-- Sorted-vertex gap characterization of independent dominating sets in `cycleGraph n` (`3 ≤ n`).
-/
theorem isIndepDominatingSet_cycleGraph_iff_sortedVals {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (cycleGraph n).IsIndepDominatingSet (S : Set (Fin n)) ↔
      ∃ hpos : 0 < (sortedVals S).length,
        (∀ i (hi : i + 1 < (sortedVals S).length),
          (sortedVals S)[i] + 2 ≤ (sortedVals S)[i + 1] ∧
            (sortedVals S)[i + 1] ≤ (sortedVals S)[i] + 3) ∧
        1 ≤ (sortedVals S)[0] + (n - 1 - (sortedVals S)[(sortedVals S).length - 1]) ∧
        (sortedVals S)[0] + (n - 1 - (sortedVals S)[(sortedVals S).length - 1]) ≤ 2 := by
  constructor
  · intro hS
    have hneFin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hnonempty : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.coe_empty, isIndepDominatingSet_empty_iff] at hS
      exact (not_isEmpty_of_nonempty (Fin n)) hS
    have hpos : 0 < (sortedVals S).length := by rw [sortedVals_length]; exact hnonempty.card_pos
    have hlast_lt : (sortedVals S)[(sortedVals S).length - 1] < n :=
      sortedVals_lt S (List.getElem_mem _)
    have h0_le_last : (sortedVals S)[0] ≤ (sortedVals S)[(sortedVals S).length - 1] :=
      sortedVals_le_of_le S hpos (Nat.sub_lt hpos Nat.zero_lt_one) (Nat.zero_le _)
    refine ⟨hpos, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · have hlt_inc := sortedVals_strictlyIncreasing S (by omega) hi (Nat.lt_succ_self i)
      by_contra hnot
      have heq : (sortedVals S)[i + 1] = (sortedVals S)[i] + 1 := by omega
      have hlt_i : (sortedVals S)[i] < n := sortedVals_lt S (List.getElem_mem _)
      have hlt_s : (sortedVals S)[i + 1] < n := sortedVals_lt S (List.getElem_mem _)
      have ha : ⟨(sortedVals S)[i], hlt_i⟩ ∈ S :=
        (mem_sortedVals_val S _).mp (List.getElem_mem _)
      have hb : ⟨(sortedVals S)[i + 1], hlt_s⟩ ∈ S :=
        (mem_sortedVals_val S _).mp (List.getElem_mem _)
      have hne : (⟨(sortedVals S)[i], hlt_i⟩ : Fin n) ≠ ⟨(sortedVals S)[i + 1], hlt_s⟩ := by
        simp [Fin.ext_iff, heq]
      exact hS.isIndepSet ha hb hne
        (pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl heq.symm)))
    · by_contra hgt
      have hlt_s : (sortedVals S)[i + 1] < n := sortedVals_lt S (List.getElem_mem _)
      let u : Fin n := ⟨(sortedVals S)[i] + 2, by omega⟩
      have huS : u ∉ S := fun hm ↦
        not_mem_of_strictly_between S hi (by dsimp [u]; omega) (by dsimp [u]; omega)
          ((mem_sortedVals_val S u).mpr hm)
      obtain ⟨v, hvS, hadj⟩ := hS.isDominatingSet u huS
      rw [cycleGraph_adj_iff (by omega)] at hadj
      have hv_mem : v.val ∈ sortedVals S := (mem_sortedVals_val S v).mpr hvS
      rcases hadj with hp | ⟨hu0, _⟩ | ⟨_, hu1⟩
      · rw [pathGraph_adj] at hp
        exact not_mem_of_strictly_between S hi (by dsimp [u] at hp; omega)
          (by dsimp [u] at hp; omega) hv_mem
      · dsimp [u] at hu0; omega
      · dsimp [u] at hu1; omega
    · by_contra hwrap0
      have hzero : (sortedVals S)[0] = 0 := by omega
      have hlast : (sortedVals S)[(sortedVals S).length - 1] = n - 1 := by omega
      have ha : (⟨0, by omega⟩ : Fin n) ∈ S := (mem_sortedVals_val S _).mp (by
        change 0 ∈ sortedVals S; rw [← hzero]; exact List.getElem_mem _)
      have hb : (⟨n - 1, by omega⟩ : Fin n) ∈ S := (mem_sortedVals_val S _).mp (by
        change n - 1 ∈ sortedVals S; rw [← hlast]; exact List.getElem_mem _)
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      exact hS.isIndepSet ha hb hne
        ((cycleGraph_adj_iff (by omega)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · by_contra hwrap3
      have hge3 : 3 ≤ (sortedVals S)[0] + (n - 1 - (sortedVals S)[(sortedVals S).length - 1]) := by
        omega
      let a := (sortedVals S)[(sortedVals S).length - 1]
      let b := (sortedVals S)[0]
      have ha_eq : a = (sortedVals S)[(sortedVals S).length - 1] := rfl
      have hb_eq : b = (sortedVals S)[0] := rfl
      have hbounds : ∀ v ∈ S, b ≤ v.val ∧ v.val ≤ a := fun v hv ↦ by
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((mem_sortedVals_val S v).mpr hv)
        exact ⟨hjv ▸ sortedVals_le_of_le S hpos hj (Nat.zero_le j),
          hjv ▸ sortedVals_le_of_le S hj (Nat.sub_lt hpos Nat.zero_lt_one) (by omega)⟩
      let u : Fin n := ⟨(a + 2) % n, Nat.mod_lt _ (by omega)⟩
      have hu_val : (a + 2 < n → u.val = a + 2) ∧ (a = n - 2 → u.val = 0) ∧
          (a = n - 1 → u.val = 1) := by
        refine ⟨fun h ↦ Nat.mod_eq_of_lt h, fun h ↦ ?_, fun h ↦ ?_⟩
        · dsimp [u]; rw [h, show n - 2 + 2 = n by omega, Nat.mod_self]
        · dsimp [u]; rw [h, show n - 1 + 2 = n + 1 by omega]
          simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      have huS : u ∉ S := fun hm ↦ by
        have hbnd := hbounds u hm
        omega
      obtain ⟨v, hvS, hadj⟩ := hS.isDominatingSet u huS
      rw [cycleGraph_adj_iff (by omega), pathGraph_adj] at hadj
      have hbnd := hbounds v hvS
      omega
  · rintro ⟨hpos, hstep, hwrap1, hwrap2⟩
    have hlast_lt : (sortedVals S)[(sortedVals S).length - 1] < n :=
      sortedVals_lt S (List.getElem_mem _)
    have h0_le_last : (sortedVals S)[0] ≤ (sortedVals S)[(sortedVals S).length - 1] :=
      sortedVals_le_of_le S hpos (Nat.sub_lt hpos Nat.zero_lt_one) (Nat.zero_le _)
    refine ⟨fun u hu v hv hne hadj ↦ ?_, fun u hu ↦ ?_⟩
    · rw [cycleGraph_adj_iff (by omega)] at hadj
      rcases hadj with hp | ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
      · exact pathGraph_indep_of_gap S (fun i hi ↦ (hstep i hi).1) hu hv hne hp
      · obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem ((mem_sortedVals_val S u).mpr hu)
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((mem_sortedVals_val S v).mpr hv)
        have h0 : (sortedVals S)[0] = 0 := by
          have := sortedVals_le_of_le S hpos hi (Nat.zero_le i); omega
        have hl : (sortedVals S)[(sortedVals S).length - 1] = n - 1 := by
          have := sortedVals_le_of_le S hj (Nat.sub_lt hpos Nat.zero_lt_one) (by omega); omega
        omega
      · obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem ((mem_sortedVals_val S u).mpr hu)
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((mem_sortedVals_val S v).mpr hv)
        have h0 : (sortedVals S)[0] = 0 := by
          have := sortedVals_le_of_le S hpos hj (Nat.zero_le j); omega
        have hl : (sortedVals S)[(sortedVals S).length - 1] = n - 1 := by
          have := sortedVals_le_of_le S hi (Nat.sub_lt hpos Nat.zero_lt_one) (by omega); omega
        omega
    · simp only [Finset.mem_coe] at hu
      by_cases hlt0 : u.val < (sortedVals S)[0]
      · have h0_le2 : (sortedVals S)[0] ≤ 2 := by omega
        rcases show u.val + 1 = (sortedVals S)[0] ∨ (u.val = 0 ∧ (sortedVals S)[0] = 2) by
            omega with hnext | ⟨hu0, h0_2⟩
        · have h0_lt : (sortedVals S)[0] < n := sortedVals_lt S (List.getElem_mem _)
          refine ⟨⟨(sortedVals S)[0], h0_lt⟩, (mem_sortedVals_val S _).mp (List.getElem_mem _),
            pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl hnext))⟩
        · have hlast_eq : (sortedVals S)[(sortedVals S).length - 1] = n - 1 := by omega
          have hn1_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ S := (mem_sortedVals_val S _).mp (by
            change n - 1 ∈ sortedVals S; rw [← hlast_eq]; exact List.getElem_mem _)
          refine ⟨⟨n - 1, by omega⟩, hn1_mem,
            (cycleGraph_adj_iff (by omega)).mpr (Or.inr (Or.inl ⟨hu0, rfl⟩))⟩
      · by_cases hgtlast : (sortedVals S)[(sortedVals S).length - 1] < u.val
        · have hu_lt := u.isLt
          rcases show (sortedVals S)[(sortedVals S).length - 1] + 1 = u.val ∨
              (u.val = n - 1 ∧ (sortedVals S)[(sortedVals S).length - 1] = n - 3) by omega with
              hprev | ⟨hun1, hlast_3⟩
          · refine ⟨⟨(sortedVals S)[(sortedVals S).length - 1], hlast_lt⟩,
              (mem_sortedVals_val S _).mp (List.getElem_mem _),
              pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inr hprev))⟩
          · have h0_eq : (sortedVals S)[0] = 0 := by omega
            have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S := (mem_sortedVals_val S _).mp (by
              change 0 ∈ sortedVals S; rw [← h0_eq]; exact List.getElem_mem _)
            refine ⟨⟨0, by omega⟩, h0_mem,
              (cycleGraph_adj_iff (by omega)).mpr (Or.inr (Or.inr ⟨rfl, hun1⟩))⟩
        · obtain ⟨v, hvS, hadj⟩ := pathGraph_interior_dom S hpos (fun i hi ↦ (hstep i hi).2) hu
            (Nat.le_of_not_lt hlt0) (Nat.le_of_not_lt hgtlast)
          exact ⟨v, hvS, pathGraph_le_cycleGraph hadj⟩

end GapCharacterizations

end Papers.arxiv_2303_08190
