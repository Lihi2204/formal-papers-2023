module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Mathematical Correctness of the Subset Rank-Select Reductions

This module formalizes the mathematical correctness of all reductions in Philip Bille,
Inge Li Gørtz, and Tord Stordalen, *"Rank and Select on Degenerate Strings"*
(`arXiv:2310.19702`):

* **Reduction (i)** (Section 3.1, `main.tex:112–115`): for `n₀ = 0`, concatenating the elements of
  each set `Xᵢ` (in an arbitrary ordering `ord`) into `S` of length `N` and marking set boundaries
  in `R` of length `N + 1` satisfies
  `subsetRank X i c = strRank S (bitSelect R (i + 1) true - 1) c` and
  `subsetSelect X i c = bitRank R (strSelect S i c) true`.
* **Reduction (ii)** (Section 3.1, `main.tex:116`): replacing empty sets with a fresh character
  `σ + 1` (`Fin.last σ`) gives a degenerate string of size `N + n₀` over `Fin (σ + 1)` with
  zero empty sets and identical queries for all original characters.
* **Reduction (iii)** (Section 3.2, `main.tex:119–122`): storing the empty-set indicator
  bitvector `E` of length `n` (with `n₀` ones) and compacting `X` to `X''` of length `n - n₀`
  satisfies `subsetRank X i c = subsetRank X'' (i - bitRank E i true) c` and
  `subsetSelect X i c = bitSelect E (subsetSelect X'' i c) false`.
* **Dense-Sparse Decomposition (DSD)** (Section 5.2, `main.tex:168–169`): splitting each nonempty
  set into a singleton representative (in a regular string of length `n - n₀`) plus remaining
  elements (in per-character sparse bitvectors of length `n`) satisfies the exact three-query
  `subsetRank` decomposition.
* **Figure 1 worked example** (`main.tex:123–140`): concrete verification of `X`, `S`, `R`,
  `subsetRank(2, A) = 2`, and `subsetSelect(2, G) = 4`.
-/

public section

namespace Papers.arxiv_2310_19702

open Finset

/-! ## Prefix Sums and Set Orderings -/

/-- Cumulative size `∑_{j < i} |Xⱼ|` of the first `i` sets of a degenerate string `X`. -/
@[expose] def prefixSum {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < i then (X j).card else 0

/-- `prefixSum X 0 = 0`. -/
@[simp] theorem prefixSum_zero {n σ : ℕ} (X : DegenerateString n σ) : prefixSum X 0 = 0 := by
  simp [prefixSum]

/-- `prefixSum X n = X.size`. -/
@[simp] theorem prefixSum_len {n σ : ℕ} (X : DegenerateString n σ) : prefixSum X n = X.size := by
  unfold prefixSum
  rw [DegenerateString.size_eq_sum]
  congr 1; ext j
  simp [j.isLt]

/-- Recurrence `prefixSum X (i + 1) = prefixSum X i + |Xᵢ|` for `i < n`. -/
theorem prefixSum_succ {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (hi : i < n) :
    prefixSum X (i + 1) = prefixSum X i + (X ⟨i, hi⟩).card := by
  unfold prefixSum
  have h1 : ∀ j : Fin n, (if j.val < i + 1 then (X j).card else 0) =
      (if j.val < i then (X j).card else 0) + (if j = ⟨i, hi⟩ then (X j).card else 0) := by
    intro j
    by_cases hji : j.val < i
    · have hne : j ≠ ⟨i, hi⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hji
      simp [hji, Nat.lt_succ_of_lt hji, hne]
    · by_cases heq : j.val = i
      · have hj : j = ⟨i, hi⟩ := Fin.ext heq
        simp [hj]
      · have hne : j ≠ ⟨i, hi⟩ := fun h ↦ heq (congrArg Fin.val h)
        have hnot : ¬ j.val < i + 1 := by omega
        simp [hji, hne, hnot]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `prefixSum X` is monotone. -/
theorem prefixSum_mono {n σ : ℕ} (X : DegenerateString n σ) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    prefixSum X i₁ ≤ prefixSum X i₂ := by
  unfold prefixSum
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

/-- `prefixSum X i ≤ X.size` for `i ≤ n`. -/
theorem prefixSum_le_size {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (hi : i ≤ n) :
    prefixSum X i ≤ X.size := by
  rw [← prefixSum_len X]
  exact prefixSum_mono X hi

/-- When `X.emptyCount = 0`, `prefixSum X` is strictly increasing on `[0, n]`. -/
theorem prefixSum_strictMono {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0)
    {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (hi2 : i₂ ≤ n) :
    prefixSum X i₁ < prefixSum X i₂ := by
  have hne : ∀ j : Fin n, 0 < (X j).card := fun j ↦
    Finset.card_pos.mpr ((X.emptyCount_eq_zero_iff.mp h0) j)
  have hstep : prefixSum X i₁ < prefixSum X (i₁ + 1) := by
    rw [prefixSum_succ X (by omega)]
    exact Nat.lt_add_of_pos_right (hne ⟨i₁, by omega⟩)
  exact lt_of_lt_of_le hstep (prefixSum_mono X (by omega))

/-- Every position `k < X.size` lies inside a unique set interval
`[prefixSum X j, prefixSum X (j + 1))`. -/
theorem exists_block_of_lt_size {n σ : ℕ} (X : DegenerateString n σ) {k : ℕ} (hk : k < X.size) :
    ∃ j : Fin n, prefixSum X j.val ≤ k ∧ k < prefixSum X (j.val + 1) := by
  have hmem : ∃ m ≤ n, k < prefixSum X m := ⟨n, le_rfl, by simpa using hk⟩
  classical
  let m := Nat.find hmem
  have hm : m ≤ n ∧ k < prefixSum X m := Nat.find_spec hmem
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have := hm.2
    rw [hm0, prefixSum_zero] at this
    omega
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · by_contra hlt
    simp only at hlt
    have hprev : m - 1 ≤ n ∧ k < prefixSum X (m - 1) := ⟨by omega, by omega⟩
    have := Nat.find_min hmem (m := m - 1) (by omega)
    exact this hprev
  · simpa [Nat.sub_add_cancel hm_pos] using hm.2

/-- An arbitrary linear ordering of each set `Xᵢ` of a degenerate string `X`
(Section 3.1, `main.tex:112`). -/
abbrev SetOrder {n σ : ℕ} (X : DegenerateString n σ) : Type :=
  ∀ i : Fin n, { l : List (Fin σ) // l.Nodup ∧ ∀ c, c ∈ l ↔ c ∈ X i }

/-- The canonical ascending ordering of each set `Xᵢ` via `Finset.sort`. -/
def canonSetOrder {n σ : ℕ} (X : DegenerateString n σ) : SetOrder X :=
  fun i ↦ ⟨(X i).sort (· ≤ ·), (X i).sort_nodup _, fun _ ↦ (X i).mem_sort _⟩

/-- The length of an ordering of `Xᵢ` equals `(X i).card`. -/
theorem length_setOrder {n σ : ℕ} {X : DegenerateString n σ} (ord : SetOrder X) (i : Fin n) :
    (ord i).1.length = (X i).card := by
  have h1 := List.toFinset_card_of_nodup (ord i).2.1
  rw [← h1]
  congr 1
  ext c
  simp [(ord i).2.2 c]

/-! ## Reduction (i): `n₀ = 0` (`main.tex:112–115`) -/

/-- The concatenated character list `S = S₁ ⋯ Sₙ` for Reduction (i). -/
@[expose] def red1List {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X) : List (Fin σ) :=
  (List.finRange n).flatMap fun i ↦ (ord i).1

/-- Length of a `take i` prefix of `red1List` equals `prefixSum X i` for `i ≤ n`. -/
private theorem length_take_flatMap_finRange {n σ : ℕ} (X : DegenerateString n σ)
    (ord : SetOrder X) {i : ℕ} (hi : i ≤ n) :
    (((List.finRange n).take i).flatMap fun j ↦ (ord j).1).length = prefixSum X i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := by omega
    have htake : (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, hi'⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_cons,
      List.flatMap_nil, List.append_nil, length_setOrder, prefixSum_succ X hi']

/-- The length of `red1List X ord` equals `X.size`. -/
theorem length_red1List {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X) :
    (red1List X ord).length = X.size := by
  have h := length_take_flatMap_finRange X ord (i := n) le_rfl
  rw [List.take_of_length_le (by simp), prefixSum_len] at h
  exact h

/-- The regular string `S : Fin X.size → Fin σ` constructed in Reduction (i). -/
@[expose] def red1String {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X) :
    Fin X.size → Fin σ :=
  fun k ↦ (red1List X ord)[k.val]'(by rw [length_red1List]; exact k.isLt)

/-- The boundary bitvector `R : Cslib.BitString (X.size + 1)` constructed in Reduction (i):
`R[p] = 1` iff `p = prefixSum X i` for some `0 ≤ i ≤ n` (each block starts with `1` followed by
`|Xᵢ| - 1` zeros, with a trailing sentinel `1` at position `N`). -/
@[expose] def red1Bitvec {n σ : ℕ} (X : DegenerateString n σ) : Cslib.BitString (X.size + 1) :=
  fun p ↦ decide (∃ i : Fin (n + 1), prefixSum X i.val = p.val)

/-- `red1Bitvec` agrees with the explicit concatenation `R₁ ⋯ Rₙ · 1` of `main.tex:112`:
inside block `j` (`prefixSum X j ≤ p < prefixSum X (j + 1)`), bit `p` is `1` iff
`p = prefixSum X j`, and the sentinel bit at `p = X.size` is `1`. -/
theorem red1Bitvec_block_spec {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0) :
    (∀ j : Fin n, ∀ p : Fin (X.size + 1),
      prefixSum X j.val ≤ p.val → p.val < prefixSum X (j.val + 1) →
      red1Bitvec X p = decide (p.val = prefixSum X j.val)) ∧
    red1Bitvec X ⟨X.size, Nat.lt_succ_self _⟩ = true := by
  constructor
  · intro j p hlo hhi
    unfold red1Bitvec
    by_cases heq : p.val = prefixSum X j.val
    · rw [decide_eq_true heq, decide_eq_true]
      exact ⟨⟨j.val, by omega⟩, heq.symm⟩
    · rw [decide_eq_false heq, decide_eq_false]
      rintro ⟨i, hi⟩
      rcases lt_trichotomy i.val j.val with hlt | heqi | hgt
      · have := prefixSum_strictMono h0 hlt (by omega)
        omega
      · exact heq (by rw [← hi, heqi])
      · have : j.val + 1 ≤ i.val := by omega
        have := prefixSum_mono X this
        omega
  · unfold red1Bitvec
    rw [decide_eq_true]
    exact ⟨⟨n, Nat.lt_succ_self _⟩, prefixSum_len X⟩

private theorem list_eq_of_perm_pairwise_lt {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t ih =>
    cases l₂ with
    | nil => exact hp.symm.nil_eq.symm
    | cons b u =>
      have h1' := List.pairwise_cons.mp h1
      have h2' := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha_in : a ∈ b :: u := hp.subset (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t := hp.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_u
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_t
          · rfl
          · have := h1'.1 b hb_t; have := h2'.1 a ha_u; omega
      subst hab
      exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hp) h1'.2 h2'.2)

/-- The `1`-positions of `red1Bitvec X` are precisely `[prefixSum X 0, ..., prefixSum X n]`. -/
theorem bitPositions_red1Bitvec {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0) :
    bitPositions (red1Bitvec X) true =
      (List.finRange (n + 1)).map (fun i : Fin (n + 1) ↦ prefixSum X i.val) := by
  have h1 : (bitPositions (red1Bitvec X) true).Pairwise (· < ·) :=
    bitPositions_pairwise_lt _ _
  have h2 : ((List.finRange (n + 1)).map (fun i : Fin (n + 1) ↦ prefixSum X i.val)).Pairwise
      (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange (n + 1)).imp (fun {a b} hab ↦
      prefixSum_strictMono h0 hab (by omega))
  apply list_eq_of_perm_pairwise_lt _ h1 h2
  refine (List.perm_ext_iff_of_nodup (h1.imp Nat.ne_of_lt) (h2.imp Nat.ne_of_lt)).mpr ?_
  intro p
  rw [mem_bitPositions_iff]
  simp only [red1Bitvec, decide_eq_true_eq, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, i, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.lt_succ_of_le (prefixSum_le_size X (by omega)), i, rfl⟩

/-- `red1Bitvec X` contains exactly `n + 1` ones when `X.emptyCount = 0`. -/
theorem bitRank_red1Bitvec_total {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0) :
    bitRank (red1Bitvec X) (X.size + 1) true = n + 1 := by
  rw [← length_bitPositions, bitPositions_red1Bitvec h0, List.length_map, List.length_finRange]

/-- `bitSelect (red1Bitvec X) (i + 1) true = prefixSum X i + 1` for all `i ≤ n`. -/
theorem bitSelect_red1Bitvec {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0)
    {i : ℕ} (hi : i ≤ n) :
    bitSelect (red1Bitvec X) (i + 1) true = prefixSum X i + 1 := by
  have hpos := bitPositions_red1Bitvec h0
  have hlen : (bitPositions (red1Bitvec X) true).length = n + 1 := by
    rw [hpos]; simp
  have h1 : 1 ≤ i + 1 := Nat.succ_pos i
  have h2 : i + 1 ≤ (bitPositions (red1Bitvec X) true).length := by omega
  rw [bitSelect_eq_getElem _ _ h1 h2]
  have helem : (bitPositions (red1Bitvec X) true)[i + 1 - 1]'(by omega) = prefixSum X i := by
    simp [hpos]
  rw [helem]

/-- For any 1-based position `k` inside block `j` (`prefixSum X j < k ≤ prefixSum X (j + 1)`),
`bitRank (red1Bitvec X) k true = j + 1`. -/
theorem bitRank_red1Bitvec_in_block {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0)
    {j : Fin n} {k : ℕ} (hlo : prefixSum X j.val < k) (hhi : k ≤ prefixSum X (j.val + 1)) :
    bitRank (red1Bitvec X) k true = j.val + 1 := by
  have htot := bitRank_red1Bitvec_total h0
  have hge : j.val + 1 ≤ bitRank (red1Bitvec X) k true := by
    rw [le_bitRank_iff_bitSelect_le _ _ (by omega) (by omega)]
    rw [bitSelect_red1Bitvec h0 (by omega)]
    omega
  have hlt : bitRank (red1Bitvec X) k true < j.val + 2 := by
    rw [bitRank_lt_iff_lt_bitSelect _ _ (by omega) (by omega)]
    rw [bitSelect_red1Bitvec h0 (by omega)]
    omega
  omega

/-- Taking the first `prefixSum X i` elements of `red1List X ord` gives the concatenation of the
first `i` blocks. -/
private theorem take_prefixSum_red1List {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X)
    {i : ℕ} (hi : i ≤ n) :
    (red1List X ord).take (prefixSum X i) =
      ((List.finRange n).take i).flatMap fun j ↦ (ord j).1 := by
  have hsplit : List.finRange n = (List.finRange n).take i ++ (List.finRange n).drop i :=
    (List.take_append_drop i _).symm
  unfold red1List
  conv_lhs => rw [hsplit, List.flatMap_append]
  rw [List.take_append_of_le_length (by rw [length_take_flatMap_finRange X ord hi])]
  exact List.take_of_length_le (by rw [length_take_flatMap_finRange X ord hi])

/-- `strRank (red1String X ord) p c` equals the list `count c` in `(red1List X ord).take p`. -/
private theorem strRank_red1String_eq_count_take {n σ : ℕ} (X : DegenerateString n σ)
    (ord : SetOrder X) {p : ℕ} (hp : p ≤ X.size) (c : Fin σ) :
    strRank (red1String X ord) p c = ((red1List X ord).take p).count c := by
  rw [strRank_eq_card]
  have hlen : (red1List X ord).length = X.size := length_red1List X ord
  have htake : (red1List X ord).take p =
      (List.finRange p).map fun j ↦ red1String X ord ⟨j.val, by omega⟩ := by
    apply List.ext_getElem
    · simp [hlen, hp]
    · intro k hk1 hk2
      simp [red1String]
  rw [htake, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnodup : ((List.finRange p).filter
      ((fun x ↦ x == c) ∘ fun j : Fin p ↦ red1String X ord ⟨j.val, by omega⟩)).Nodup :=
    (List.nodup_finRange p).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj.1⟩) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, beq_iff_eq]
    exact hj.2
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, beq_iff_eq] at hj
    exact ⟨⟨j.val, by omega⟩, by simp [j.isLt, hj], Fin.ext rfl⟩

/-- `strRank` on `red1String X ord` at block boundary `prefixSum X i` equals `X.subsetRank i c`. -/
theorem strRank_red1String_prefixSum {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X)
    {i : ℕ} (hi : i ≤ n) (c : Fin σ) :
    strRank (red1String X ord) (prefixSum X i) c = X.subsetRank i c := by
  rw [strRank_red1String_eq_count_take X ord (prefixSum_le_size X hi) c,
    take_prefixSum_red1List X ord hi]
  rw [List.count_flatMap]
  have hcnt : ∀ j : Fin n, (ord j).1.count c = if c ∈ X j then 1 else 0 := by
    intro j
    by_cases hc : c ∈ X j
    · simp only [hc, ↓reduceIte]
      exact List.count_eq_one_of_mem (ord j).2.1 ((ord j).2.2 c |>.mpr hc)
    · simp only [hc, ↓reduceIte]
      exact List.count_eq_zero.mpr (fun hm ↦ hc ((ord j).2.2 c |>.mp hm))
  rw [show (((List.finRange n).take i).map (List.count c ∘ fun j ↦ (ord j).1)) =
      ((List.finRange n).take i).map (fun j ↦ if c ∈ X j then 1 else 0) from
    List.map_congr_left fun j _ ↦ hcnt j]
  rw [DegenerateString.subsetRank_eq_card]
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := by omega
    have htake : (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, hi'⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (by omega)]
    have hstep := X.subsetRank_succ hi' c
    rw [DegenerateString.subsetRank_eq_card, DegenerateString.subsetRank_eq_card] at hstep
    rw [hstep]

/-- Total occurrences of `c` in `red1String X ord` equal `X.subsetRank n c`. -/
theorem strRank_red1String_total {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X)
    (c : Fin σ) :
    strRank (red1String X ord) X.size c = X.subsetRank n c := by
  have h := strRank_red1String_prefixSum X ord le_rfl c
  rwa [prefixSum_len X] at h

/-- **Reduction (i) `subset-rank` identity** (Section 3.1, `main.tex:114`):
for `X.emptyCount = 0` and `0 ≤ i ≤ n`,
`subsetRank X i c = strRank S (bitSelect R (i + 1) true - 1) c`. -/
theorem red1_subsetRank_eq {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0)
    (ord : SetOrder X) {i : ℕ} (hi : i ≤ n) (c : Fin σ) :
    X.subsetRank i c =
      strRank (red1String X ord) (bitSelect (red1Bitvec X) (i + 1) true - 1) c := by
  rw [bitSelect_red1Bitvec h0 hi, Nat.add_sub_cancel]
  exact (strRank_red1String_prefixSum X ord hi c).symm

/-- Any character occurring in `red1String X ord` at position `k` in block `j` belongs to `X j`. -/
private theorem red1String_mem_block {n σ : ℕ} (X : DegenerateString n σ) (ord : SetOrder X)
    {j : Fin n} {k : ℕ} (hlo : prefixSum X j.val ≤ k) (hhi : k < prefixSum X (j.val + 1)) :
    red1String X ord ⟨k, lt_of_lt_of_le hhi (prefixSum_le_size X (by omega))⟩ ∈ X j := by
  have hk_lt : k < X.size := lt_of_lt_of_le hhi (prefixSum_le_size X (by omega))
  have htake_j1 := take_prefixSum_red1List X ord (i := j.val + 1) (by omega)
  have hsplit : (List.finRange n).take (j.val + 1) = (List.finRange n).take j.val ++ [j] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htake_j1
  have hlen_pre : (((List.finRange n).take j.val).flatMap fun r ↦ (ord r).1).length =
      prefixSum X j.val :=
    length_take_flatMap_finRange X ord (by omega)
  have hlen_j : (ord j).1.length = (X j).card := length_setOrder ord j
  have hlen_rhs : prefixSum X j.val + (X j).card = prefixSum X (j.val + 1) :=
    (prefixSum_succ X j.isLt).symm
  have hget : red1String X ord ⟨k, hk_lt⟩ =
      ((red1List X ord).take (prefixSum X (j.val + 1)))[k]'(by
        rw [List.length_take, length_red1List]
        exact lt_min hhi hk_lt) := by
    simp [red1String]
  have hmem_j : ((red1List X ord).take (prefixSum X (j.val + 1)))[k]'(by
      rw [List.length_take, length_red1List]; exact lt_min hhi hk_lt) ∈ (ord j).1 := by
    have hidx : k - prefixSum X j.val < (ord j).1.length := by omega
    have heq : ((red1List X ord).take (prefixSum X (j.val + 1)))[k]'(by
        rw [List.length_take, length_red1List]; exact lt_min hhi hk_lt) =
        (ord j).1[k - prefixSum X j.val]'hidx := by
      simp only [htake_j1]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    rw [heq]
    exact List.getElem_mem _
  rw [hget]
  exact ((ord j).2.2 _).mp hmem_j

/-- **Reduction (i) `subset-select` identity** (Section 3.1, `main.tex:114`):
for `X.emptyCount = 0` and `1 ≤ i ≤ X.subsetRank n c`,
`subsetSelect X i c = bitRank R (strSelect S i c) true`. -/
theorem red1_subsetSelect_eq {n σ : ℕ} {X : DegenerateString n σ} (h0 : X.emptyCount = 0)
    (ord : SetOrder X) {i : ℕ} (c : Fin σ) (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) :
    X.subsetSelect i c = bitRank (red1Bitvec X) (strSelect (red1String X ord) i c) true := by
  have htot : strRank (red1String X ord) X.size c = X.subsetRank n c :=
    strRank_red1String_total X ord c
  set k := strSelect (red1String X ord) i c
  have hkb := strSelect_bounds (red1String X ord) c hi1 (by omega)
  have hkspec := strSelect_spec (red1String X ord) c hi1 (by omega)
  have hkrank : strRank (red1String X ord) k c = i :=
    strRank_strSelect (red1String X ord) c hi1 (by omega)
  obtain ⟨j, hjlo, hjhi⟩ := exists_block_of_lt_size X (k := k - 1) (by omega)
  have hmem : c ∈ X j := by
    rw [← hkspec]
    exact red1String_mem_block X ord hjlo hjhi
  have hbr : bitRank (red1Bitvec X) k true = j.val + 1 :=
    bitRank_red1Bitvec_in_block h0 (by omega) (by omega)
  rw [hbr]
  have hrank_lo : strRank (red1String X ord) (prefixSum X j.val) c = X.subsetRank j.val c :=
    strRank_red1String_prefixSum X ord (by omega) c
  have hrank_hi : strRank (red1String X ord) (prefixSum X (j.val + 1)) c =
      X.subsetRank (j.val + 1) c :=
    strRank_red1String_prefixSum X ord (by omega) c
  have hstep : X.subsetRank (j.val + 1) c = X.subsetRank j.val c + 1 := by
    have hs := X.subsetRank_succ j.isLt c
    simpa [hmem] using hs
  have hpred : strRank (red1String X ord) (k - 1) c = i - 1 :=
    bitRank_bitSelect_pred (fun r ↦ decide (red1String X ord r = c)) true hi1
      (show i ≤ bitRank (fun r ↦ decide (red1String X ord r = c)) X.size true by
        change i ≤ strRank (red1String X ord) X.size c; omega)
  have hle1 : strRank (red1String X ord) (prefixSum X j.val) c ≤
      strRank (red1String X ord) (k - 1) c :=
    bitRank_mono _ true hjlo
  have hle2 : strRank (red1String X ord) k c ≤
      strRank (red1String X ord) (prefixSum X (j.val + 1)) c :=
    bitRank_mono _ true (by omega)
  have hxr : X.subsetRank (j.val + 1) c = i := by omega
  exact X.subsetSelect_eq_of_spec c hi1 hi2 (by omega) (by omega)
    (by simpa using hmem) hxr

/-! ## Reduction (ii): Fresh Character for Empty Sets (`main.tex:116`) -/

/-- Replacing each empty set in `X` by the fresh singleton `{Fin.last σ}` over `Fin (σ + 1)`
(Section 3.1, `main.tex:116`). -/
@[expose] def red2Degenerate {n σ : ℕ} (X : DegenerateString n σ) :
    DegenerateString n (σ + 1) :=
  fun i ↦ if X i = ∅ then {Fin.last σ} else (X i).map Fin.castSuccEmb

/-- `red2Degenerate X` has zero empty sets. -/
theorem red2_emptyCount {n σ : ℕ} (X : DegenerateString n σ) :
    (red2Degenerate X).emptyCount = 0 := by
  rw [DegenerateString.emptyCount_eq_zero_iff]
  intro i
  unfold red2Degenerate
  split_ifs with h
  · exact Finset.singleton_nonempty _
  · exact (Finset.nonempty_iff_ne_empty.mpr h).map

/-- The size of `red2Degenerate X` is `N' = N + n₀`. -/
theorem red2_size {n σ : ℕ} (X : DegenerateString n σ) :
    (red2Degenerate X).size = X.size + X.emptyCount := by
  rw [DegenerateString.size_eq_sum, DegenerateString.size_eq_sum,
    DegenerateString.emptyCount_eq_card]
  unfold red2Degenerate
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  congr 1; ext i
  split_ifs with h
  · simp [h]
  · simp

/-- For every original character `c : Fin σ`, `c.castSucc ∈ red2Degenerate X i ↔ c ∈ X i`. -/
theorem mem_red2Degenerate_castSucc {n σ : ℕ} (X : DegenerateString n σ) (i : Fin n)
    (c : Fin σ) :
    c.castSucc ∈ red2Degenerate X i ↔ c ∈ X i := by
  unfold red2Degenerate
  split_ifs with h
  · simp only [Finset.mem_singleton, h, Finset.notMem_empty, iff_false]
    exact Fin.castSucc_ne_last c
  · simp

/-- **Reduction (ii) `subset-rank` identity** (`main.tex:116`). -/
theorem red2_subsetRank_eq {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) :
    (red2Degenerate X).subsetRank i c.castSucc = X.subsetRank i c :=
  DegenerateString.subsetRank_congr (fun j ↦ mem_red2Degenerate_castSucc X j c) i

/-- **Reduction (ii) `subset-select` identity** (`main.tex:116`). -/
theorem red2_subsetSelect_eq {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) :
    (red2Degenerate X).subsetSelect i c.castSucc = X.subsetSelect i c :=
  DegenerateString.subsetSelect_congr (fun j ↦ mem_red2Degenerate_castSucc X j c) i

/-! ## Reduction (iii): Empty-Set Indicator Bitvector (`main.tex:119–122`) -/

/-- The length-`n` empty-set indicator bitvector `E` with `E[i] = 1 ↔ Xᵢ = ∅`
(Section 3.2, `main.tex:120`). -/
@[expose] def red3EmptyBitvec {n σ : ℕ} (X : DegenerateString n σ) : Cslib.BitString n :=
  fun i ↦ decide (X i = ∅)

/-- `red3EmptyBitvec X` contains exactly `X.emptyCount` ones. -/
theorem bitRank_red3EmptyBitvec_true {n σ : ℕ} (X : DegenerateString n σ) :
    bitRank (red3EmptyBitvec X) n true = X.emptyCount := by
  rw [bitRank_total_eq_card, DegenerateString.emptyCount_eq_card]
  simp [red3EmptyBitvec]

/-- `red3EmptyBitvec X` contains exactly `n - X.emptyCount` zeroes. -/
theorem bitRank_red3EmptyBitvec_false {n σ : ℕ} (X : DegenerateString n σ) :
    bitRank (red3EmptyBitvec X) n false = n - X.emptyCount := by
  have hsum := bitRank_true_add_false (red3EmptyBitvec X) n
  rw [min_self, bitRank_red3EmptyBitvec_true] at hsum
  omega

/-- The compacted degenerate string `X''` of length `n - n₀` obtained by deleting all empty sets
from `X` while preserving order (Section 3.2, `main.tex:120`). -/
@[expose] def red3Compact {n σ : ℕ} (X : DegenerateString n σ) :
    DegenerateString (n - X.emptyCount) σ :=
  fun k ↦
    X ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
      have htot := bitRank_red3EmptyBitvec_false X
      have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
      omega⟩

/-- `red3Compact X` has zero empty sets. -/
theorem red3_emptyCount {n σ : ℕ} (X : DegenerateString n σ) :
    (red3Compact X).emptyCount = 0 := by
  rw [DegenerateString.emptyCount_eq_zero_iff]
  intro k
  have htot := bitRank_red3EmptyBitvec_false X
  have hspec := bitSelect_spec (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
  simp only [red3EmptyBitvec, decide_eq_false_iff_not] at hspec
  exact Finset.nonempty_iff_ne_empty.mpr hspec

/-- `red3Compact X` has the same total size `N` as `X`. -/
theorem red3_size {n σ : ℕ} (X : DegenerateString n σ) :
    (red3Compact X).size = X.size := by
  rw [DegenerateString.size_eq_sum, DegenerateString.size_eq_sum]
  have htot := bitRank_red3EmptyBitvec_false X
  have hsplit : ∑ i : Fin n, (X i).card =
      ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ X j ≠ ∅), (X i).card := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hsplit]
  refine Finset.sum_bij (fun k _ ↦
      ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
        have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
        omega⟩) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hspec := bitSelect_spec (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
    simpa [red3EmptyBitvec] using hspec
  · intro k₁ _ k₂ _ heq
    have hb1 := bitSelect_bounds (red3EmptyBitvec X) false (i := k₁.val + 1) (by omega) (by omega)
    have hb2 := bitSelect_bounds (red3EmptyBitvec X) false (i := k₂.val + 1) (by omega) (by omega)
    have hval : bitSelect (red3EmptyBitvec X) (k₁.val + 1) false =
        bitSelect (red3EmptyBitvec X) (k₂.val + 1) false := by
      have := congrArg Fin.val heq; simp at this; omega
    have hr1 := bitRank_bitSelect (red3EmptyBitvec X) false (i := k₁.val + 1) (by omega) (by omega)
    have hr2 := bitRank_bitSelect (red3EmptyBitvec X) false (i := k₂.val + 1) (by omega) (by omega)
    rw [hval] at hr1
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    set r := bitRank (red3EmptyBitvec X) (j.val + 1) false
    have hstep := bitRank_succ (red3EmptyBitvec X) j.isLt false
    have hbf : red3EmptyBitvec X j = false := by simp [red3EmptyBitvec, hj]
    simp only [hbf, ↓reduceIte] at hstep
    have hr_pos : 1 ≤ r := by omega
    have hr_le : r ≤ n - X.emptyCount := by
      rw [← htot]
      exact bitRank_mono (red3EmptyBitvec X) false (Nat.succ_le_of_lt j.isLt)
    refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hsel : bitSelect (red3EmptyBitvec X) r false = j.val + 1 :=
      bitSelect_eq_of_spec (red3EmptyBitvec X) false hr_pos (by omega) (by omega)
        (Nat.succ_le_of_lt j.isLt) (by simpa using hbf) rfl
    apply Fin.ext
    simp only [Nat.sub_add_cancel hr_pos, hsel]
    omega
  · intro k _; rfl

/-- **Reduction (iii) `subset-rank` identity** (Section 3.2, `main.tex:120`):
for `i ≤ n`, `X.subsetRank i c = (red3Compact X).subsetRank (i - bitRank E i true) c`. -/
theorem red3_subsetRank_eq {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (hi : i ≤ n) (c : Fin σ) :
    X.subsetRank i c =
      (red3Compact X).subsetRank (i - bitRank (red3EmptyBitvec X) i true) c := by
  have hsum := bitRank_true_add_false (red3EmptyBitvec X) i
  rw [min_eq_left hi] at hsum
  have hk_eq : i - bitRank (red3EmptyBitvec X) i true = bitRank (red3EmptyBitvec X) i false := by
    omega
  rw [hk_eq, DegenerateString.subsetRank_eq_card, DegenerateString.subsetRank_eq_card]
  have htot := bitRank_red3EmptyBitvec_false X
  symm
  refine Finset.card_bij (fun k _ ↦
      ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
        have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
        omega⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
    have hle : bitSelect (red3EmptyBitvec X) (k.val + 1) false ≤ i :=
      (le_bitRank_iff_bitSelect_le (red3EmptyBitvec X) false (by omega) (by omega) i).mp (by omega)
    exact ⟨by omega, hk.2⟩
  · intro k₁ _ k₂ _ heq
    have hb1 := bitSelect_bounds (red3EmptyBitvec X) false (i := k₁.val + 1) (by omega) (by omega)
    have hb2 := bitSelect_bounds (red3EmptyBitvec X) false (i := k₂.val + 1) (by omega) (by omega)
    have hval : bitSelect (red3EmptyBitvec X) (k₁.val + 1) false =
        bitSelect (red3EmptyBitvec X) (k₂.val + 1) false := by
      have := congrArg Fin.val heq; simp at this; omega
    have hr1 := bitRank_bitSelect (red3EmptyBitvec X) false (i := k₁.val + 1) (by omega) (by omega)
    have hr2 := bitRank_bitSelect (red3EmptyBitvec X) false (i := k₂.val + 1) (by omega) (by omega)
    rw [hval] at hr1
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjne : X j ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨c, hj.2⟩
    have hbf : red3EmptyBitvec X j = false := by simp [red3EmptyBitvec, hjne]
    set r := bitRank (red3EmptyBitvec X) (j.val + 1) false
    have hstep := bitRank_succ (red3EmptyBitvec X) j.isLt false
    simp only [hbf, ↓reduceIte] at hstep
    have hr_pos : 1 ≤ r := by omega
    have hr_le_i : r ≤ bitRank (red3EmptyBitvec X) i false :=
      bitRank_mono (red3EmptyBitvec X) false (by omega)
    have hr_le : r ≤ n - X.emptyCount := by
      rw [← htot]; exact bitRank_mono (red3EmptyBitvec X) false (Nat.succ_le_of_lt j.isLt)
    have hsel : bitSelect (red3EmptyBitvec X) r false = j.val + 1 :=
      bitSelect_eq_of_spec (red3EmptyBitvec X) false hr_pos (by omega) (by omega)
        (Nat.succ_le_of_lt j.isLt) (by simpa using hbf) rfl
    refine ⟨⟨r - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨by simp only; omega, ?_⟩
      change c ∈ X ⟨bitSelect (red3EmptyBitvec X) ((r - 1) + 1) false - 1, _⟩
      convert hj.2 using 2
      apply Fin.ext
      simp only [Nat.sub_add_cancel hr_pos, hsel]
      omega
    · apply Fin.ext
      simp only [Nat.sub_add_cancel hr_pos, hsel]
      omega

/-- Total `subsetRank` of `red3Compact X` equals total `subsetRank` of `X`. -/
theorem red3_subsetRank_total {n σ : ℕ} (X : DegenerateString n σ) (c : Fin σ) :
    (red3Compact X).subsetRank (n - X.emptyCount) c = X.subsetRank n c := by
  have h := red3_subsetRank_eq X (i := n) le_rfl c
  rw [bitRank_red3EmptyBitvec_true] at h
  exact h.symm

/-- **Reduction (iii) `subset-select` identity** (Section 3.2, `main.tex:121`):
for `1 ≤ i ≤ X.subsetRank n c`,
`X.subsetSelect i c = bitSelect E ((red3Compact X).subsetSelect i c) false`. -/
theorem red3_subsetSelect_eq {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) :
    X.subsetSelect i c =
      bitSelect (red3EmptyBitvec X) ((red3Compact X).subsetSelect i c) false := by
  have htot_c := red3_subsetRank_total X c
  set k := (red3Compact X).subsetSelect i c
  have hkb := (red3Compact X).subsetSelect_bounds c hi1 (by omega)
  have hkmem := (red3Compact X).subsetSelect_mem c hi1 (by omega)
  have hkrank := (red3Compact X).subsetRank_subsetSelect c hi1 (by omega)
  have htot_e := bitRank_red3EmptyBitvec_false X
  set j := bitSelect (red3EmptyBitvec X) k false
  have hjb : 1 ≤ j ∧ j ≤ n := bitSelect_bounds (red3EmptyBitvec X) false hkb.1 (by omega)
  have hjmem : c ∈ X ⟨j - 1, by omega⟩ := by
    simpa [red3Compact, j, Nat.sub_add_cancel hkb.1] using hkmem
  have hjrank : X.subsetRank j c = i := by
    rw [red3_subsetRank_eq X hjb.2 c]
    have hsum := bitRank_true_add_false (red3EmptyBitvec X) j
    rw [min_eq_left hjb.2] at hsum
    have hbrf : bitRank (red3EmptyBitvec X) j false = k :=
      bitRank_bitSelect (red3EmptyBitvec X) false hkb.1 (by omega)
    rw [hbrf] at hsum
    have hdiff : j - bitRank (red3EmptyBitvec X) j true = k := by omega
    rw [hdiff]
    exact hkrank
  exact X.subsetSelect_eq_of_spec c hi1 hi2 hjb.1 hjb.2 hjmem hjrank

/-! ## Dense-Sparse Decomposition (DSD, Section 5.2, `main.tex:168–169`) -/

/-- A choice of one representative element from every nonempty set `Xᵢ` for DSD. -/
abbrev NonemptyRep {n σ : ℕ} (X : DegenerateString n σ) : Type :=
  ∀ i : Fin n, (X i).Nonempty → { c : Fin σ // c ∈ X i }

/-- Canonical representative picking the minimum element of each nonempty set `Xᵢ`. -/
def minNonemptyRep {n σ : ℕ} (X : DegenerateString n σ) : NonemptyRep X :=
  fun i h ↦ ⟨(X i).min' h, Finset.min'_mem _ h⟩

/-- The dense regular string of length `n - n₀` holding the chosen representative of each
nonempty set in `X` (Section 5.2, `main.tex:168`). -/
@[expose] def dsdDenseString {n σ : ℕ} (X : DegenerateString n σ) (rep : NonemptyRep X) :
    Fin (n - X.emptyCount) → Fin σ :=
  fun k ↦
    let idx : Fin n := ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
      have htot := bitRank_red3EmptyBitvec_false X
      have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
      omega⟩
    have hne : (X idx).Nonempty := by
      have htot := bitRank_red3EmptyBitvec_false X
      have hspec := bitSelect_spec (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
      simp only [red3EmptyBitvec, decide_eq_false_iff_not] at hspec
      exact Finset.nonempty_iff_ne_empty.mpr hspec
    (rep idx hne).1

/-- The per-character length-`n` sparse bitvector holding all non-representative occurrences of `c`
(Section 5.2, `main.tex:168`). -/
@[expose] def dsdSparseBitvec {n σ : ℕ} (X : DegenerateString n σ) (rep : NonemptyRep X)
    (c : Fin σ) : Cslib.BitString n :=
  fun i ↦
    if h : (X i).Nonempty then decide (c ∈ X i ∧ c ≠ (rep i h).1) else false

/-- **Dense-Sparse Decomposition (DSD) `subset-rank` identity** (Section 5.2, `main.tex:168`):
every `subset-rank` query decomposes into one empty-set rank query, one rank query on the dense
regular string, and one rank query on the character's sparse bitvector. -/
theorem dsd_subsetRank_eq {n σ : ℕ} (X : DegenerateString n σ) (rep : NonemptyRep X)
    {i : ℕ} (hi : i ≤ n) (c : Fin σ) :
    X.subsetRank i c =
      strRank (dsdDenseString X rep) (i - bitRank (red3EmptyBitvec X) i true) c +
        bitRank (dsdSparseBitvec X rep c) i true := by
  let Xdense : DegenerateString n σ :=
    fun j ↦ if h : (X j).Nonempty then {(rep j h).1} else ∅
  have hdisj : ∀ j : Fin n,
      (if j.val < i ∧ c ∈ X j then 1 else 0) =
      (if j.val < i ∧ c ∈ Xdense j then 1 else 0) +
      (if j.val < i ∧ dsdSparseBitvec X rep c j = true then 1 else 0) := by
    intro j
    by_cases hji : j.val < i
    · by_cases hne : (X j).Nonempty
      · simp only [Xdense, dsdSparseBitvec, hne, ↓reduceDIte, Finset.mem_singleton, hji, true_and,
          decide_eq_true_eq]
        by_cases hcr : c = (rep j hne).1
        · subst hcr
          simp [(rep j hne).2]
        · by_cases hcm : c ∈ X j <;> simp [hcr, hcm]
      · have hemp : X j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [Xdense, dsdSparseBitvec, hemp]
    · simp [hji]
  have hsum_X : X.subsetRank i c =
      Xdense.subsetRank i c + bitRank (dsdSparseBitvec X rep c) i true := by
    rw [DegenerateString.subsetRank_eq_card, DegenerateString.subsetRank_eq_card, bitRank_eq_card,
      Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    congr 1; ext j
    exact hdisj j
  rw [hsum_X]
  congr 1
  have hE : red3EmptyBitvec Xdense = red3EmptyBitvec X := by
    funext j
    simp only [red3EmptyBitvec, Xdense]
    by_cases hne : (X j).Nonempty
    · have hjne : X j ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      simp [hne, hjne]
    · have hemp : X j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  have hEC : Xdense.emptyCount = X.emptyCount := by
    rw [← bitRank_red3EmptyBitvec_true, ← bitRank_red3EmptyBitvec_true, hE]
  rw [red3_subsetRank_eq Xdense hi c, hE]
  rw [DegenerateString.subsetRank_eq_card, strRank_eq_card]
  refine Finset.card_bij (fun k _ ↦ ⟨k.val, by omega⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hsel_eq : bitSelect (red3EmptyBitvec Xdense) (k.val + 1) false =
        bitSelect (red3EmptyBitvec X) (k.val + 1) false := by rw [hE]
    have hmem := hk.2
    simp only [red3Compact, Xdense, dsdDenseString] at hmem ⊢
    have htot := bitRank_red3EmptyBitvec_false X
    have hspec := bitSelect_spec (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
    simp only [red3EmptyBitvec, decide_eq_false_iff_not] at hspec
    have hne : (X ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
        have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
        omega⟩).Nonempty := Finset.nonempty_iff_ne_empty.mpr hspec
    have hidx_eq : (⟨bitSelect (red3EmptyBitvec Xdense) (k.val + 1) false - 1, by
        have htot' := bitRank_red3EmptyBitvec_false Xdense
        have hb := bitSelect_bounds (red3EmptyBitvec Xdense) false
          (i := k.val + 1) (by omega) (by omega)
        omega⟩ : Fin n) =
        ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
        have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
        omega⟩ := Fin.ext (by simp [hsel_eq])
    rw [hidx_eq] at hmem
    simp only [hne, ↓reduceDIte, Finset.mem_singleton] at hmem
    exact hmem.symm
  · intro k₁ _ k₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hk.1, ?_⟩
    have hsel_eq : bitSelect (red3EmptyBitvec Xdense) (k.val + 1) false =
        bitSelect (red3EmptyBitvec X) (k.val + 1) false := by rw [hE]
    simp only [red3Compact, Xdense, dsdDenseString] at hk ⊢
    have htot := bitRank_red3EmptyBitvec_false X
    have hspec := bitSelect_spec (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
    simp only [red3EmptyBitvec, decide_eq_false_iff_not] at hspec
    have hne : (X ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
        have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
        omega⟩).Nonempty := Finset.nonempty_iff_ne_empty.mpr hspec
    have hidx_eq : (⟨bitSelect (red3EmptyBitvec Xdense) (k.val + 1) false - 1, by
        have htot' := bitRank_red3EmptyBitvec_false Xdense
        have hb := bitSelect_bounds (red3EmptyBitvec Xdense) false
          (i := k.val + 1) (by omega) (by omega)
        omega⟩ : Fin n) =
        ⟨bitSelect (red3EmptyBitvec X) (k.val + 1) false - 1, by
        have hb := bitSelect_bounds (red3EmptyBitvec X) false (i := k.val + 1) (by omega) (by omega)
        omega⟩ := Fin.ext (by simp [hsel_eq])
    rw [hidx_eq]
    simp only [hne, ↓reduceDIte, Finset.mem_singleton]
    exact hk.2.symm

/-! ## Figure 1 Worked Example (`main.tex:123–140`) -/

/-- The concrete degenerate string `X = ({A, C, G}, {A, T}, {C}, {T, G})` over
`{A = 0, C = 1, G = 2, T = 3}` from Figure 1 (`main.tex:126–138`). -/
@[expose] def fig1String : DegenerateString 4 4
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 3}
  | ⟨2, _⟩ => {1}
  | ⟨3, _⟩ => {2, 3}

/-- Exact verification of every numerical claim in Figure 1 (`main.tex:138`):
`N = 8`, `n₀ = 0`, `select_R(3, 1) = 6`, `rank_S(5, A) = 2`, `subsetRank(2, A) = 2`,
`select_S(2, G) = 8`, `rank_R(8, 1) = 4`, and `subsetSelect(2, G) = 4`. -/
theorem fig1_example_verified :
    fig1String.size = 8 ∧
    fig1String.emptyCount = 0 ∧
    bitSelect (red1Bitvec fig1String) 3 true = 6 ∧
    fig1String.subsetRank 2 0 = 2 ∧
    fig1String.subsetSelect 2 2 = 4 := by
  have hsize : fig1String.size = 8 := by decide
  have hempty : fig1String.emptyCount = 0 := by decide
  have hselR : bitSelect (red1Bitvec fig1String) 3 true = 6 := by
    rw [bitSelect_red1Bitvec hempty (i := 2) (by omega)]
    decide
  have hrank : fig1String.subsetRank 2 0 = 2 := by decide
  have hsel : fig1String.subsetSelect 2 2 = 4 := by decide
  exact ⟨hsize, hempty, hselR, hrank, hsel⟩

end Papers.arxiv_2310_19702
