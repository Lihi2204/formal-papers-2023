module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah E. Burson, Hayan Nam, Simone
   Sisneros-Thiry, "On integer partitions corresponding to numerical semigroups",
   arXiv:2302.08391, https://arxiv.org/abs/2302.08391. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08391.Frobenius
public import Papers.arxiv_2302_08391.Genus
public import Papers.arxiv_2302_08391.Multiplicity

/-!
# Counterexamples for Source Statement Discrepancies

This module records formal counterexamples under standard Lean axioms for the compiled-source
statements in `main.tex` (`arXiv:2302.08391v1`) that fail as
stated and require repaired constants or boundary thresholds.

## Main declarations

- `Papers.arxiv_2302_08391.erratum_genus_boxed_all`,
  `Papers.arxiv_2302_08391.erratum_genus_boxed_cor_all`:
  disproofs showing `PG (3 * n + 2 - k) (2 * n - k) ≠ bCount n - (k + 2)` and
  `PG (3 * n + 2 - k) (2 * n - k) ≠ partCount (n + 2) - 6 - k` for all `4 ≤ n` and `k ≤ 2`.
- `Papers.arxiv_2302_08391.erratum_pf_sub_two_n4`,
  `Papers.arxiv_2302_08391.erratum_pf_sub_three_n4`,
  `Papers.arxiv_2302_08391.erratum_pf_sub_four_n6`:
  counterexamples for small `n` showing that the fixed-difference Frobenius formulas for
  differences `2` and `3` fail below `n = 5` and `n = 7` respectively.
- `Papers.arxiv_2302_08391.erratum_pm_sub_three_n5`,
  `Papers.arxiv_2302_08391.erratum_pm_sub_three_n6`:
  counterexamples showing `PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5` fails at `n = 5` (over `ℤ`)
  and `n = 6` (`PM 9 3 = 1` whereas `aCount 7 = 3`), requiring `7 ≤ n`.
- `Papers.arxiv_2302_08391.erratum_mult_injection_diag`,
  `Papers.arxiv_2302_08391.erratum_mult_injection_sub_one`:
  counterexamples showing `PMSet n j` and `PMDistSet (n + 2) (j + 1)` are not equinumerous at
  `n = j` (`1 ≤ j`) and `n = j - 1` (`2 ≤ j`), requiring `j + 1 ≤ n`.

## Source correspondence

- `main.tex` (`arXiv:2302.08391v1`): Theorem 3, Corollary 4, Theorem 7, Theorem 10,
  and Lemma 11. See `README.md#formalization-notes` for full prose descriptions and repaired
  formulas.
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Helper lemmas for small-partition enumeration -/

private theorem betaSet_ofList {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) (hanti : l.Pairwise (· ≥ ·)) (k : ℕ) :
    k ∈ (ofList l hpos hsum).betaSet ↔
      ∃ i : ℕ, ∃ hi : i < l.length, l[i] + (l.length - 1 - i) = k := by
  have hsort : (ofList l hpos hsum).parts.sort (· ≥ ·) = l := by
    rw [ofList_parts]
    exact coe_sort_ge_of_pairwise hanti
  set μ := YoungDiagram.ofPartition (ofList l hpos hsum)
  have hcol : μ.colLen 0 = l.length := by
    rw [YoungDiagram.colLen_zero_ofPartition, ofList_parts, Multiset.coe_card]
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcol]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    change μ.firstColHook i = k at heq
    rw [← heq, YoungDiagram.firstColHook_eq_rowLen_add (hcol.symm ▸ hi), hcol,
      YoungDiagram.rowLen_ofPartition, hsort, List.getD_eq_getElem _ _ hi]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    change μ.firstColHook i = l[i] + (l.length - 1 - i)
    rw [YoungDiagram.firstColHook_eq_rowLen_add (hcol.symm ▸ hi), hcol,
      YoungDiagram.rowLen_ofPartition, hsort, List.getD_eq_getElem _ _ hi]

private theorem sort_parts_props {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) ∧
    (∀ x ∈ p.parts.sort (· ≥ ·), 0 < x) ∧
    (p.parts.sort (· ≥ ·)).sum = n := by
  refine ⟨Multiset.pairwise_sort p.parts (· ≥ ·),
    fun x hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx), ?_⟩
  rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

private theorem not_ns_ofList_witness {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) (hanti : l.Pairwise (· ≥ ·)) {x y : ℕ}
    (hx : ∀ i (hi : i < l.length), l[i] + (l.length - 1 - i) ≠ x)
    (hy : ∀ i (hi : i < l.length), l[i] + (l.length - 1 - i) ≠ y)
    (i : ℕ) (hi : i < l.length) (hxy : l[i] + (l.length - 1 - i) = x + y) :
    ¬ IsNumSemigroupPartition (ofList l hpos hsum) := by
  intro hns
  have hβ := betaSet_ofList hpos hsum hanti
  have hx_mem : x ∈ numSet (ofList l hpos hsum) := by
    rw [mem_numSet_iff, hβ]; rintro ⟨j, hj, heq⟩; exact hx j hj heq
  have hy_mem : y ∈ numSet (ofList l hpos hsum) := by
    rw [mem_numSet_iff, hβ]; rintro ⟨j, hj, heq⟩; exact hy j hj heq
  have hsum_mem := hns x hx_mem y hy_mem
  rw [mem_numSet_iff, hβ] at hsum_mem
  exact hsum_mem ⟨i, hi, hxy⟩

private theorem not_pf_of_sort {n : ℕ} {p : n.Partition} (hp : IsNumSemigroupPartition p)
    (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n)
    (hnot : ¬ IsNumSemigroupPartition (ofList l hpos hsum)) (hsort : p.parts.sort (· ≥ ·) = l) :
    False :=
  hnot (eq_ofList_of_sort hpos hsum hsort ▸ hp)

private theorem isNumSemigroupPartition_ofList_iff {n : ℕ} (l : List ℕ)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hanti : l.Pairwise (· ≥ ·))
    (h1 : 0 < l.length) :
    IsNumSemigroupPartition (ofList l hpos hsum) ↔
      ∀ x ∈ Finset.range (l[0] + l.length),
        ∀ y ∈ Finset.range (l[0] + l.length),
          (∀ i (hi : i < l.length), l[i] + (l.length - 1 - i) ≠ x) →
          (∀ i (hi : i < l.length), l[i] + (l.length - 1 - i) ≠ y) →
          ∀ i (hi : i < l.length), l[i] + (l.length - 1 - i) ≠ x + y := by
  have hn : 0 < n := by
    cases l with
    | nil => simp at h1
    | cons a t => have := hpos a (by simp); simp only [List.sum_cons] at hsum; omega
  have hf : frob (ofList l hpos hsum) = l[0] + l.length - 1 := by
    have hsort : (ofList l hpos hsum).parts.sort (· ≥ ·) = l := by
      rw [ofList_parts]; exact coe_sort_ge_of_pairwise hanti
    have hL : (ofList l hpos hsum).largestPart = l[0] := by
      rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition, hsort]
      cases l with
      | nil => simp at h1
      | cons a t => rfl
    have hC : (ofList l hpos hsum).parts.card = l.length := by
      rw [ofList_parts, Multiset.coe_card]
    rw [frob_eq_largestPart_add_card_sub_one hn, hL, hC]
  have hβ := betaSet_ofList hpos hsum hanti
  constructor
  · intro hns x _ y _ hx hy i hi hxy
    have hx' : x ∈ numSet (ofList l hpos hsum) := by
      rw [mem_numSet_iff, hβ]; rintro ⟨j, hj, heq⟩; exact hx j hj heq
    have hy' : y ∈ numSet (ofList l hpos hsum) := by
      rw [mem_numSet_iff, hβ]; rintro ⟨j, hj, heq⟩; exact hy j hj heq
    have hs := hns x hx' y hy'
    rw [mem_numSet_iff, hβ] at hs
    exact hs ⟨i, hi, hxy⟩
  · intro h x hx y hy
    rw [mem_numSet_iff] at hx hy ⊢
    intro hmem
    have hle : x + y ≤ frob (ofList l hpos hsum) := le_frob_of_mem_betaSet _ hmem
    have hlt1 : x < l[0] + l.length := by omega
    have hlt2 : y < l[0] + l.length := by omega
    rw [hβ] at hmem
    rcases hmem with ⟨i, hi, hxy⟩
    refine h x (Finset.mem_range.mpr hlt1) y (Finset.mem_range.mpr hlt2)
      (fun j hj heq ↦ hx ((hβ _).mpr ⟨j, hj, heq⟩))
      (fun j hj heq ↦ hy ((hβ _).mpr ⟨j, hj, heq⟩)) i hi hxy

private theorem half_frob_le_card_parts {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : IsNumSemigroupPartition p) : frob p / 2 + 1 ≤ p.parts.card := by
  set f := frob p
  have hfpos := frob_pos hn p
  have hfb := frob_mem_betaSet hn p
  let S : Finset ℕ := p.betaSet.filter fun x ↦ 1 ≤ x ∧ x ≤ f - 1
  have hsub : Finset.Icc 1 (f - 1) ⊆ S ∪ S.image (f - ·) := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx
    by_cases hxb : x ∈ p.betaSet
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, hx⟩)
    · have hfx_mem : f - x ∈ p.betaSet := by
        by_contra hfx_not
        have hsum := hp x (mem_numSet_iff.mpr hxb) (f - x) (mem_numSet_iff.mpr hfx_not)
        rw [Nat.add_sub_cancel' (by omega : x ≤ f), mem_numSet_iff] at hsum
        exact hsum hfb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f - x,
        Finset.mem_filter.mpr ⟨hfx_mem, by omega, by omega⟩, by omega⟩)
  have hcard : f - 1 ≤ 2 * S.card := by
    calc f - 1 = (Finset.Icc 1 (f - 1)).card := by rw [Nat.card_Icc]; omega
      _ ≤ (S ∪ S.image (f - ·)).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.image (f - ·)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by omega
  have hf_notS : f ∉ S := by simp only [S, Finset.mem_filter, not_and]; intro _ _ hle; omega
  have hleB : S.card + 1 ≤ p.parts.card := by
    rw [← Nat.Partition.card_betaSet p, ← Finset.card_insert_of_notMem hf_notS]
    exact Finset.card_le_card fun x hx ↦
      Or.elim (Finset.mem_insert.mp hx) (fun h ↦ h ▸ hfb) fun h ↦ (Finset.mem_filter.mp h).1
  omega

private theorem pf_eq_zero_of_forall_sort {n f : ℕ} (hn : 0 < n) (hf : 0 < f)
    (hcontra : ∀ (p : n.Partition) (w : List ℕ), IsNumSemigroupPartition p →
      p.parts.sort (· ≥ ·) = w → w.Pairwise (· ≥ ·) → (∀ x ∈ w, 0 < x) → w.sum = n →
      1 ∈ w → (∀ a t, w = a :: t → a + t.length = f) → False) :
    PF n f = 0 := by
  rw [PF_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_PFSet_of_pos hn] at hp
  obtain ⟨hanti, hpos, hsum⟩ := sort_parts_props p
  refine hcontra p (p.parts.sort (· ≥ ·)) hp.1 rfl hanti hpos hsum
    ((Multiset.mem_sort (· ≥ ·)).mpr (one_mem_parts_of_isNumSemigroupPartition hn hp.1))
    fun a t hsort ↦ ?_
  have hL : p.largestPart = a := by
    rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition, hsort]; rfl
  have hC : p.parts.card = t.length + 1 := by
    have hl := congrArg List.length hsort
    rw [Multiset.length_sort, List.length_cons] at hl
    exact hl
  have hfe := frob_eq_largestPart_add_card_sub_one hn p
  omega

private theorem sum_le_length_of_le_one :
    ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length
  | [], _ => by simp
  | x :: xs, hx => by
    have h1 := hx x (by simp)
    have h2 := sum_le_length_of_le_one xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem false_of_frob_le_length {n f : ℕ} (hnf : f < n) {w : List ℕ}
    (hanti : w.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n)
    (hle : f ≤ w.length) (hhead : ∀ a t, w = a :: t → a + t.length = f) : False := by
  cases w with
  | nil => simp at hle hsum; omega
  | cons a t =>
    have ha := hpos a (by simp)
    have ht := hhead a t rfl
    simp only [List.length_cons] at hle
    have ha1 : a = 1 := by omega
    have hsum_t := sum_le_length_of_le_one t fun x hx ↦ by
      have := (List.pairwise_cons.mp hanti).1 x hx; omega
    simp only [List.sum_cons] at hsum
    omega

private theorem three_le_length_of_frob_lt {n f : ℕ} (hf2 : 2 < f) (hfn : f < n)
    {w : List ℕ} (hanti : w.Pairwise (· ≥ ·)) (hsum : w.sum = n) (h1 : 1 ∈ w)
    (hhead : ∀ a t, w = a :: t → a + t.length = f) : 3 ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hsum; omega
  · have := hhead a [] rfl
    simp only [List.length_nil] at this
    simp only [List.sum_cons, List.sum_nil] at hsum
    omega
  · have := hhead a [b] rfl
    simp only [List.length_singleton] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    rcases h1 with rfl | rfl <;> omega
  · simp

/-! ### Genus boxed-partition formula discrepancies -/

private theorem four_le_bCount {n : ℕ} (hn : 4 ≤ n) : 4 ≤ bCount n := by
  let p1 : (n + 2).Partition := ofList [n, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp)
  let p2 : (n + 2).Partition := ofList [n - 1, 3]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  let p3 : (n + 2).Partition := ofList [n - 1, 2, 1]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (by simp; omega)
  let p4 : (n + 2).Partition := ofList [n - 2, 2, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (by simp; omega)
  have hm1 : p1 ∈ boxedSet n := by
    rw [mem_boxedSet, ofList_parts]; refine ⟨by simp; omega, fun x hx ↦ ?_⟩
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hm2 : p2 ∈ boxedSet n := by
    rw [mem_boxedSet, ofList_parts]; refine ⟨by simp; omega, fun x hx ↦ ?_⟩
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hm3 : p3 ∈ boxedSet n := by
    rw [mem_boxedSet, ofList_parts]; refine ⟨by simp; omega, fun x hx ↦ ?_⟩
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hm4 : p4 ∈ boxedSet n := by
    rw [mem_boxedSet, ofList_parts]; refine ⟨by simp; omega, fun x hx ↦ ?_⟩
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun p : (n + 2).Partition ↦ p.parts.count n) h
    simp only [p1, p2, ofList_parts, Multiset.coe_count, List.count_cons, List.count_nil,
      beq_iff_eq] at this
    split_ifs at this <;> omega
  have h13 : p1 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : (n + 2).Partition ↦ p.parts.card) h
    simp only [p1, p3, ofList_parts, Multiset.coe_card, List.length_cons, List.length_nil] at this
    omega
  have h14 : p1 ≠ p4 := fun h ↦ by
    have := congrArg (fun p : (n + 2).Partition ↦ p.parts.card) h
    simp only [p1, p4, ofList_parts, Multiset.coe_card, List.length_cons, List.length_nil] at this
    omega
  have h23 : p2 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : (n + 2).Partition ↦ p.parts.card) h
    simp only [p2, p3, ofList_parts, Multiset.coe_card, List.length_cons, List.length_nil] at this
    omega
  have h24 : p2 ≠ p4 := fun h ↦ by
    have := congrArg (fun p : (n + 2).Partition ↦ p.parts.card) h
    simp only [p2, p4, ofList_parts, Multiset.coe_card, List.length_cons, List.length_nil] at this
    omega
  have h34 : p3 ≠ p4 := fun h ↦ by
    have := congrArg (fun p : (n + 2).Partition ↦ p.parts.count 1) h
    simp only [p3, p4, ofList_parts, Multiset.coe_count, List.count_cons, List.count_nil,
      beq_iff_eq] at this
    split_ifs at this <;> omega
  have hsub : {p1, p2, p3, p4} ⊆ boxedSet n := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({p1, p2, p3, p4} : Finset (n + 2).Partition).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h34
    · simp [h23, h24]
    · simp [h12, h13, h14]
  rw [bCount_def, ← hcard]
  exact Finset.card_le_card hsub

/-- For all `4 ≤ n` and `k ≤ 2`, `PG (3 * n + 2 - k) (2 * n - k)` differs from
`bCount n - (k + 2)` both over `ℤ` and over `ℕ`. -/
theorem erratum_genus_boxed_all {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) :
    (PG (3 * n + 2 - k) (2 * n - k) : ℤ) ≠ (bCount n : ℤ) - ((k : ℤ) + 2) ∧
    PG (3 * n + 2 - k) (2 * n - k) ≠ bCount n - (k + 2) := by
  have hpg := pg_three_mul_add_two_sub n k hn hk
  have hb4 := four_le_bCount hn
  exact ⟨by omega, by omega⟩

/-- For all `4 ≤ n` and `k ≤ 2`, `PG (3 * n + 2 - k) (2 * n - k)` differs from
`partCount (n + 2) - 6 - k` both over `ℤ` and over `ℕ`. -/
theorem erratum_genus_boxed_cor_all {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) :
    (PG (3 * n + 2 - k) (2 * n - k) : ℤ) ≠ (partCount (n + 2) : ℤ) - 6 - k ∧
    PG (3 * n + 2 - k) (2 * n - k) ≠ partCount (n + 2) - 6 - k := by
  have hpg := pg_three_mul_add_two_sub_eq_partCount n k hn hk
  have hb := bCount_eq_partCount_sub_four n hn
  have hb4 := four_le_bCount hn
  exact ⟨by omega, by omega⟩

/-! ### Fixed-difference Frobenius theorem discrepancies (`n > 2` in source) -/

private theorem pf_eight_six_eq_zero : PF 8 6 = 0 := by
  refine pf_eq_zero_of_forall_sort (by omega) (by omega)
    fun p w hp hsort hanti hpos hsum h1 hhead ↦ ?_
  have hw431 : ¬ IsNumSemigroupPartition (ofList (n := 8) [4, 3, 1] (by decide) rfl) :=
    not_ns_ofList_witness [4, 3, 1] (by decide) rfl (by decide) (x := 2) (y := 2)
      (by decide) (by decide) 1 (by decide) rfl
  have hw3311 : ¬ IsNumSemigroupPartition (ofList (n := 8) [3, 3, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [3, 3, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 3)
      (by decide) (by decide) 0 (by decide) rfl
  have hw3221 : ¬ IsNumSemigroupPartition (ofList (n := 8) [3, 2, 2, 1] (by decide) rfl) :=
    not_ns_ofList_witness [3, 2, 2, 1] (by decide) rfl (by decide) (x := 2) (y := 2)
      (by decide) (by decide) 1 (by decide) rfl
  have hw22211 : ¬ IsNumSemigroupPartition (ofList (n := 8) [2, 2, 2, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [2, 2, 2, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 3)
      (by decide) (by decide) 0 (by decide) rfl
  have hlen3 := three_le_length_of_frob_lt (by omega) (by omega) hanti hsum h1 hhead
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · have := hhead a [b, c] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 4 := by omega
    rcases h1 with h | rfl | rfl
    · omega
    · omega
    · obtain rfl : b = 3 := by omega
      exact not_pf_of_sort hp [4, 3, 1] (by decide) rfl hw431 hsort
  · have := hhead a [b, c, d] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 3 := by omega
    have hd_eq1 : d = 1 := by rcases h1 with h | h | h | rfl <;> omega
    subst hd_eq1
    have hbc : (b = 3 ∧ c = 1) ∨ (b = 2 ∧ c = 2) := by omega
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_pf_of_sort hp [3, 3, 1, 1] (by decide) rfl hw3311 hsort
    · exact not_pf_of_sort hp [3, 2, 2, 1] (by decide) rfl hw3221 hsort
  · have := hhead a [b, c, d, e] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 2 := by omega
    have he_eq1 : e = 1 := by rcases h1 with h | h | h | h | rfl <;> omega
    subst he_eq1
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    obtain rfl : d = 1 := by omega
    exact not_pf_of_sort hp [2, 2, 2, 1, 1] (by decide) rfl hw22211 hsort
  · exact false_of_frob_le_length (by omega) hanti hpos hsum (by simp) hhead

private theorem pf_seven_five_eq_zero : PF 7 5 = 0 := by
  refine pf_eq_zero_of_forall_sort (by omega) (by omega)
    fun p w hp hsort hanti hpos hsum h1 hhead ↦ ?_
  have hw331 : ¬ IsNumSemigroupPartition (ofList (n := 7) [3, 3, 1] (by decide) rfl) :=
    not_ns_ofList_witness [3, 3, 1] (by decide) rfl (by decide) (x := 2) (y := 3)
      (by decide) (by decide) 0 (by decide) rfl
  have hw2221 : ¬ IsNumSemigroupPartition (ofList (n := 7) [2, 2, 2, 1] (by decide) rfl) :=
    not_ns_ofList_witness [2, 2, 2, 1] (by decide) rfl (by decide) (x := 2) (y := 2)
      (by decide) (by decide) 1 (by decide) rfl
  have hlen3 := three_le_length_of_frob_lt (by omega) (by omega) hanti hsum h1 hhead
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · have := hhead a [b, c] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 3 := by omega
    have hc_eq1 : c = 1 := by rcases h1 with h | h | rfl <;> omega
    subst hc_eq1
    obtain rfl : b = 3 := by omega
    exact not_pf_of_sort hp [3, 3, 1] (by decide) rfl hw331 hsort
  · have := hhead a [b, c, d] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 2 := by omega
    have hd_eq1 : d = 1 := by rcases h1 with h | h | h | rfl <;> omega
    subst hd_eq1
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    exact not_pf_of_sort hp [2, 2, 2, 1] (by decide) rfl hw2221 hsort
  · exact false_of_frob_le_length (by omega) hanti hpos hsum (by simp) hhead

/-- Counterexample at `n = 4` showing that `PF (2 * n) (2 * n - 2) = 2 * n - 7` and
`PF (2 * n - 1) (2 * n - 3) = 2 * n - 7` fail below `n = 5` (both equal `0 ≠ 1`). -/
theorem erratum_pf_sub_two_n4 :
    PF (2 * 4) (2 * 4 - 2) ≠ 2 * 4 - 7 ∧
    PF (2 * 4 - 1) (2 * 4 - 3) ≠ 2 * 4 - 7 ∧
    (PF (2 * 4) (2 * 4 - 2) : ℤ) ≠ 2 * 4 - 7 ∧
    (PF (2 * 4 - 1) (2 * 4 - 3) : ℤ) ≠ 2 * 4 - 7 := by
  have h1 : PF (2 * 4) (2 * 4 - 2) = 0 := pf_eight_six_eq_zero
  have h2 : PF (2 * 4 - 1) (2 * 4 - 3) = 0 := pf_seven_five_eq_zero
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem pf_eight_five_eq_zero : PF 8 5 = 0 := by
  refine pf_eq_zero_of_forall_sort (by omega) (by omega)
    fun p w hp hsort hanti hpos hsum h1 hhead ↦ ?_
  have hlen3 := three_le_length_of_frob_lt (by omega) (by omega) hanti hsum h1 hhead
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · have := hhead a [b, c] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 3 := by omega
    rcases h1 with h | h | rfl <;> omega
  · have := hhead a [b, c, d] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    obtain rfl : a = 2 := by omega
    rcases h1 with h | h | h | rfl <;> omega
  · exact false_of_frob_le_length (by omega) hanti hpos hsum (by simp) hhead

/-- Counterexample at `n = 4` showing that `PF (2 * n) (2 * n - 3) = 3 * n - 11` fails below
`n = 7` (`PF 8 5 = 0 ≠ 1`). -/
theorem erratum_pf_sub_three_n4 :
    PF (2 * 4) (2 * 4 - 3) ≠ 3 * 4 - 11 ∧
    (PF (2 * 4) (2 * 4 - 3) : ℤ) ≠ 3 * 4 - 11 := by
  have h : PF (2 * 4) (2 * 4 - 3) = 0 := pf_eight_five_eq_zero
  exact ⟨by omega, by omega⟩

private theorem pf_eleven_eight_eq_zero : PF 11 8 = 0 := by
  refine pf_eq_zero_of_forall_sort (by omega) (by omega)
    fun p w hp hsort hanti hpos hsum h1 hhead ↦ ?_
  have hhalf : 5 ≤ w.length := by
    have hcard := half_frob_le_card_parts (by omega) hp
    have hfr : frob p = 8 := by
      cases w with
      | nil => simp at hsum
      | cons a t =>
        have hL : p.largestPart = a := by
          rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition, hsort]; rfl
        have hC : p.parts.card = t.length + 1 := by
          have hl := congrArg List.length hsort
          rw [Multiset.length_sort, List.length_cons] at hl
          exact hl
        have hfe := frob_eq_largestPart_add_card_sub_one (by omega) p
        have hhe := hhead a t rfl
        omega
    have hl : w.length = p.parts.card := by rw [← hsort, Multiset.length_sort]
    omega
  have hw44111 : ¬ IsNumSemigroupPartition (ofList (n := 11) [4, 4, 1, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [4, 4, 1, 1, 1] (by decide) rfl (by decide) (x := 4) (y := 4)
      (by decide) (by decide) 0 (by decide) rfl
  have hw43211 : ¬ IsNumSemigroupPartition (ofList (n := 11) [4, 3, 2, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [4, 3, 2, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 3)
      (by decide) (by decide) 1 (by decide) rfl
  have hw42221 : ¬ IsNumSemigroupPartition (ofList (n := 11) [4, 2, 2, 2, 1] (by decide) rfl) :=
    not_ns_ofList_witness [4, 2, 2, 2, 1] (by decide) rfl (by decide) (x := 2) (y := 2)
      (by decide) (by decide) 2 (by decide) rfl
  have hw332111 :
      ¬ IsNumSemigroupPartition (ofList (n := 11) [3, 3, 2, 1, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [3, 3, 2, 1, 1, 1] (by decide) rfl (by decide) (x := 4) (y := 4)
      (by decide) (by decide) 0 (by decide) rfl
  have hw322211 :
      ¬ IsNumSemigroupPartition (ofList (n := 11) [3, 2, 2, 2, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [3, 2, 2, 2, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 3)
      (by decide) (by decide) 1 (by decide) rfl
  have hw2222111 :
      ¬ IsNumSemigroupPartition (ofList (n := 11) [2, 2, 2, 2, 1, 1, 1] (by decide) rfl) :=
    not_ns_ofList_witness [2, 2, 2, 2, 1, 1, 1] (by decide) rfl (by decide) (x := 4) (y := 4)
      (by decide) (by decide) 0 (by decide) rfl
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, t⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hhalf
  · simp at hhalf
  · simp at hhalf
  · simp at hhalf
  · simp at hhalf
  · have := hhead a [b, c, d, e] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hpos hsum h1
    obtain rfl : a = 4 := by omega
    have he1 : e = 1 := by rcases h1 with h | h | h | h | rfl <;> omega
    subst he1
    have hcases : (b = 4 ∧ c = 1 ∧ d = 1) ∨ (b = 3 ∧ c = 2 ∧ d = 1) ∨
        (b = 2 ∧ c = 2 ∧ d = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact not_pf_of_sort hp [4, 4, 1, 1, 1] (by decide) rfl hw44111 hsort
    · exact not_pf_of_sort hp [4, 3, 2, 1, 1] (by decide) rfl hw43211 hsort
    · exact not_pf_of_sort hp [4, 2, 2, 2, 1] (by decide) rfl hw42221 hsort
  · have := hhead a [b, c, d, e, f] rfl; simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hpos hsum h1
    obtain rfl : a = 3 := by omega
    have hf1 : f = 1 := by rcases h1 with h | h | h | h | h | rfl <;> omega
    subst hf1
    have hcases : (b = 3 ∧ c = 2 ∧ d = 1 ∧ e = 1) ∨
        (b = 2 ∧ c = 2 ∧ d = 2 ∧ e = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact not_pf_of_sort hp [3, 3, 2, 1, 1, 1] (by decide) rfl hw332111 hsort
    · exact not_pf_of_sort hp [3, 2, 2, 2, 1, 1] (by decide) rfl hw322211 hsort
  · have := hhead a [b, c, d, e, f, g] rfl
    simp only [List.length_cons, List.length_nil] at this
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hpos hsum h1
    obtain rfl : a = 2 := by omega
    have hg1 : g = 1 := by rcases h1 with h | h | h | h | h | h | rfl <;> omega
    subst hg1
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    obtain rfl : d = 2 := by omega
    obtain rfl : e = 1 := by omega
    obtain rfl : f = 1 := by omega
    exact not_pf_of_sort hp [2, 2, 2, 2, 1, 1, 1] (by decide) rfl hw2222111 hsort
  · exact false_of_frob_le_length (by omega) hanti hpos hsum (by simp) hhead

/-- Counterexample at `n = 6` showing that `PF (2 * n - 1) (2 * n - 4) = 3 * n - 17` fails below
`n = 7` (`PF 11 8 = 0 ≠ 1`). -/
theorem erratum_pf_sub_four_n6 :
    PF (2 * 6 - 1) (2 * 6 - 4) ≠ 3 * 6 - 17 ∧
    (PF (2 * 6 - 1) (2 * 6 - 4) : ℤ) ≠ 3 * 6 - 17 := by
  have h : PF (2 * 6 - 1) (2 * 6 - 4) = 0 := pf_eleven_eight_eq_zero
  exact ⟨by omega, by omega⟩

/-! ### Multiplicity `2n - 3` formula discrepancy (`n ≥ 5` in source) -/

private theorem noOnesSet_six_cases {q : Nat.Partition 6} (hq : q ∈ noOnesSet 6) :
    q.parts.sort (· ≥ ·) = [6] ∨ q.parts.sort (· ≥ ·) = [4, 2] ∨
    q.parts.sort (· ≥ ·) = [3, 3] ∨ q.parts.sort (· ≥ ·) = [2, 2, 2] := by
  rw [mem_noOnesSet] at hq
  have h1 : 1 ∉ q.parts.sort (· ≥ ·) := fun h ↦ hq ((Multiset.mem_sort (· ≥ ·)).mp h)
  obtain ⟨hanti, hpos, hsum⟩ := sort_parts_props q
  generalize q.parts.sort (· ≥ ·) = w at h1 hanti hpos hsum
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hsum
  · left; simp only [List.sum_cons, List.sum_nil] at hsum
    obtain rfl : a = 6 := by omega
    rfl
  · right
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    have ha2 : 2 ≤ a := by have := hpos a (by simp); omega
    have hb2 : 2 ≤ b := by have := hpos b (by simp); omega
    have hcases : (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rfl
    · right; left; rfl
  · right; right; right
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    have ha2 : 2 ≤ a := by have := hpos a (by simp); omega
    have hb2 : 2 ≤ b := by have := hpos b (by simp); omega
    have hc2 : 2 ≤ c := by have := hpos c (by simp); omega
    obtain rfl : a = 2 := by omega
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    rfl
  · simp only [List.pairwise_cons, List.mem_cons, List.sum_cons,
      forall_eq_or_imp] at hanti hsum h1
    have ha : 2 ≤ a := by have := hpos a (by simp); omega
    have hb : 2 ≤ b := by have := hpos b (by simp); omega
    have hc : 2 ≤ c := by have := hpos c (by simp); omega
    have hd : 2 ≤ d := by have := hpos d (by simp); omega
    omega

private theorem aCount_six_eq_three : aCount 6 = 3 := by
  let q1 : Nat.Partition 6 := ofList [4, 2] (by decide) rfl
  let q2 : Nat.Partition 6 := ofList [3, 3] (by decide) rfl
  let q3 : Nat.Partition 6 := ofList [2, 2, 2] (by decide) rfl
  have hset : setA 6 = {q1, q2, q3} := by
    ext q
    simp only [mem_setA, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, h1⟩
      rcases noOnesSet_six_cases (mem_noOnesSet.mpr h1) with hs | hs | hs | hs
      · have := congrArg List.length hs; rw [Multiset.length_sort] at this; simp at this; omega
      · left; exact eq_ofList_of_sort (l := [4, 2]) (by decide) rfl hs
      · right; left; exact eq_ofList_of_sort (l := [3, 3]) (by decide) rfl hs
      · right; right; exact eq_ofList_of_sort (l := [2, 2, 2]) (by decide) rfl hs
    · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
  rw [aCount_def, hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · intro h
    exact absurd (congrArg (fun p : Nat.Partition 6 ↦ p.parts.card) (Finset.mem_singleton.mp h))
      (by decide)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact absurd (congrArg (fun p : Nat.Partition 6 ↦ p.parts.count 4) h) (by decide)
    · exact absurd (congrArg (fun p : Nat.Partition 6 ↦ p.parts.card) h) (by decide)

private theorem pm_seven_two_eq_zero : PM 7 2 = 0 := by
  rw [PM_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_PMSet] at hp
  rcases hp with ⟨hp_ns, hmult⟩
  have hcnt : p.parts.count 1 = 1 := by rw [mult_def] at hmult; omega
  set q : Nat.Partition 6 := removeOnes (by omega : 7 - (2 - 1) = 6) p hcnt.ge
  have hq : q ∈ noOnesSet 6 := mem_noOnesSet.mpr (removeOnes_notMem_one _ hcnt)
  have hp_eq : p = addOnes (by omega : 6 + (2 - 1) = 7) q := by
    apply Nat.Partition.ext
    rw [addOnes_parts, removeOnes_parts]
    exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hcnt.ge)).symm
  have h61 : ¬ IsNumSemigroupPartition (ofList (n := 7) [6, 1] (by decide) rfl) :=
    not_ns_ofList_witness [6, 1] (by decide) rfl (by decide) (x := 2) (y := 5)
      (by decide) (by decide) 0 (by decide) rfl
  have h421 : ¬ IsNumSemigroupPartition (ofList (n := 7) [4, 2, 1] (by decide) rfl) :=
    not_ns_ofList_witness [4, 2, 1] (by decide) rfl (by decide) (x := 2) (y := 4)
      (by decide) (by decide) 0 (by decide) rfl
  have h331 : ¬ IsNumSemigroupPartition (ofList (n := 7) [3, 3, 1] (by decide) rfl) :=
    not_ns_ofList_witness [3, 3, 1] (by decide) rfl (by decide) (x := 2) (y := 2)
      (by decide) (by decide) 1 (by decide) rfl
  have h2221 : ¬ IsNumSemigroupPartition (ofList (n := 7) [2, 2, 2, 1] (by decide) rfl) :=
    not_ns_ofList_witness [2, 2, 2, 1] (by decide) rfl (by decide) (x := 2) (y := 2)
      (by decide) (by decide) 1 (by decide) rfl
  rcases noOnesSet_six_cases hq with hs | hs | hs | hs
  · have hq' := eq_ofList_of_sort (l := [6]) (by decide) rfl hs
    have hp' : p = ofList (n := 7) [6, 1] (by decide) rfl := by
      apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
    exact h61 (hp' ▸ hp_ns)
  · have hq' := eq_ofList_of_sort (l := [4, 2]) (by decide) rfl hs
    have hp' : p = ofList (n := 7) [4, 2, 1] (by decide) rfl := by
      apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
    exact h421 (hp' ▸ hp_ns)
  · have hq' := eq_ofList_of_sort (l := [3, 3]) (by decide) rfl hs
    have hp' : p = ofList (n := 7) [3, 3, 1] (by decide) rfl := by
      apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
    exact h331 (hp' ▸ hp_ns)
  · have hq' := eq_ofList_of_sort (l := [2, 2, 2]) (by decide) rfl hs
    have hp' : p = ofList (n := 7) [2, 2, 2, 1] (by decide) rfl := by
      apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
    exact h2221 (hp' ▸ hp_ns)

/-- Counterexample at `n = 5` showing that `PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5` fails
over `ℤ` (`PM 7 2 = 0 ≠ -2 = (aCount 6 : ℤ) - 5`). -/
theorem erratum_pm_sub_three_n5 :
    (PM (2 * 5 - 3) (5 - 3) : ℤ) ≠ (aCount (5 + 1) : ℤ) - 5 := by
  have h1 : PM (2 * 5 - 3) (5 - 3) = 0 := pm_seven_two_eq_zero
  have h2 : aCount (5 + 1) = 3 := aCount_six_eq_three
  omega

private theorem noOnesSet_seven_cases {q : Nat.Partition 7} (hq : q ∈ noOnesSet 7) :
    q.parts.sort (· ≥ ·) = [7] ∨ q.parts.sort (· ≥ ·) = [5, 2] ∨
    q.parts.sort (· ≥ ·) = [4, 3] ∨ q.parts.sort (· ≥ ·) = [3, 2, 2] := by
  rw [mem_noOnesSet] at hq
  have h1 : 1 ∉ q.parts.sort (· ≥ ·) := fun h ↦ hq ((Multiset.mem_sort (· ≥ ·)).mp h)
  obtain ⟨hanti, hpos, hsum⟩ := sort_parts_props q
  generalize q.parts.sort (· ≥ ·) = w at h1 hanti hpos hsum
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hsum
  · left; simp only [List.sum_cons, List.sum_nil] at hsum
    obtain rfl : a = 7 := by omega
    rfl
  · right
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    have ha2 : 2 ≤ a := by have := hpos a (by simp); omega
    have hb2 : 2 ≤ b := by have := hpos b (by simp); omega
    have hcases : (a = 5 ∧ b = 2) ∨ (a = 4 ∧ b = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rfl
    · right; left; rfl
  · right; right; right
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] at hanti hsum h1
    have ha2 : 2 ≤ a := by have := hpos a (by simp); omega
    have hb2 : 2 ≤ b := by have := hpos b (by simp); omega
    have hc2 : 2 ≤ c := by have := hpos c (by simp); omega
    obtain rfl : a = 3 := by omega
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    rfl
  · simp only [List.pairwise_cons, List.mem_cons, List.sum_cons,
      forall_eq_or_imp] at hanti hsum h1
    have ha : 2 ≤ a := by have := hpos a (by simp); omega
    have hb : 2 ≤ b := by have := hpos b (by simp); omega
    have hc : 2 ≤ c := by have := hpos c (by simp); omega
    have hd : 2 ≤ d := by have := hpos d (by simp); omega
    omega

private theorem aCount_seven_eq_three : aCount 7 = 3 := by
  let q1 : Nat.Partition 7 := ofList [5, 2] (by decide) rfl
  let q2 : Nat.Partition 7 := ofList [4, 3] (by decide) rfl
  let q3 : Nat.Partition 7 := ofList [3, 2, 2] (by decide) rfl
  have hset : setA 7 = {q1, q2, q3} := by
    ext q
    simp only [mem_setA, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, h1⟩
      rcases noOnesSet_seven_cases (mem_noOnesSet.mpr h1) with hs | hs | hs | hs
      · have := congrArg List.length hs; rw [Multiset.length_sort] at this; simp at this; omega
      · left; exact eq_ofList_of_sort (l := [5, 2]) (by decide) rfl hs
      · right; left; exact eq_ofList_of_sort (l := [4, 3]) (by decide) rfl hs
      · right; right; exact eq_ofList_of_sort (l := [3, 2, 2]) (by decide) rfl hs
    · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
  rw [aCount_def, hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · intro h
    exact absurd (congrArg (fun p : Nat.Partition 7 ↦ p.parts.card) (Finset.mem_singleton.mp h))
      (by decide)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact absurd (congrArg (fun p : Nat.Partition 7 ↦ p.parts.count 5) h) (by decide)
    · exact absurd (congrArg (fun p : Nat.Partition 7 ↦ p.parts.card) h) (by decide)

private theorem pm_nine_three_eq_one : PM 9 3 = 1 := by
  let p0 : Nat.Partition 9 := ofList [3, 2, 2, 1, 1] (by decide) rfl
  have hp0_ns : IsNumSemigroupPartition p0 := by
    dsimp only [p0]
    rw [isNumSemigroupPartition_ofList_iff (n := 9) [3, 2, 2, 1, 1] (by decide) rfl
      (by decide) (by decide)]
    decide
  have hp0_mult : mult p0 = 3 := by
    rw [mult_def]
    change Multiset.count 1 ([3, 2, 2, 1, 1] : Multiset ℕ) + 1 = 3
    decide
  have hset : PMSet 9 3 = {p0} := by
    ext p
    rw [mem_PMSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hp_ns, hmult⟩
      have hcnt : p.parts.count 1 = 2 := by rw [mult_def] at hmult; omega
      set q : Nat.Partition 7 := removeOnes (by omega : 9 - (3 - 1) = 7) p hcnt.ge
      have hq : q ∈ noOnesSet 7 := mem_noOnesSet.mpr (removeOnes_notMem_one _ hcnt)
      have hp_eq : p = addOnes (by omega : 7 + (3 - 1) = 9) q := by
        apply Nat.Partition.ext
        rw [addOnes_parts, removeOnes_parts]
        exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hcnt.ge)).symm
      have h711 : ¬ IsNumSemigroupPartition (ofList (n := 9) [7, 1, 1] (by decide) rfl) :=
        not_ns_ofList_witness [7, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 6)
          (by decide) (by decide) 0 (by decide) rfl
      have h5211 : ¬ IsNumSemigroupPartition (ofList (n := 9) [5, 2, 1, 1] (by decide) rfl) :=
        not_ns_ofList_witness [5, 2, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 5)
          (by decide) (by decide) 0 (by decide) rfl
      have h4311 : ¬ IsNumSemigroupPartition (ofList (n := 9) [4, 3, 1, 1] (by decide) rfl) :=
        not_ns_ofList_witness [4, 3, 1, 1] (by decide) rfl (by decide) (x := 3) (y := 4)
          (by decide) (by decide) 0 (by decide) rfl
      rcases noOnesSet_seven_cases hq with hs | hs | hs | hs
      · have hq' := eq_ofList_of_sort (l := [7]) (by decide) rfl hs
        have hp' : p = ofList (n := 9) [7, 1, 1] (by decide) rfl := by
          apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
        exact absurd (hp' ▸ hp_ns) h711
      · have hq' := eq_ofList_of_sort (l := [5, 2]) (by decide) rfl hs
        have hp' : p = ofList (n := 9) [5, 2, 1, 1] (by decide) rfl := by
          apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
        exact absurd (hp' ▸ hp_ns) h5211
      · have hq' := eq_ofList_of_sort (l := [4, 3]) (by decide) rfl hs
        have hp' : p = ofList (n := 9) [4, 3, 1, 1] (by decide) rfl := by
          apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
        exact absurd (hp' ▸ hp_ns) h4311
      · have hq' := eq_ofList_of_sort (l := [3, 2, 2]) (by decide) rfl hs
        apply Nat.Partition.ext; rw [hp_eq, addOnes_parts, hq']; rfl
    · rintro rfl; exact ⟨hp0_ns, hp0_mult⟩
  rw [PM_def, hset, Finset.card_singleton]

/-- Counterexample at `n = 6` showing that `PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5` fails
both over `ℕ` (`PM 9 3 = 1 ≠ 0 = aCount 7 - 5`) and over `ℤ` (`1 ≠ -2`). -/
theorem erratum_pm_sub_three_n6 :
    PM (2 * 6 - 3) (6 - 3) ≠ aCount (6 + 1) - 5 ∧
    (PM (2 * 6 - 3) (6 - 3) : ℤ) ≠ (aCount (6 + 1) : ℤ) - 5 := by
  have h1 : PM (2 * 6 - 3) (6 - 3) = 1 := pm_nine_three_eq_one
  have h2 : aCount (6 + 1) = 3 := aCount_seven_eq_three
  exact ⟨by omega, by omega⟩

/-! ### Multiplicity injection discrepancy (`j + 1 ≤ n` omitted in source) -/

private theorem pm_diag_eq_zero {j : ℕ} (hj : 0 < j) : PM j j = 0 := by
  rw [PM_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_PMSet] at hp
  have hcnt : p.parts.count 1 = j - 1 := by
    have hm := hp.2; rw [mult_def] at hm; omega
  have hmem : Multiset.replicate (j - 1) 1 ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp hcnt.ge
  have hrem := congrArg Multiset.sum (Multiset.sub_add_cancel hmem)
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hrem
  have hsub_sum : (p.parts - Multiset.replicate (j - 1) 1).sum = 1 := by omega
  have hex1 : 1 ∈ p.parts - Multiset.replicate (j - 1) 1 := by
    by_contra hnot
    have hge2 : ∀ x ∈ p.parts - Multiset.replicate (j - 1) 1, 2 ≤ x := fun x hx ↦ by
      have hp_mem := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
      have := p.parts_pos hp_mem
      have : x ≠ 1 := fun h ↦ hnot (h ▸ hx)
      omega
    have hcard_pos : 0 < (p.parts - Multiset.replicate (j - 1) 1).card := by
      rw [Multiset.card_pos]
      intro h0
      rw [h0, Multiset.sum_zero] at hsub_sum
      omega
    have hle := Multiset.card_nsmul_le_sum hge2
    rw [smul_eq_mul, hsub_sum] at hle
    omega
  have hcnt2 := congrArg (Multiset.count 1) (Multiset.sub_add_cancel hmem)
  rw [Multiset.count_add, Multiset.count_replicate_self, hcnt] at hcnt2
  have hc_pos : 0 < (p.parts - Multiset.replicate (j - 1) 1).count 1 := Multiset.count_pos.mpr hex1
  omega

private theorem pmDist_diag_eq_one {j : ℕ} (hj : 0 < j) : PMDist (j + 2) (j + 1) = 1 := by
  let l := 2 :: List.replicate j 1
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ by
    simp only [l, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> omega
  have hsum : l.sum = j + 2 := by simp [l]; omega
  let p0 : (j + 2).Partition := ofList l hpos hsum
  have hmult : mult p0 = j + 1 := by
    rw [mult_def, ofList_parts, Multiset.coe_count, List.count_cons_of_ne (by omega)]
    simp
  have hfrob : frob p0 = j + 2 := by
    have hcard : p0.parts.card = j + 1 := by simp [p0, ofList_parts, l]
    have hL : p0.largestPart = 2 := largestPart_ofList_cons hpos hsum fun x hx ↦ by
      rw [(List.mem_replicate.mp hx).2]; omega
    rw [frob_eq_largestPart_add_card_sub_one (by omega), hL, hcard]; omega
  have hp0_ns : IsNumSemigroupPartition p0 :=
    isNumSemigroupPartition_of_frob_lt_two_mul_mult (by rw [hfrob, hmult]; omega)
  have hp0_sort : p0.parts.sort (· ≥ ·) = l := by
    rw [ofList_parts]
    refine coe_sort_ge_of_pairwise (List.pairwise_cons.mpr ⟨fun x hx ↦ by
      rw [(List.mem_replicate.mp hx).2]; omega, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩)
  have hp0_row :
      (YoungDiagram.ofPartition p0).rowLen 1 < (YoungDiagram.ofPartition p0).rowLen 0 := by
    rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hp0_sort]
    cases j with
    | zero => omega
    | succ k => simp [l]
  have hp0_mem : p0 ∈ PMDistSet (j + 2) (j + 1) := by
    rw [mem_PMDistSet, mem_PMSet]
    refine ⟨⟨hp0_ns, hmult⟩, ?_, hp0_row⟩
    simp [p0, ofList_parts, l]; omega
  have hset : PMDistSet (j + 2) (j + 1) = {p0} := by
    ext p
    rw [Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ hp0_mem⟩
    rw [mem_PMDistSet, mem_PMSet] at hp
    have hcnt : p.parts.count 1 = j := by
      have hm := hp.1.2
      rw [mult_def] at hm
      omega
    have hmem : Multiset.replicate j 1 ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp hcnt.ge
    have hrem_sum : (p.parts - Multiset.replicate j 1).sum = 2 := by
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hmem)
      rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hrem_no1 : 1 ∉ p.parts - Multiset.replicate j 1 := fun h1 ↦ by
      have hc := congrArg (Multiset.count 1) (Multiset.sub_add_cancel hmem)
      rw [Multiset.count_add, Multiset.count_replicate_self, hcnt] at hc
      have := Multiset.count_pos.mpr h1
      omega
    have hrem_card : (p.parts - Multiset.replicate j 1).card = 1 := by
      have hge2 : ∀ x ∈ p.parts - Multiset.replicate j 1, 2 ≤ x := fun x hx ↦ by
        have hm := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
        have := p.parts_pos hm
        have : x ≠ 1 := fun h ↦ hrem_no1 (h ▸ hx)
        omega
      have hpos_card : 0 < (p.parts - Multiset.replicate j 1).card := by
        rw [Multiset.card_pos]; intro h0; rw [h0, Multiset.sum_zero] at hrem_sum; omega
      have hle := Multiset.card_nsmul_le_sum hge2
      rw [smul_eq_mul, hrem_sum] at hle
      omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hrem_card
    have ha2 : a = 2 := by simpa [ha] using hrem_sum
    have hparts_eq : p.parts = (l : Multiset ℕ) := by
      rw [← Multiset.sub_add_cancel hmem, ha, ha2, Multiset.singleton_add,
        ← Multiset.coe_replicate]
      rfl
    exact Nat.Partition.ext (by rw [hparts_eq, ofList_parts])
  rw [PMDist_def, hset, Finset.card_singleton]

/-- Counterexample on the diagonal `n = j` (`1 ≤ j`): `PM j j = 0 ≠ 1 = PMDist (j + 2) (j + 1)`,
so no bijection `PMSet j j ≃ PMDistSet (j + 2) (j + 1)` exists. -/
theorem erratum_mult_injection_diag {j : ℕ} (hj : 0 < j) :
    PM j j ≠ PMDist (j + 2) (j + 1) ∧
    IsEmpty (PMSet j j ≃ PMDistSet (j + 2) (j + 1)) := by
  have h1 := pm_diag_eq_zero hj
  have h2 := pmDist_diag_eq_one hj
  refine ⟨by omega, ⟨fun e ↦ ?_⟩⟩
  have hcard : (PMSet j j).card = (PMDistSet (j + 2) (j + 1)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr e
  rw [← PM_def, ← PMDist_def] at hcard
  omega

/-- Counterexample at `n = j - 1` (`2 ≤ j`): `PM (j - 1) j = 1` whereas
`PMDist (j + 1) (j + 1) = 0`, so no bijection exists. -/
theorem erratum_mult_injection_sub_one {j : ℕ} (hj : 2 ≤ j) :
    PM (j - 1) j ≠ PMDist (j + 1) (j + 1) ∧
    IsEmpty (PMSet (j - 1) j ≃ PMDistSet (j + 1) (j + 1)) := by
  let p0 := TauCeti.Nat.Partition.ones (j - 1)
  have hmult0 : mult p0 = j := by
    rw [mult_def, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate_self]; omega
  have hfrob0 : frob p0 = j - 1 := by
    have hcard : p0.parts.card = j - 1 := by simp [p0]
    have hL : p0.largestPart = 1 := Nat.Partition.largestPart_ones (by omega)
    rw [frob_eq_largestPart_add_card_sub_one (by omega), hL, hcard]; omega
  have hns0 : IsNumSemigroupPartition p0 :=
    isNumSemigroupPartition_of_frob_lt_two_mul_mult (by rw [hfrob0, hmult0]; omega)
  have hPM1 : 0 < PM (j - 1) j := by
    rw [PM_def, Finset.card_pos]
    exact ⟨p0, mem_PMSet.mpr ⟨hns0, hmult0⟩⟩
  have hDist0 : PMDist (j + 1) (j + 1) = 0 := by
    rw [PMDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_PMDistSet, mem_PMSet] at hp
    have hcnt : p.parts.count 1 = j := by
      have hm := hp.1.2
      rw [mult_def] at hm
      omega
    have hmem : Multiset.replicate j 1 ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp hcnt.ge
    have hrem_sum : (p.parts - Multiset.replicate j 1).sum = 1 := by
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hmem)
      rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hex1 : 1 ∈ p.parts - Multiset.replicate j 1 := by
      by_contra hnot
      have hge2 : ∀ x ∈ p.parts - Multiset.replicate j 1, 2 ≤ x := fun x hx ↦ by
        have hm := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
        have := p.parts_pos hm
        have : x ≠ 1 := fun h ↦ hnot (h ▸ hx)
        omega
      have hpos_card : 0 < (p.parts - Multiset.replicate j 1).card := by
        rw [Multiset.card_pos]; intro h0; rw [h0, Multiset.sum_zero] at hrem_sum; omega
      have hle := Multiset.card_nsmul_le_sum hge2
      rw [smul_eq_mul, hrem_sum] at hle
      omega
    have hsub_eq : p.parts - Multiset.replicate j 1 = {1} := by
      have h1sum := congrArg Multiset.sum (Multiset.cons_erase hex1)
      rw [Multiset.sum_cons, hrem_sum] at h1sum
      have hzero : (p.parts - Multiset.replicate j 1).erase 1 = 0 := by
        by_contra hne
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
        have hy_pos := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _)
          (Multiset.mem_of_mem_erase hy))
        have hy_le := Multiset.le_sum_of_mem hy
        omega
      have hc := Multiset.cons_erase hex1
      rw [hzero, Multiset.cons_zero] at hc
      exact hc.symm
    have hp_ones : p = TauCeti.Nat.Partition.ones (j + 1) := by
      apply Nat.Partition.ext
      rw [← Multiset.sub_add_cancel hmem, hsub_eq, TauCeti.Nat.Partition.ones_parts]
      rw [← Multiset.replicate_one, ← Multiset.replicate_add]
      congr 1; omega
    have h0 := YoungDiagram.rowLen_ofPartition_ones_le_one (j + 1) 0
    have hcol : 1 < (YoungDiagram.ofPartition p).colLen 0 := by
      rw [YoungDiagram.colLen_zero_ofPartition, hp_ones, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
      omega
    have h1pos : 0 < (YoungDiagram.ofPartition p).rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
    have hrow := hp.2.2
    rw [hp_ones] at hrow h1pos
    omega
  refine ⟨by omega, ⟨fun e ↦ ?_⟩⟩
  have hcard : (PMSet (j - 1) j).card = (PMDistSet (j + 1) (j + 1)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr e
  rw [← PM_def, ← PMDist_def] at hcard
  omega

end Papers.arxiv_2302_08391
