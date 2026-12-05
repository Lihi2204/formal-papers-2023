module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.AlphabetReduce

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Linear-Time DC3 / Skew Suffix Array Algorithm (`O(n)`)

Implements the Kärkkäinen–Sanders (2003) DC3 / Skew linear-time suffix array algorithm (`dc3`)
on positive integer strings `s : List ℕ` with entries in `[1, K]` and proves unconditionally
under standard Lean axioms that `IsSuffixArray s (dc3 s K)` (hence `dc3 s K = suffixArray s`)
and that the total recursion problem size satisfies `∑ n_d ≤ 4 · |s|`.

## Main definitions

* `Papers.arxiv_2307_01967.dc3N0`, `dc3N2`, `dc3N12`: partition sizes `n₀ = ⌈n/3⌉`,
  `n₂ = ⌊n/3⌋`, `n₁₂ = n₀ + n₂` (padding `B₁` with dummy index `n` when `n % 3 = 1`).
* `Papers.arxiv_2307_01967.dc3PosTo12`, `dc3From12`: bijection between `B₁' ∪ B₂` and `[0, n₁₂)`.
* `Papers.arxiv_2307_01967.dc3SortSample`, `dc3NameTriples`, `dc3Rank12`, `dc3SortB0`,
  `dc3Merge`, `dc3`: the pure DC3 algorithm matching our iterative Word-RAM implementation 1-to-1.
* `Papers.arxiv_2307_01967.dc3WorkSize`: total sum of subproblem lengths across DC3 recursion.

## Main results

* `dc3N12_lt`: `dc3N12 n < n` for all `n ≥ 3`.
* `dc3WorkSize_le`: `dc3WorkSize n ≤ 4 * n` for all `n`.
* `isSuffixArray_dc3`: `IsSuffixArray s (dc3 s K)` whenever `∀ x ∈ s, 1 ≤ x ∧ x ≤ K`.
* `dc3_eq_suffixArray`: `dc3 s K = Cslib.Algorithms.Lean.SuffixArray.suffixArray s`.
-/

public section

namespace Papers.arxiv_2307_01967

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Index Partition `B₀`, `B₁'`, `B₂` and Work Bound -/

/-- Number of `0 mod 3` positions (`n₀ = ⌈n / 3⌉ = (n + 2) / 3`), also the padded size of `B₁'`. -/
@[expose] def dc3N0 (n : ℕ) : ℕ := (n + 2) / 3

/-- Closed-form value of `dc3N0 n`. -/
theorem dc3N0_val (n : ℕ) : dc3N0 n = (n + 2) / 3 := rfl

/-- Number of `2 mod 3` positions (`n₂ = ⌊n / 3⌋ = n / 3`). -/
@[expose] def dc3N2 (n : ℕ) : ℕ := n / 3

/-- Closed-form value of `dc3N2 n`. -/
theorem dc3N2_val (n : ℕ) : dc3N2 n = n / 3 := rfl

/-- Total size of the recursive sample `B₁' ∪ B₂`. -/
@[expose] def dc3N12 (n : ℕ) : ℕ := dc3N0 n + dc3N2 n

/-- Closed-form value of `dc3N12 n`. -/
theorem dc3N12_val (n : ℕ) : dc3N12 n = dc3N0 n + dc3N2 n := rfl

/-- Strictly decreasing recursion size for `n ≥ 3`. -/
theorem dc3N12_lt {n : ℕ} (hn : 3 ≤ n) : dc3N12 n < n := by
  unfold dc3N12 dc3N0 dc3N2; omega

/-- Total problem size summed over all DC3 recursion levels. -/
@[expose] def dc3WorkSize (n : ℕ) : ℕ :=
  if n ≤ 2 then n
  else n + dc3WorkSize (dc3N12 n)
termination_by n
decreasing_by exact dc3N12_lt (by omega)

/-- Unfolding recurrence for `dc3WorkSize`. -/
theorem dc3WorkSize_eq (n : ℕ) :
    dc3WorkSize n = if n ≤ 2 then n else n + dc3WorkSize (dc3N12 n) := by
  rw [dc3WorkSize]

/-- Geometric linear recursion-size bound: `dc3WorkSize n ≤ 4 * n` for all `n`. -/
theorem dc3WorkSize_le (n : ℕ) : dc3WorkSize n ≤ 4 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold dc3WorkSize
    split_ifs with h
    · omega
    · have hlt : dc3N12 n < n := dc3N12_lt (by omega)
      have ih1 := ih (dc3N12 n) hlt
      by_cases h8 : n ≥ 8
      · unfold dc3N12 dc3N0 dc3N2 at ih1 ⊢; omega
      · have hle7 : n ≤ 7 := by omega
        have hge3 : 3 ≤ n := by omega
        interval_cases n
        · rw [show dc3N12 3 = 2 from rfl, show dc3WorkSize 2 = 2 by unfold dc3WorkSize; simp]
          omega
        · have h3 : dc3WorkSize 3 = 5 := by
            unfold dc3WorkSize; simp only [show ¬ 3 ≤ 2 by omega, ↓reduceIte]
            rw [show dc3N12 3 = 2 from rfl]; unfold dc3WorkSize; simp
          rw [show dc3N12 4 = 3 from rfl, h3]; omega
        · rw [show dc3N12 5 = 3 from rfl] at ih1 ⊢; omega
        · rw [show dc3N12 6 = 4 from rfl] at ih1 ⊢; omega
        · rw [show dc3N12 7 = 5 from rfl] at ih1 ⊢; omega

/-- Map a sample position `i ∈ B₁' ∪ B₂` (`i % 3 ≠ 0`) to its reduced index in `[0, dc3N12 n)`. -/
@[expose] def dc3PosTo12 (n i : ℕ) : ℕ :=
  if i % 3 = 1 then i / 3 else dc3N0 n + i / 3

/-- Evaluation equation for `dc3PosTo12`. -/
theorem dc3PosTo12_val (n i : ℕ) :
    dc3PosTo12 n i = if i % 3 = 1 then i / 3 else dc3N0 n + i / 3 := rfl

/-- Inverse map from reduced index `j ∈ [0, dc3N12 n)` to sample position in `B₁' ∪ B₂`. -/
@[expose] def dc3From12 (n j : ℕ) : ℕ :=
  if j < dc3N0 n then 3 * j + 1 else 3 * (j - dc3N0 n) + 2

/-- Evaluation equation for `dc3From12`. -/
theorem dc3From12_val (n j : ℕ) :
    dc3From12 n j = if j < dc3N0 n then 3 * j + 1 else 3 * (j - dc3N0 n) + 2 := rfl

/-- Sample position list `[1, 4, …, 3(n₀-1)+1, 2, 5, …, 3(n₂-1)+2]`. -/
def dc3SamplePos (n : ℕ) : List ℕ :=
  (List.range (dc3N0 n)).map (fun t => 3 * t + 1) ++
  (List.range (dc3N2 n)).map (fun t => 3 * t + 2)

theorem length_dc3SamplePos (n : ℕ) : (dc3SamplePos n).length = dc3N12 n := by
  simp [dc3SamplePos, dc3N12]

theorem dc3PosTo12_from12 {n j : ℕ} (_hj : j < dc3N12 n) :
    dc3PosTo12 n (dc3From12 n j) = j := by
  unfold dc3PosTo12 dc3From12
  by_cases h : j < dc3N0 n
  · simp only [h, ↓reduceIte]
    have hm : (3 * j + 1) % 3 = 1 := by omega
    simp only [hm, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have hm : (3 * (j - dc3N0 n) + 2) % 3 ≠ 1 := by omega
    simp only [hm, ↓reduceIte]; omega

theorem dc3From12_posTo12 {n i : ℕ}
    (hi : (i % 3 = 1 ∧ i / 3 < dc3N0 n) ∨ (i % 3 = 2 ∧ i / 3 < dc3N2 n)) :
    dc3From12 n (dc3PosTo12 n i) = i := by
  unfold dc3PosTo12 dc3From12
  rcases hi with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
  · simp only [h1, ↓reduceIte, hlt]; omega
  · have hne : i % 3 ≠ 1 := by omega
    have hge : ¬ dc3N0 n + i / 3 < dc3N0 n := by omega
    simp only [hne, hge, ↓reduceIte]; omega

theorem dc3PosTo12_lt {n i : ℕ}
    (hi : (i % 3 = 1 ∧ i / 3 < dc3N0 n) ∨ (i % 3 = 2 ∧ i / 3 < dc3N2 n)) :
    dc3PosTo12 n i < dc3N12 n := by
  unfold dc3PosTo12 dc3N12
  rcases hi with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
  · simp only [h1, ↓reduceIte]; omega
  · have hne : i % 3 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; omega

theorem mem_dc3SamplePos_iff {n i : ℕ} :
    i ∈ dc3SamplePos n ↔
      (i % 3 = 1 ∧ i / 3 < dc3N0 n) ∨ (i % 3 = 2 ∧ i / 3 < dc3N2 n) := by
  unfold dc3SamplePos
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨h1, hlt⟩ | ⟨h2, hlt⟩)
    · exact Or.inl ⟨i / 3, hlt, by omega⟩
    · exact Or.inr ⟨i / 3, hlt, by omega⟩

theorem mem_dc3SamplePos_of_lt {n i : ℕ} (hi : i < n) (hmod : i % 3 ≠ 0) :
    i ∈ dc3SamplePos n := by
  rw [mem_dc3SamplePos_iff]
  unfold dc3N0 dc3N2
  by_cases h1 : i % 3 = 1
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem dc3From12_mem_samplePos {n j : ℕ} (hj : j < dc3N12 n) :
    dc3From12 n j ∈ dc3SamplePos n := by
  rw [mem_dc3SamplePos_iff]
  unfold dc3From12
  unfold dc3N12 at hj
  by_cases h : j < dc3N0 n
  · simp only [h, ↓reduceIte]; exact Or.inl ⟨by omega, by omega⟩
  · simp only [h, ↓reduceIte]; exact Or.inr ⟨by omega, by omega⟩

theorem dc3From12_le {n j : ℕ} (hj : j < dc3N12 n) : dc3From12 n j ≤ n := by
  unfold dc3From12
  unfold dc3N12 dc3N0 dc3N2 at hj
  unfold dc3N0
  split_ifs <;> omega

theorem dc3From12_mod_ne_zero {n j : ℕ} : dc3From12 n j % 3 ≠ 0 := by
  unfold dc3From12; split_ifs <;> omega

theorem map_dc3PosTo12_samplePos (n : ℕ) :
    (dc3SamplePos n).map (dc3PosTo12 n) = List.range (dc3N12 n) := by
  apply List.ext_getElem (by simp [length_dc3SamplePos])
  intro j hj1 hj2
  simp only [List.getElem_map, List.getElem_range]
  have hget : (dc3SamplePos n)[j]'(by simpa [length_dc3SamplePos] using hj2) = dc3From12 n j := by
    unfold dc3SamplePos dc3From12
    by_cases h : j < dc3N0 n
    · simp only [h, ↓reduceIte]
      rw [List.getElem_append_left (by simp [h])]
      simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp
  rw [hget, dc3PosTo12_from12 (by simpa using hj2)]

theorem map_dc3From12_range (n : ℕ) :
    (List.range (dc3N12 n)).map (dc3From12 n) = dc3SamplePos n := by
  apply List.ext_getElem (by simp [length_dc3SamplePos])
  intro j hj1 hj2
  simp only [List.getElem_map, List.getElem_range]
  have hsp : (dc3SamplePos n)[j]'hj2 =
      ((List.range (dc3N0 n)).map (fun t => 3 * t + 1) ++
       (List.range (dc3N2 n)).map (fun t => 3 * t + 2))[j]'(by
        simpa [dc3SamplePos] using hj2) := rfl
  rw [hsp]
  unfold dc3From12
  by_cases h : j < dc3N0 n
  · simp only [h, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h])]
    simp
  · simp only [h, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp

/-! ## Triple Radix Sort and Lexicographic Naming -/

/-- The 3-character key `(s[i], s[i+1], s[i+2])` with out-of-bounds entries padded by `0`. -/
@[expose] def dc3Triple (s : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (s.getD i 0, s.getD (i + 1) 0, s.getD (i + 2) 0)

/-- Evaluation equation for `dc3Triple`. -/
theorem dc3Triple_val (s : List ℕ) (i : ℕ) :
    dc3Triple s i = (s.getD i 0, s.getD (i + 1) 0, s.getD (i + 2) 0) := rfl

/-- Lexicographic strict order on triples of natural numbers. -/
@[expose] def tripleLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- Componentwise characterization of `tripleLt`. -/
theorem tripleLt_iff (a b : ℕ × ℕ × ℕ) :
    tripleLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))) :=
  Iff.rfl

/-- Lexicographic weak order on triples of natural numbers. -/
@[expose] def tripleLe (a b : ℕ × ℕ × ℕ) : Prop :=
  tripleLt a b ∨ a = b

/-- Characterization of `tripleLe` in terms of `tripleLt` and equality. -/
theorem tripleLe_iff (a b : ℕ × ℕ × ℕ) : tripleLe a b ↔ tripleLt a b ∨ a = b := Iff.rfl

/-- Irreflexivity of strict lexicographic triple order. -/
theorem tripleLt_irrefl (a : ℕ × ℕ × ℕ) : ¬ tripleLt a a := by
  unfold tripleLt; omega

/-- Transitivity of strict lexicographic triple order. -/
theorem tripleLt_trans {a b c : ℕ × ℕ × ℕ} (h1 : tripleLt a b) (h2 : tripleLt b c) :
    tripleLt a c := by
  unfold tripleLt at h1 h2 ⊢; omega

/-- Trichotomy of strict lexicographic triple order. -/
theorem tripleLt_trichotomy (a b : ℕ × ℕ × ℕ) :
    tripleLt a b ∨ a = b ∨ tripleLt b a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  unfold tripleLt
  rcases lt_trichotomy a1 b1 with h1 | rfl | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a2 b2 with h2 | rfl | h2
    · exact Or.inl (Or.inr ⟨rfl, Or.inl h2⟩)
    · rcases lt_trichotomy a3 b3 with h3 | rfl | h3
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- 3-pass stable counting sort of `dc3SamplePos s.length` by `(s[i], s[i+1], s[i+2])`. -/
def dc3SortSample (s : List ℕ) (K : ℕ) : List ℕ :=
  let p2 := stableCountingSort (K + 1) (fun i => s.getD (i + 2) 0) (dc3SamplePos s.length)
  let p1 := stableCountingSort (K + 1) (fun i => s.getD (i + 1) 0) p2
  stableCountingSort (K + 1) (fun i => s.getD i 0) p1

private theorem getD_le_of_bound {s : List ℕ} {K : ℕ} (hK : ∀ x ∈ s, x ≤ K) (i : ℕ) :
    s.getD i 0 ≤ K := by
  by_cases hi : i < s.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hK _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Nat.zero_le _

theorem dc3SortSample_perm {s : List ℕ} {K : ℕ} (hK : ∀ x ∈ s, x ≤ K) :
    (dc3SortSample s K).Perm (dc3SamplePos s.length) := by
  unfold dc3SortSample
  have h1 : ∀ i, s.getD i 0 < K + 1 := fun i => Nat.lt_succ_of_le (getD_le_of_bound hK i)
  exact (stableCountingSort_perm fun i _ => h1 i).trans
    ((stableCountingSort_perm fun i _ => h1 (i + 1)).trans
      (stableCountingSort_perm fun i _ => h1 (i + 2)))

theorem dc3SortSample_pairwise {s : List ℕ} {K : ℕ} :
    (dc3SortSample s K).Pairwise (fun i j => tripleLe (dc3Triple s i) (dc3Triple s j)) := by
  unfold dc3SortSample
  have h0 : (dc3SamplePos s.length).Pairwise (fun _ _ => True) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
  have h2 := stableCountingSort_pairwise (bound := K + 1) (key := fun i => s.getD (i + 2) 0) h0
  have h1 := stableCountingSort_pairwise (bound := K + 1) (key := fun i => s.getD (i + 1) 0) h2
  have h3 := stableCountingSort_pairwise (bound := K + 1) (key := fun i => s.getD i 0) h1
  refine h3.imp fun {a b} hab => ?_
  unfold tripleLe tripleLt dc3Triple
  rcases hab with hlt0 | ⟨heq0, h12⟩
  · exact Or.inl (Or.inl hlt0)
  · rcases h12 with hlt1 | ⟨heq1, h23⟩
    · exact Or.inl (Or.inr ⟨heq0, Or.inl hlt1⟩)
    · rcases h23 with hlt2 | ⟨heq2, _⟩
      · exact Or.inl (Or.inr ⟨heq0, Or.inr ⟨heq1, hlt2⟩⟩)
      · exact Or.inr (Prod.ext heq0 (Prod.ext heq1 heq2))

/-- Assign 1-based lexicographic names to the sorted sample list `sorted12` into an array of size
`dc3N12 s.length` indexed by `dc3PosTo12 s.length i`, returning `(s12Arr, numNames)`. -/
def dc3NameTriples (s : List ℕ) (sorted12 : List ℕ) : Array ℕ × ℕ :=
  let n := s.length
  let n12 := dc3N12 n
  match sorted12 with
  | [] => (Array.replicate n12 0, 0)
  | i₀ :: rest =>
    go n rest (dc3Triple s i₀) 1 ((Array.replicate n12 0).set! (dc3PosTo12 n i₀) 1)
where
  /-- Linear naming pass over sorted sample positions. -/
  go (n : ℕ) : List ℕ → ℕ × ℕ × ℕ → ℕ → Array ℕ → Array ℕ × ℕ
    | [], _, curName, arr => (arr, curName)
    | i :: rest, prevT, curName, arr =>
      let t := dc3Triple s i
      let nm := if t = prevT then curName else curName + 1
      go n rest t nm (arr.set! (dc3PosTo12 n i) nm)

private theorem size_dc3NameTriples_go (s : List ℕ) (n : ℕ) (l : List ℕ) (pt : ℕ × ℕ × ℕ)
    (cn : ℕ) (arr : Array ℕ) :
    (dc3NameTriples.go s n l pt cn arr).1.size = arr.size := by
  induction l generalizing pt cn arr with
  | nil => rfl
  | cons i rest ih =>
    unfold dc3NameTriples.go
    rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

private theorem dc3NameTriples_go_getElem?_of_not_mem (s : List ℕ) (n : ℕ) (l : List ℕ)
    (pt : ℕ × ℕ × ℕ) (cn : ℕ) (arr : Array ℕ) {idx : ℕ}
    (hx : ∀ i ∈ l, dc3PosTo12 n i ≠ idx) :
    (dc3NameTriples.go s n l pt cn arr).1[idx]? = arr[idx]? := by
  induction l generalizing pt cn arr with
  | nil => rfl
  | cons i rest ih =>
    unfold dc3NameTriples.go
    rw [ih _ _ _ (fun j hj => hx j (List.mem_cons_of_mem i hj)),
      Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have hne : dc3PosTo12 n i ≠ idx := hx i List.mem_cons_self
    simp only [hne, ↓reduceIte]

private theorem dc3NameTriples_go_spec (s : List ℕ) (l : List ℕ) (pt : ℕ × ℕ × ℕ) (cn : ℕ)
    (arr : Array ℕ)
    (hsize : arr.size = dc3N12 s.length)
    (hnod : (l.map (dc3PosTo12 s.length)).Nodup)
    (hlt : ∀ i ∈ l, dc3PosTo12 s.length i < dc3N12 s.length)
    (hge : ∀ i ∈ l, tripleLe pt (dc3Triple s i))
    (hsort : l.Pairwise (fun a b => tripleLe (dc3Triple s a) (dc3Triple s b))) :
    let res := dc3NameTriples.go s s.length l pt cn arr
    cn ≤ res.2 ∧ res.2 ≤ cn + l.length ∧
    (∀ i ∈ l, ∃ r, res.1[dc3PosTo12 s.length i]? = some r ∧ cn ≤ r ∧ r ≤ res.2 ∧
      (pt = dc3Triple s i → r = cn) ∧ (tripleLt pt (dc3Triple s i) → cn < r)) ∧
    (∀ p q (hp : p < l.length) (hq : q < l.length), p < q →
      ∀ rp rq, res.1[dc3PosTo12 s.length l[p]]? = some rp →
        res.1[dc3PosTo12 s.length l[q]]? = some rq →
        (dc3Triple s l[p] = dc3Triple s l[q] → rp = rq) ∧
        (tripleLt (dc3Triple s l[p]) (dc3Triple s l[q]) → rp < rq)) ∧
    (res.2 = cn + l.length →
      (∀ i ∈ l, tripleLt pt (dc3Triple s i)) ∧
      (∀ p q (hp : p < l.length) (hq : q < l.length), p < q →
        tripleLt (dc3Triple s l[p]) (dc3Triple s l[q]))) := by
  induction l generalizing pt cn arr with
  | nil =>
    refine ⟨le_rfl, Nat.le_add_right _ _, fun _ h => absurd h List.not_mem_nil,
      fun _ _ _ hq => by simp at hq, fun _ => ⟨fun _ h => absurd h List.not_mem_nil,
        fun _ _ _ hq => by simp at hq⟩⟩
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnod
    rw [List.pairwise_cons] at hsort
    have ha_lt : dc3PosTo12 s.length a < dc3N12 s.length := hlt a List.mem_cons_self
    have ha_ge : tripleLe pt (dc3Triple s a) := hge a List.mem_cons_self
    let ta := dc3Triple s a
    let nma := if ta = pt then cn else cn + 1
    let arr' := arr.set! (dc3PosTo12 s.length a) nma
    have hgo_eq : dc3NameTriples.go s s.length (a :: rest) pt cn arr =
        dc3NameTriples.go s s.length rest ta nma arr' := rfl
    have hsize' : arr'.size = dc3N12 s.length := by
      simp only [arr', Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsize]
    have ha_not_in : ∀ j ∈ rest, dc3PosTo12 s.length j ≠ dc3PosTo12 s.length a := fun j hj heq =>
      hnod.1 ⟨j, hj, heq⟩
    obtain ⟨hcn_le, hres_le, hmem_r, hord_r, hstrict_r⟩ := ih ta nma arr' hsize' hnod.2
      (fun i hi => hlt i (List.mem_cons_of_mem a hi)) hsort.1 hsort.2
    have ha_val : (dc3NameTriples.go s s.length (a :: rest) pt cn arr).1[dc3PosTo12 s.length a]? =
        some nma := by
      rw [hgo_eq, dc3NameTriples_go_getElem?_of_not_mem _ _ _ _ _ _ ha_not_in]
      dsimp only [arr']
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (hsize ▸ ha_lt)]
    have hnma_ge : cn ≤ nma := by dsimp only [nma]; split_ifs <;> omega
    have hnma_le : nma ≤ cn + 1 := by dsimp only [nma]; split_ifs <;> omega
    refine ⟨by rw [hgo_eq]; omega, by rw [hgo_eq]; simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi_r
      · refine ⟨nma, ha_val, hnma_ge, hcn_le, ?_, ?_⟩
        · intro heq; dsimp only [nma, ta]; simp only [heq.symm, ↓reduceIte]
        · intro hlt'; dsimp only [nma, ta]
          have hne : dc3Triple s i ≠ pt := fun h => tripleLt_irrefl pt (h ▸ hlt')
          simp only [hne, ↓reduceIte]; omega
      · obtain ⟨rx, hrx, hge_a, hle_a, heq_a, hlt_a⟩ := hmem_r i hi_r
        refine ⟨rx, hrx, by omega, hle_a, ?_, ?_⟩
        · intro hpt_i
          have hta_eq : ta = pt := by
            rcases ha_ge with h1 | h1
            · rcases hsort.1 i hi_r with h2 | h2
              · exact absurd (hpt_i ▸ tripleLt_trans h1 h2) (tripleLt_irrefl _)
              · exact absurd (hpt_i ▸ h2 ▸ h1) (tripleLt_irrefl _)
            · exact h1.symm
          have hnma_eq : nma = cn := by dsimp only [nma]; simp only [hta_eq, ↓reduceIte]
          rw [heq_a (hta_eq.trans hpt_i), hnma_eq]
        · intro hpt_i
          by_cases hta_eq : ta = pt
          · have := hlt_a (hta_eq.symm ▸ hpt_i); omega
          · have hnma_gt : cn < nma := by dsimp only [nma]; simp only [hta_eq, ↓reduceIte]; omega
            omega
    · intro p q hp hq hpq rp rq hrp hrq
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          simp only [List.getElem_cons_zero] at hrp ⊢
          simp only [List.getElem_cons_succ] at hrq ⊢
          have hrp_eq : rp = nma := Option.some.inj (hrp.symm.trans ha_val)
          subst hrp_eq
          have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
          obtain ⟨rx, hrx, _, _, heq_a, hlt_a⟩ := hmem_r rest[q'] (List.getElem_mem hq')
          have hrq_eq : rq = rx := Option.some.inj (hrq.symm.trans hrx)
          subst hrq_eq
          exact ⟨fun h => (heq_a h).symm, fun h => hlt_a h⟩
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' =>
          simp only [List.getElem_cons_succ] at hrp hrq ⊢
          exact hord_r p' q' (by simp only [List.length_cons] at hp; omega)
            (by simp only [List.length_cons] at hq; omega) (by omega) rp rq hrp hrq
    · intro hfull
      rw [hgo_eq] at hfull
      simp only [List.length_cons] at hfull
      have hnma_eq : nma = cn + 1 := by omega
      have hta_ne : ta ≠ pt := by
        intro heq; dsimp only [nma] at hnma_eq; simp only [heq, ↓reduceIte] at hnma_eq; omega
      have hpt_lt_a : tripleLt pt ta := by
        rcases ha_ge with h1 | h1
        · exact h1
        · exact absurd h1.symm hta_ne
      have hfull_r : (dc3NameTriples.go s s.length rest ta nma arr').2 = nma + rest.length := by
        omega
      obtain ⟨hrest_gt, hrest_pw⟩ := hstrict_r hfull_r
      refine ⟨fun i hi => ?_, fun p q hp hq hpq => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi_r
        · exact hpt_lt_a
        · exact tripleLt_trans hpt_lt_a (hrest_gt i hi_r)
      · cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
            exact hrest_gt rest[q'] (List.getElem_mem hq')
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            simp only [List.getElem_cons_succ]
            exact hrest_pw p' q' (by simp only [List.length_cons] at hp; omega)
              (by simp only [List.length_cons] at hq; omega) (by omega)

/-- Exact specification of `dc3NameTriples`: `s12` has length `dc3N12 s.length`, entries in
`[1, numNames]` (`numNames ≤ dc3N12 s.length`), strictly preserves triple order (`tripleLt` and
`=`), and when `numNames = dc3N12 s.length`, `sorted12.map (dc3PosTo12 s.length)` is already
strictly sorted by `s12` first characters. -/
theorem dc3NameTriples_spec {s : List ℕ} {K : ℕ} (hK : ∀ x ∈ s, x ≤ K) :
    let sorted12 := dc3SortSample s K
    let res := dc3NameTriples s sorted12
    let n := s.length
    res.1.size = dc3N12 n ∧
    res.2 ≤ dc3N12 n ∧
    (∀ j, j < dc3N12 n → ∃ r, res.1[j]? = some r ∧ 1 ≤ r ∧ r ≤ res.2) ∧
    (∀ j₁ j₂, j₁ < dc3N12 n → j₂ < dc3N12 n → ∀ r₁ r₂,
      res.1[j₁]? = some r₁ → res.1[j₂]? = some r₂ →
        (r₁ < r₂ ↔ tripleLt (dc3Triple s (dc3From12 n j₁)) (dc3Triple s (dc3From12 n j₂))) ∧
        (r₁ = r₂ ↔ dc3Triple s (dc3From12 n j₁) = dc3Triple s (dc3From12 n j₂))) ∧
    (res.2 = dc3N12 n →
      (sorted12.map (dc3PosTo12 n)).Pairwise
        (fun a b => tripleLt (dc3Triple s (dc3From12 n a)) (dc3Triple s (dc3From12 n b)))) := by
  dsimp only
  set n := s.length
  set sorted12 := dc3SortSample s K
  have hperm : sorted12.Perm (dc3SamplePos n) := dc3SortSample_perm hK
  have hperm_map : (sorted12.map (dc3PosTo12 n)).Perm (List.range (dc3N12 n)) := by
    rw [← map_dc3PosTo12_samplePos n]; exact hperm.map _
  have hnod : (sorted12.map (dc3PosTo12 n)).Nodup := hperm_map.nodup_iff.mpr List.nodup_range
  have hlen : sorted12.length = dc3N12 n := by rw [hperm.length_eq, length_dc3SamplePos]
  have hpw : sorted12.Pairwise (fun a b => tripleLe (dc3Triple s a) (dc3Triple s b)) :=
    dc3SortSample_pairwise
  have hmem_s : ∀ i, i ∈ sorted12 ↔ i ∈ dc3SamplePos n := fun i => hperm.mem_iff
  have hmem_lt : ∀ i ∈ sorted12, dc3PosTo12 n i < dc3N12 n := fun i hi =>
    dc3PosTo12_lt (mem_dc3SamplePos_iff.mp ((hmem_s i).mp hi))
  cases hs : sorted12 with
  | nil =>
    have hn0 : dc3N12 n = 0 := by rw [← hlen, hs]; rfl
    refine ⟨by simp [dc3NameTriples, n], by simp [dc3NameTriples],
      fun j hj => by omega, fun j₁ _ hj₁ => by omega, fun _ => by simp⟩
  | cons i₀ rest =>
    rw [hs] at hnod hlen hpw hmem_s hmem_lt
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnod
    rw [List.pairwise_cons] at hpw
    have hi₀_lt : dc3PosTo12 n i₀ < dc3N12 n := hmem_lt i₀ List.mem_cons_self
    let arr₀ := (Array.replicate (dc3N12 n) 0).set! (dc3PosTo12 n i₀) 1
    have hsize₀ : arr₀.size = dc3N12 n := by
      simp [arr₀, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    have hi₀_not_in : ∀ j ∈ rest, dc3PosTo12 n j ≠ dc3PosTo12 n i₀ := fun j hj heq =>
      hnod.1 ⟨j, hj, heq⟩
    obtain ⟨h1_le, hres_le, hmem_r, hord_r, hstrict_r⟩ := dc3NameTriples_go_spec s rest
      (dc3Triple s i₀) 1 arr₀ hsize₀ hnod.2
      (fun i hi => hmem_lt i (List.mem_cons_of_mem i₀ hi)) hpw.1 hpw.2
    have hres_eq : dc3NameTriples s (i₀ :: rest) =
        dc3NameTriples.go s s.length rest (dc3Triple s i₀) 1 arr₀ := rfl
    have hsize_res : (dc3NameTriples s (i₀ :: rest)).1.size = dc3N12 n := by
      rw [hres_eq, size_dc3NameTriples_go, hsize₀]
    have hi₀_val : (dc3NameTriples s (i₀ :: rest)).1[dc3PosTo12 n i₀]? = some 1 := by
      rw [hres_eq, dc3NameTriples_go_getElem?_of_not_mem _ _ _ _ _ _ hi₀_not_in]
      dsimp only [arr₀]
      rw [Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt (by rw [Array.size_replicate]; exact hi₀_lt)]
    have hbounds : ∀ j < dc3N12 n,
        ∃ r, (dc3NameTriples s (i₀ :: rest)).1[j]? = some r ∧
          1 ≤ r ∧ r ≤ (dc3NameTriples s (i₀ :: rest)).2 := by
      intro j hj
      have hmem_j : dc3From12 n j ∈ i₀ :: rest := (hmem_s _).mpr (dc3From12_mem_samplePos hj)
      have hidx : dc3PosTo12 n (dc3From12 n j) = j := dc3PosTo12_from12 hj
      rcases List.mem_cons.mp hmem_j with heq | hr
      · rw [heq] at hidx
        exact ⟨1, hidx ▸ hi₀_val, le_rfl, h1_le⟩
      · obtain ⟨r, hr_val, h1, h2, _, _⟩ := hmem_r _ hr
        exact ⟨r, by rwa [hidx] at hr_val, h1, h2⟩
    have hord_pos : ∀ p q (hp : p < (i₀ :: rest).length) (hq : q < (i₀ :: rest).length),
        p < q → ∀ rp rq,
          (dc3NameTriples s (i₀ :: rest)).1[dc3PosTo12 n (i₀ :: rest)[p]]? = some rp →
          (dc3NameTriples s (i₀ :: rest)).1[dc3PosTo12 n (i₀ :: rest)[q]]? = some rq →
          (dc3Triple s (i₀ :: rest)[p] = dc3Triple s (i₀ :: rest)[q] → rp = rq) ∧
          (tripleLt (dc3Triple s (i₀ :: rest)[p]) (dc3Triple s (i₀ :: rest)[q]) → rp < rq) := by
      intro p q hp hq hpq rp rq hrp hrq
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          simp only [List.getElem_cons_zero] at hrp ⊢
          simp only [List.getElem_cons_succ] at hrq ⊢
          have hrp1 : rp = 1 := Option.some.inj (hrp.symm.trans hi₀_val)
          subst hrp1
          have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
          obtain ⟨rx, hrx, _, _, heq_t, hlt_t⟩ := hmem_r rest[q'] (List.getElem_mem hq')
          have hrq_eq : rq = rx := Option.some.inj (hrq.symm.trans hrx)
          subst hrq_eq
          exact ⟨fun h => (heq_t h).symm, fun h => hlt_t h⟩
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' =>
          simp only [List.getElem_cons_succ] at hrp hrq ⊢
          exact hord_r p' q' (by simp only [List.length_cons] at hp; omega)
            (by simp only [List.length_cons] at hq; omega) (by omega) rp rq hrp hrq
    have hord_dir : ∀ j₁ j₂ (hj₁ : j₁ < dc3N12 n) (hj₂ : j₂ < dc3N12 n) r₁ r₂,
        (dc3NameTriples s (i₀ :: rest)).1[j₁]? = some r₁ →
        (dc3NameTriples s (i₀ :: rest)).1[j₂]? = some r₂ →
        (dc3Triple s (dc3From12 n j₁) = dc3Triple s (dc3From12 n j₂) → r₁ = r₂) ∧
        (tripleLt (dc3Triple s (dc3From12 n j₁)) (dc3Triple s (dc3From12 n j₂)) → r₁ < r₂) := by
      intro j₁ j₂ hj₁ hj₂ r₁ r₂ hr₁ hr₂
      obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem ((hmem_s _).mpr (dc3From12_mem_samplePos hj₁))
      obtain ⟨q, hq, hqj⟩ := List.getElem_of_mem ((hmem_s _).mpr (dc3From12_mem_samplePos hj₂))
      have hp_idx : dc3PosTo12 n (i₀ :: rest)[p] = j₁ := by rw [hpi, dc3PosTo12_from12 hj₁]
      have hq_idx : dc3PosTo12 n (i₀ :: rest)[q] = j₂ := by rw [hqj, dc3PosTo12_from12 hj₂]
      have hpw_all : (i₀ :: rest).Pairwise (fun a b => tripleLe (dc3Triple s a) (dc3Triple s b)) :=
        List.pairwise_cons.mpr hpw
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have h := hord_pos p q hp hq hpq r₁ r₂ (hp_idx.symm ▸ hr₁) (hq_idx.symm ▸ hr₂)
        rwa [hpi, hqj] at h
      · have hjeq : j₁ = j₂ := hp_idx.symm.trans hq_idx
        subst hjeq
        have hrr : r₁ = r₂ := Option.some.inj (hr₁.symm.trans hr₂)
        exact ⟨fun _ => hrr, fun h => absurd h (tripleLt_irrefl _)⟩
      · have hle := List.pairwise_iff_getElem.mp hpw_all q p hq hp hqp
        rw [hpi, hqj] at hle
        obtain ⟨heq_qp, _⟩ := hord_pos q p hq hp hqp r₂ r₁ (hq_idx.symm ▸ hr₂) (hp_idx.symm ▸ hr₁)
        rw [hpi, hqj] at heq_qp
        refine ⟨fun h => (heq_qp h.symm).symm, fun h => ?_⟩
        rcases hle with hlt' | heq'
        · exact absurd (tripleLt_trans h hlt') (tripleLt_irrefl _)
        · exact absurd (heq' ▸ h) (tripleLt_irrefl _)
    refine ⟨hsize_res, by rw [hres_eq]; simp only [List.length_cons] at hlen; omega,
      hbounds, ?_, ?_⟩
    · intro j₁ j₂ hj₁ hj₂ r₁ r₂ hr₁ hr₂
      obtain ⟨heq12, hlt12⟩ := hord_dir j₁ j₂ hj₁ hj₂ r₁ r₂ hr₁ hr₂
      obtain ⟨heq21, hlt21⟩ := hord_dir j₂ j₁ hj₂ hj₁ r₂ r₁ hr₂ hr₁
      constructor
      · constructor
        · intro hlt
          rcases tripleLt_trichotomy (dc3Triple s (dc3From12 n j₁))
              (dc3Triple s (dc3From12 n j₂)) with h | h | h
          · exact h
          · exact absurd (heq12 h) (ne_of_lt hlt)
          · exact absurd (hlt21 h) (lt_asymm hlt)
        · exact hlt12
      · constructor
        · intro heq
          rcases tripleLt_trichotomy (dc3Triple s (dc3From12 n j₁))
              (dc3Triple s (dc3From12 n j₂)) with h | h | h
          · exact absurd heq (ne_of_lt (hlt12 h))
          · exact h
          · exact absurd heq.symm (ne_of_lt (hlt21 h))
        · exact heq12
    · intro hfull
      rw [hres_eq] at hfull
      simp only [List.length_cons] at hlen
      obtain ⟨hrest_gt, hrest_pw⟩ := hstrict_r (by omega)
      rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [List.length_map] at hp hq
      simp only [List.getElem_map]
      have hfrom : ∀ k (hk : k < (i₀ :: rest).length),
          dc3From12 n (dc3PosTo12 n (i₀ :: rest)[k]) = (i₀ :: rest)[k] := fun k hk =>
        dc3From12_posTo12 (mem_dc3SamplePos_iff.mp ((hmem_s _).mp (List.getElem_mem hk)))
      rw [hfrom p hp, hfrom q hq]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
          exact hrest_gt rest[q'] (List.getElem_mem hq')
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' =>
          simp only [List.getElem_cons_succ]
          exact hrest_pw p' q' (by simp only [List.length_cons] at hp; omega)
            (by simp only [List.length_cons] at hq; omega) (by omega)

/-! ## Zero-Sentinel Uniqueness & Suffix Order Equivalence on `B₁' ∪ B₂` -/

private theorem cons_lt_cons_iff {a b : ℕ} {u v : List ℕ} :
    (a :: u < b :: v) ↔ a < b ∨ (a = b ∧ u < v) := by
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons htail => exact Or.inr ⟨rfl, htail⟩
  · rintro (hlt | ⟨rfl, htail⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons htail

private theorem getD_pos_of_lt {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {i : ℕ} (hi : i < s.length) :
    1 ≤ s.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hpos _ (List.getElem_mem hi)

private theorem getD_eq_zero_of_ge {s : List ℕ} {i : ℕ} (hi : s.length ≤ i) :
    s.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem getD_eq_getElem {s : List ℕ} {i : ℕ} (hi : i < s.length) :
    s.getD i 0 = s[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Comparing 1 character with `0`-padding agrees with suffix `<` when `s` has entries `≥ 1`. -/
theorem drop_lt_step {s : List ℕ} {p q : ℕ} :
    (s.getD p 0 < s.getD q 0 → s.drop p < s.drop q) ∧
    (s.getD p 0 = s.getD q 0 → p < s.length → q < s.length →
      (s.drop p < s.drop q ↔ s.drop (p + 1) < s.drop (q + 1))) := by
  constructor
  · intro hlt
    by_cases hp : p < s.length
    · by_cases hq : q < s.length
      · rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hq, cons_lt_cons_iff]
        rw [getD_eq_getElem hp, getD_eq_getElem hq] at hlt
        exact Or.inl hlt
      · have hq0 := getD_eq_zero_of_ge (not_lt.mp hq); omega
    · by_cases hq : q < s.length
      · rw [List.drop_of_length_le (not_lt.mp hp), List.drop_eq_getElem_cons hq]
        exact List.Lex.nil
      · have hp0 := getD_eq_zero_of_ge (not_lt.mp hp)
        have hq0 := getD_eq_zero_of_ge (not_lt.mp hq); omega
  · intro heq hp hq
    rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hq, cons_lt_cons_iff]
    rw [getD_eq_getElem hp, getD_eq_getElem hq] at heq
    simp [heq]

/-- If `dc3Triple s p < dc3Triple s q` on a positive string `s`, then `s.drop p < s.drop q`. -/
theorem tripleLt_imp_drop_lt {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {p q : ℕ}
    (hlt : tripleLt (dc3Triple s p) (dc3Triple s q)) : s.drop p < s.drop q := by
  unfold tripleLt dc3Triple at hlt
  dsimp only at hlt
  rcases hlt with h0 | ⟨heq0, h1 | ⟨heq1, h2⟩⟩
  · exact (drop_lt_step).1 h0
  · have hp0 : p < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have h1_0 := getD_eq_zero_of_ge (show s.length ≤ p + 1 by omega)
      by_cases hq : q < s.length
      · have := getD_pos_of_lt hpos hq; omega
      · have := getD_eq_zero_of_ge (show s.length ≤ q + 1 by omega); omega
    have hq0 : q < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have := getD_pos_of_lt hpos hp0; omega
    exact ((drop_lt_step).2 heq0 hp0 hq0).mpr ((drop_lt_step).1 h1)
  · have hp0 : p < s.length := by
      by_contra h
      have h2p := getD_eq_zero_of_ge (show s.length ≤ p + 2 by omega)
      have h0p := getD_eq_zero_of_ge (not_lt.mp h)
      by_cases hq : q < s.length
      · have := getD_pos_of_lt hpos hq; omega
      · have := getD_eq_zero_of_ge (show s.length ≤ q + 2 by omega); omega
    have hq0 : q < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have := getD_pos_of_lt hpos hp0; omega
    have hp1 : p + 1 < s.length := by
      by_contra h
      have h1p := getD_eq_zero_of_ge (not_lt.mp h)
      by_cases hq1 : q + 1 < s.length
      · have := getD_pos_of_lt hpos hq1; omega
      · have h2q := getD_eq_zero_of_ge (show s.length ≤ q + 2 by omega); omega
    have hq1 : q + 1 < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have := getD_pos_of_lt hpos hp1; omega
    exact ((drop_lt_step).2 heq0 hp0 hq0).mpr
      (((drop_lt_step).2 heq1 hp1 hq1).mpr ((drop_lt_step).1 h2))

/-- Equal triples on a positive string either force `p = q` (when hitting the end) or imply both
`p + 3 ≤ s.length` and `q + 3 ≤ s.length` with 3-step suffix reduction. -/
private theorem tripleEq_cases {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) {p q : ℕ}
    (hp : p ≤ s.length) (hq : q ≤ s.length) (heq : dc3Triple s p = dc3Triple s q) :
    p = q ∨ (p + 3 ≤ s.length ∧ q + 3 ≤ s.length ∧
      (s.drop p < s.drop q ↔ s.drop (p + 3) < s.drop (q + 3))) := by
  unfold dc3Triple at heq
  have h0 : s.getD p 0 = s.getD q 0 := congrArg Prod.fst heq
  have h1 : s.getD (p + 1) 0 = s.getD (q + 1) 0 := congrArg (fun x => x.2.1) heq
  have h2 : s.getD (p + 2) 0 = s.getD (q + 2) 0 := congrArg (fun x => x.2.2) heq
  by_cases hp3 : p + 3 ≤ s.length
  · have hq0 : q < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have := getD_pos_of_lt hpos (by omega : p < s.length); omega
    have hq1 : q + 1 < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have := getD_pos_of_lt hpos (by omega : p + 1 < s.length); omega
    have hq2 : q + 2 < s.length := by
      by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
      have := getD_pos_of_lt hpos (by omega : p + 2 < s.length); omega
    refine Or.inr ⟨hp3, by omega, ?_⟩
    rw [(drop_lt_step).2 h0 (by omega) hq0,
      (drop_lt_step).2 h1 (by omega) hq1,
      (drop_lt_step).2 h2 (by omega) hq2]
  · left
    have hq3 : ¬ q + 3 ≤ s.length := by
      intro hq3'
      have := getD_pos_of_lt hpos (by omega : q + 2 < s.length)
      have := getD_eq_zero_of_ge (show s.length ≤ p + 2 by omega); omega
    by_cases hp0 : p < s.length
    · have hq0 : q < s.length := by
        by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
        have := getD_pos_of_lt hpos hp0; omega
      by_cases hp1 : p + 1 < s.length
      · have hq1 : q + 1 < s.length := by
          by_contra h; have := getD_eq_zero_of_ge (not_lt.mp h)
          have := getD_pos_of_lt hpos hp1; omega
        omega
      · have hq1 : ¬ q + 1 < s.length := by
          intro hq1'; have := getD_pos_of_lt hpos hq1'
          have := getD_eq_zero_of_ge (not_lt.mp hp1); omega
        omega
    · have hq0 : ¬ q < s.length := by
        intro hq0'; have := getD_pos_of_lt hpos hq0'
        have := getD_eq_zero_of_ge (not_lt.mp hp0); omega
      omega

/-- **Core DC3 Correctness Theorem (Reduced-String Suffix Order Equivalence)**:
For any positive string `s` of length `n ≥ 3` and reduced triple-name string `s12` of length
`dc3N12 n` preserving `tripleLt` and `=`, suffix order on `s12` is identical to suffix order on
`s` at the corresponding sample positions `dc3From12 n a` and `dc3From12 n b`. -/
theorem dc3_reduced_drop_lt_iff {s s12 : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x)
    (hlen12 : s12.length = dc3N12 s.length)
    (hord : ∀ a b (ha : a < dc3N12 s.length) (hb : b < dc3N12 s.length),
      (s12[a]'(hlen12 ▸ ha) < s12[b]'(hlen12 ▸ hb) ↔
        tripleLt (dc3Triple s (dc3From12 s.length a)) (dc3Triple s (dc3From12 s.length b))) ∧
      (s12[a]'(hlen12 ▸ ha) = s12[b]'(hlen12 ▸ hb) ↔
        dc3Triple s (dc3From12 s.length a) = dc3Triple s (dc3From12 s.length b)))
    {a b : ℕ} (ha : a < dc3N12 s.length) (hb : b < dc3N12 s.length) :
    s12.drop a < s12.drop b ↔ s.drop (dc3From12 s.length a) < s.drop (dc3From12 s.length b) := by
  set n := s.length
  have hgo : ∀ k, ∀ a b, a < dc3N12 n → b < dc3N12 n → (dc3N12 n - a) + (dc3N12 n - b) ≤ k →
      (s12.drop a < s12.drop b ↔ s.drop (dc3From12 n a) < s.drop (dc3From12 n b)) := by
    intro k
    induction k with
    | zero => intro a b ha hb hk; omega
    | succ k ih =>
      intro a b ha hb hk
      have ha' : a < s12.length := hlen12 ▸ ha
      have hb' : b < s12.length := hlen12 ▸ hb
      rw [List.drop_eq_getElem_cons ha', List.drop_eq_getElem_cons hb', cons_lt_cons_iff]
      rcases lt_trichotomy s12[a] s12[b] with hlt | heq | hgt
      · have ht := (hord a b ha hb).1.mp hlt
        simp only [hlt, true_or, true_iff]
        exact tripleLt_imp_drop_lt hpos ht
      · have hteq := (hord a b ha hb).2.mp heq
        simp only [heq, lt_irrefl, false_or, true_and]
        rcases tripleEq_cases hpos (dc3From12_le ha) (dc3From12_le hb) hteq with
            hpeq | ⟨hp3, hq3, hred⟩
        · have hab : a = b := by
            have := congrArg (dc3PosTo12 n) hpeq
            rwa [dc3PosTo12_from12 ha, dc3PosTo12_from12 hb] at this
          subst hab
          simp
        · rw [hred]
          have hstep : ∀ x (hx : x < dc3N12 n), dc3From12 n x + 3 ≤ n →
              (dc3From12 n x + 3 = n ∧ x + 1 = dc3N12 n ∧ n % 3 = 2) ∨
              (x + 1 < dc3N12 n ∧ dc3From12 n (x + 1) = dc3From12 n x + 3) := by
            intro x hx hx3
            unfold dc3From12 at hx3 ⊢
            unfold dc3N12 dc3N0 dc3N2 at hx
            unfold dc3N0 at hx3 ⊢
            by_cases hx0 : x < (n + 2) / 3
            · simp only [hx0, ↓reduceIte] at hx3 ⊢
              have hx1 : x + 1 < (n + 2) / 3 := by omega
              right; refine ⟨by unfold dc3N12 dc3N0 dc3N2; omega, ?_⟩
              simp only [hx1, ↓reduceIte]; omega
            · simp only [hx0, ↓reduceIte] at hx3 ⊢
              by_cases hlast : x + 1 = (n + 2) / 3 + n / 3
              · left; exact ⟨by omega, by unfold dc3N12 dc3N0 dc3N2; exact hlast, by omega⟩
              · right
                have hge : ¬ x + 1 < (n + 2) / 3 := by omega
                refine ⟨by unfold dc3N12 dc3N0 dc3N2; omega, ?_⟩
                simp only [hge, ↓reduceIte]; omega
          rcases hstep a ha hp3 with ⟨ha_end, ha1, hn2⟩ | ⟨ha1, hfa1⟩ <;>
          rcases hstep b hb hq3 with ⟨hb_end, hb1, _⟩ | ⟨hb1, hfb1⟩
          · rw [ha_end, hb_end, List.drop_of_length_le le_rfl,
              List.drop_of_length_le (show s12.length ≤ a + 1 by omega),
              List.drop_of_length_le (show s12.length ≤ b + 1 by omega)]
          · have hfb_lt : dc3From12 n (b + 1) < n := by
              unfold dc3From12; unfold dc3N12 dc3N0 dc3N2 at hb1; unfold dc3N0
              split_ifs <;> omega
            rw [ha_end, ← hfb1, List.drop_of_length_le le_rfl,
              List.drop_of_length_le (show s12.length ≤ a + 1 by omega),
              List.drop_eq_getElem_cons (show b + 1 < s12.length by omega),
              List.drop_eq_getElem_cons hfb_lt]
            exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
          · have hfa_lt : dc3From12 n (a + 1) < n := by
              unfold dc3From12; unfold dc3N12 dc3N0 dc3N2 at ha1; unfold dc3N0
              split_ifs <;> omega
            rw [hb_end, ← hfa1, List.drop_of_length_le le_rfl,
              List.drop_of_length_le (show s12.length ≤ b + 1 by omega),
              List.drop_eq_getElem_cons (show a + 1 < s12.length by omega),
              List.drop_eq_getElem_cons hfa_lt]
            simp
          · rw [← hfa1, ← hfb1]
            exact ih (a + 1) (b + 1) ha1 hb1 (by omega)
      · have hnot : ¬ s12[a] < s12[b] := lt_asymm hgt
        have hne : s12[a] ≠ s12[b] := ne_of_gt hgt
        simp only [hnot, hne, false_and, or_false, false_iff]
        have ht := (hord b a hb ha).1.mp hgt
        exact lt_asymm (tripleLt_imp_drop_lt hpos ht)
  exact hgo ((dc3N12 n - a) + (dc3N12 n - b)) a b ha hb le_rfl

/-! ## Rank Array, `B₀` Sorting, Two-Pointer Merge, and Full `dc3` -/

/-- 1-based inverse rank array of `sa12`: `rk[sa12[r]] = r + 1`. -/
def dc3Rank12 (n : ℕ) (sa12 : List ℕ) : Array ℕ :=
  go sa12 1 (Array.replicate (dc3N12 n) 0)
where
  /-- Scatter 1-based ranks into `rk`. -/
  go : List ℕ → ℕ → Array ℕ → Array ℕ
    | [], _, rk => rk
    | j :: rest, r, rk => go rest (r + 1) (rk.set! j r)

private theorem size_dc3Rank12_go (l : List ℕ) (r : ℕ) (rk : Array ℕ) :
    (dc3Rank12.go l r rk).size = rk.size := by
  induction l generalizing r rk with
  | nil => rfl
  | cons j rest ih => rw [dc3Rank12.go, ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

private theorem dc3Rank12_go_getElem?_of_not_mem (l : List ℕ) (r : ℕ) (rk : Array ℕ) {x : ℕ}
    (hx : x ∉ l) : (dc3Rank12.go l r rk)[x]? = rk[x]? := by
  induction l generalizing r rk with
  | nil => rfl
  | cons j rest ih =>
    rw [List.mem_cons, not_or] at hx
    rw [dc3Rank12.go, ih _ _ hx.2, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp only [Ne.symm hx.1, ↓reduceIte]

private theorem dc3Rank12_go_getElem? {l : List ℕ} (hl : l.Nodup) (r : ℕ) {rk : Array ℕ}
    (hlt : ∀ j ∈ l, j < rk.size) (k : ℕ) (hk : k < l.length) :
    (dc3Rank12.go l r rk)[l[k]]? = some (r + k) := by
  induction l generalizing r rk k with
  | nil => simp at hk
  | cons j rest ih =>
    rw [List.nodup_cons] at hl
    have hj : j < rk.size := hlt j List.mem_cons_self
    rw [dc3Rank12.go]
    cases k with
    | zero =>
      rw [List.getElem_cons_zero, dc3Rank12_go_getElem?_of_not_mem _ _ _ hl.1,
        Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hj, Nat.add_zero]
    | succ k =>
      rw [List.getElem_cons_succ, ih hl.2 (r + 1) (fun x hx => by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact hlt x (List.mem_cons_of_mem j hx)) k (by simp only [List.length_cons] at hk; omega)]
      congr 1; omega

/-- Lookup rank in `rk12` for position `pos` with `pos % 3 ≠ 0`, returning `0` if `pos ≥ n`. -/
def dc3GetRank12 (n : ℕ) (rk12 : Array ℕ) (pos : ℕ) : ℕ :=
  if pos < n then rk12.getD (dc3PosTo12 n pos) 0 else 0

/-- Exact rank comparison lemma for `dc3GetRank12`: for any `p, q` with `p % 3 ≠ 0` and
`q % 3 ≠ 0` and `p ≠ q`, `dc3GetRank12 n rk12 p < dc3GetRank12 n rk12 q ↔ s.drop p < s.drop q`. -/
private theorem dc3GetRank12_lt_iff {s : List ℕ} {sa12 : List ℕ}
    (hperm : sa12.Perm (List.range (dc3N12 s.length)))
    (hsort : sa12.Pairwise
      (fun a b => s.drop (dc3From12 s.length a) < s.drop (dc3From12 s.length b)))
    {p q : ℕ} (hp_mod : p % 3 ≠ 0) (hq_mod : q % 3 ≠ 0) (hpq : p ≠ q)
    (hp_le : p ≤ s.length) (hq_le : q ≤ s.length) :
    dc3GetRank12 s.length (dc3Rank12 s.length sa12) p <
      dc3GetRank12 s.length (dc3Rank12 s.length sa12) q ↔ s.drop p < s.drop q := by
  let n := s.length
  let rk12 := dc3Rank12 n sa12
  have hnod : sa12.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlt_sa : ∀ j ∈ sa12, j < dc3N12 n := fun j hj =>
    List.mem_range.mp (hperm.mem_iff.mp hj)
  have hrk_lookup : ∀ pos (hpos : pos < n), pos % 3 ≠ 0 →
      ∃ (r : ℕ) (hr : r < sa12.length), sa12[r] = dc3PosTo12 n pos ∧
        dc3GetRank12 n rk12 pos = r + 1 := by
    intro pos hpos hmod
    have hmem_s := mem_dc3SamplePos_of_lt hpos hmod
    have hj_lt := dc3PosTo12_lt (mem_dc3SamplePos_iff.mp hmem_s)
    obtain ⟨r, hr, hsar⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr hj_lt))
    refine ⟨r, hr, hsar, ?_⟩
    unfold dc3GetRank12
    simp only [hpos, ↓reduceIte, Array.getD]
    have hval := dc3Rank12_go_getElem? hnod 1 (rk := Array.replicate (dc3N12 n) 0)
      (fun j hj => by rw [Array.size_replicate]; exact hlt_sa j hj) r hr
    rw [hsar] at hval
    have hsz : rk12.size = dc3N12 n := by
      unfold rk12 dc3Rank12; rw [size_dc3Rank12_go, Array.size_replicate]
    have hlt_rk : dc3PosTo12 n pos < rk12.size := hsz ▸ hj_lt
    change (if h : dc3PosTo12 n pos < rk12.size then rk12[dc3PosTo12 n pos] else 0) = r + 1
    simp only [hlt_rk, ↓reduceDIte]
    have hget : rk12[dc3PosTo12 n pos]? = some rk12[dc3PosTo12 n pos] :=
      Array.getElem?_eq_getElem hlt_rk
    have : some rk12[dc3PosTo12 n pos] = some (1 + r) := hget.symm.trans hval
    have := Option.some.inj this
    omega
  by_cases hp : p < n
  · by_cases hq : q < n
    · obtain ⟨rp, hrp, hsap, hvalp⟩ := hrk_lookup p hp hp_mod
      obtain ⟨rq, hrq, hsaq, hvalq⟩ := hrk_lookup q hq hq_mod
      rw [hvalp, hvalq]
      have hfp : dc3From12 n sa12[rp] = p := by
        rw [hsap]
        exact dc3From12_posTo12 (mem_dc3SamplePos_iff.mp (mem_dc3SamplePos_of_lt hp hp_mod))
      have hfq : dc3From12 n sa12[rq] = q := by
        rw [hsaq]
        exact dc3From12_posTo12 (mem_dc3SamplePos_iff.mp (mem_dc3SamplePos_of_lt hq hq_mod))
      constructor
      · intro hlt
        have hdrop := List.pairwise_iff_getElem.mp hsort rp rq hrp hrq (by omega)
        rwa [hfp, hfq] at hdrop
      · intro hdrop
        rcases lt_trichotomy rp rq with h | rfl | h
        · omega
        · exact absurd (hfp.symm.trans hfq) hpq
        · have hrev := List.pairwise_iff_getElem.mp hsort rq rp hrq hrp h
          rw [hfp, hfq] at hrev
          exact absurd (lt_trans hdrop hrev) (lt_irrefl _)
    · have hqn : q = n := by omega
      subst hqn
      obtain ⟨rp, _, _, hvalp⟩ := hrk_lookup p hp hp_mod
      have hvalq : dc3GetRank12 n rk12 n = 0 := by unfold dc3GetRank12; simp
      rw [hvalp, hvalq, List.drop_eq_getElem_cons hp, List.drop_of_length_le le_rfl]
      simp
  · have hpn : p = n := by omega
    subst hpn
    have hq : q < n := by omega
    obtain ⟨rq, _, _, hvalq⟩ := hrk_lookup q hq hq_mod
    have hvalp : dc3GetRank12 n rk12 n = 0 := by unfold dc3GetRank12; simp
    rw [hvalp, hvalq, List.drop_of_length_le le_rfl, List.drop_eq_getElem_cons hq]
    exact ⟨fun _ => List.Lex.nil, fun _ => by omega⟩

/-- Sort `B₀ = {0, 3, 6, …, 3(n₀-1)}` in `O(n + K)` time using `sa12` and 1 counting-sort pass. -/
def dc3SortB0 (s : List ℕ) (K : ℕ) (sa12 : List ℕ) : List ℕ :=
  let b0ByNext := (sa12.filter (fun j => decide (j < dc3N0 s.length))).map (fun j => 3 * j)
  stableCountingSort (K + 1) (fun i => s.getD i 0) b0ByNext

/-- Exact `O(1)` DC3 comparator between `i ∈ B₀` (`i % 3 = 0`) and `j ∈ B₁₂` (`j % 3 ≠ 0`). -/
def dc3Cmp (s : List ℕ) (rk12 : Array ℕ) (i j : ℕ) : Bool :=
  if j % 3 = 1 then
    decide (s.getD i 0 < s.getD j 0 ∨
      (s.getD i 0 = s.getD j 0 ∧
        dc3GetRank12 s.length rk12 (i + 1) < dc3GetRank12 s.length rk12 (j + 1)))
  else
    decide (s.getD i 0 < s.getD j 0 ∨
      (s.getD i 0 = s.getD j 0 ∧
        (s.getD (i + 1) 0 < s.getD (j + 1) 0 ∨
          (s.getD (i + 1) 0 = s.getD (j + 1) 0 ∧
            dc3GetRank12 s.length rk12 (i + 2) < dc3GetRank12 s.length rk12 (j + 2)))))

/-- Linear two-pointer merge of sorted `B₀` and sorted `B₁₂` using `dc3Cmp`. -/
def dc3Merge (s : List ℕ) (rk12 : Array ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | i :: xs, j :: ys =>
    if dc3Cmp s rk12 i j then i :: dc3Merge s rk12 xs (j :: ys)
    else j :: dc3Merge s rk12 (i :: xs) ys

private theorem dc3Cmp_eq_true_iff {s : List ℕ} {sa12 : List ℕ}
    (hpos : ∀ x ∈ s, 1 ≤ x)
    (hperm : sa12.Perm (List.range (dc3N12 s.length)))
    (hsort : sa12.Pairwise
      (fun a b => s.drop (dc3From12 s.length a) < s.drop (dc3From12 s.length b)))
    {i j : ℕ} (hi : i < s.length) (hj : j < s.length) (hi0 : i % 3 = 0) (hj0 : j % 3 ≠ 0) :
    dc3Cmp s (dc3Rank12 s.length sa12) i j = true ↔ s.drop i < s.drop j := by
  have hij : i ≠ j := by omega
  unfold dc3Cmp
  by_cases hj1 : j % 3 = 1
  · simp only [hj1, ↓reduceIte, decide_eq_true_eq]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, cons_lt_cons_iff,
      getD_eq_getElem hi, getD_eq_getElem hj]
    rw [dc3GetRank12_lt_iff hperm hsort (by omega) (by omega) (by omega) (by omega) (by omega)]
  · simp only [hj1, ↓reduceIte, decide_eq_true_eq]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, cons_lt_cons_iff,
      getD_eq_getElem hi, getD_eq_getElem hj]
    have hstep1 : (s.getD (i + 1) 0 < s.getD (j + 1) 0 ∨
        (s.getD (i + 1) 0 = s.getD (j + 1) 0 ∧
          dc3GetRank12 s.length (dc3Rank12 s.length sa12) (i + 2) <
          dc3GetRank12 s.length (dc3Rank12 s.length sa12) (j + 2))) ↔
        s.drop (i + 1) < s.drop (j + 1) := by
      by_cases hi1 : i + 1 < s.length
      · by_cases hj1' : j + 1 < s.length
        · rw [List.drop_eq_getElem_cons hi1, List.drop_eq_getElem_cons hj1', cons_lt_cons_iff,
            getD_eq_getElem hi1, getD_eq_getElem hj1']
          rw [dc3GetRank12_lt_iff hperm hsort
            (by omega) (by omega) (by omega) (by omega) (by omega)]
        · have hne : s.getD (i + 1) 0 ≠ s.getD (j + 1) 0 := by
            have := getD_pos_of_lt hpos hi1
            have := getD_eq_zero_of_ge (not_lt.mp hj1'); omega
          have hnot : ¬ s.getD (i + 1) 0 < s.getD (j + 1) 0 := by
            have := getD_eq_zero_of_ge (not_lt.mp hj1'); omega
          rw [List.drop_eq_getElem_cons hi1, List.drop_of_length_le (not_lt.mp hj1')]
          simp only [hne, hnot, false_and, or_false, false_iff]
          exact fun h => nomatch h
      · have hj1' : j + 1 < s.length := by omega
        have hlt : s.getD (i + 1) 0 < s.getD (j + 1) 0 := by
          have := getD_eq_zero_of_ge (not_lt.mp hi1)
          have := getD_pos_of_lt hpos hj1'; omega
        rw [List.drop_of_length_le (not_lt.mp hi1), List.drop_eq_getElem_cons hj1']
        exact ⟨fun _ => List.Lex.nil, fun _ => Or.inl hlt⟩
    rw [hstep1]

private theorem dc3Merge_perm (s : List ℕ) (rk12 : Array ℕ) (xs ys : List ℕ) :
    (dc3Merge s rk12 xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [dc3Merge]
  | cons i xs ihx =>
    induction ys with
    | nil => simp [dc3Merge]
    | cons j ys ihy =>
      unfold dc3Merge
      split_ifs
      · exact (ihx (j :: ys)).cons i
      · exact (ihy.cons j).trans (List.perm_middle.symm)

private theorem dc3Merge_pairwise {s : List ℕ} {rk12 : Array ℕ} {xs ys : List ℕ}
    (hxs : xs.Pairwise (fun a b => s.drop a < s.drop b))
    (hys : ys.Pairwise (fun a b => s.drop a < s.drop b))
    (hcmp : ∀ i ∈ xs, ∀ j ∈ ys, dc3Cmp s rk12 i j = true ↔ s.drop i < s.drop j)
    (hne : ∀ i ∈ xs, ∀ j ∈ ys, s.drop i ≠ s.drop j) :
    (dc3Merge s rk12 xs ys).Pairwise (fun a b => s.drop a < s.drop b) := by
  induction xs generalizing ys with
  | nil => simpa [dc3Merge] using hys
  | cons i xs ihx =>
    induction ys with
    | nil => simpa [dc3Merge] using hxs
    | cons j ys ihy =>
      have hxs' := List.pairwise_cons.mp hxs
      have hys' := List.pairwise_cons.mp hys
      unfold dc3Merge
      by_cases hc : dc3Cmp s rk12 i j = true
      · simp only [hc, ↓reduceIte, List.pairwise_cons]
        have hij : s.drop i < s.drop j := (hcmp i List.mem_cons_self j List.mem_cons_self).mp hc
        refine ⟨fun k hk => ?_, ihx hxs'.2 hys
          (fun a ha b hb => hcmp a (List.mem_cons_of_mem i ha) b hb)
          (fun a ha b hb => hne a (List.mem_cons_of_mem i ha) b hb)⟩
        have hk' := (dc3Merge_perm s rk12 xs (j :: ys)).mem_iff.mp hk
        rcases List.mem_append.mp hk' with hkx | hky
        · exact hxs'.1 k hkx
        · rcases List.mem_cons.mp hky with rfl | hky'
          · exact hij
          · exact lt_trans hij (hys'.1 k hky')
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hji : s.drop j < s.drop i := by
          have hnot : ¬ s.drop i < s.drop j := fun h =>
            hc ((hcmp i List.mem_cons_self j List.mem_cons_self).mpr h)
          have hne_ij := hne i List.mem_cons_self j List.mem_cons_self
          rcases lt_trichotomy (s.drop i) (s.drop j) with h | h | h
          · exact absurd h hnot
          · exact absurd h hne_ij
          · exact h
        refine ⟨fun k hk => ?_, ihy hys'.2
          (fun a ha b hb => hcmp a ha b (List.mem_cons_of_mem j hb))
          (fun a ha b hb => hne a ha b (List.mem_cons_of_mem j hb))⟩
        have hk' := (dc3Merge_perm s rk12 (i :: xs) ys).mem_iff.mp hk
        rcases List.mem_append.mp hk' with hkx | hky
        · rcases List.mem_cons.mp hkx with rfl | hkx'
          · exact hji
          · exact lt_trans hji (hxs'.1 k hkx')
        · exact hys'.1 k hky

/-- **Kärkkäinen–Sanders (2003) DC3 / Skew Linear-Time Suffix Array Algorithm**.
Given a string `s : List ℕ` with entries in `[1, K]`, computes `suffixArray s` in `O(|s| + K)`
time (for `K = O(|s|)`, `O(|s|)` total time and space). -/
def dc3 (s : List ℕ) (K : ℕ) : List ℕ :=
  let n := s.length
  if n = 0 then []
  else if n = 1 then [0]
  else if n = 2 then
    if s.getD 0 0 < s.getD 1 0 then [0, 1] else [1, 0]
  else
    let sorted12 := dc3SortSample s K
    let res := dc3NameTriples s sorted12
    let s12 := res.1.toList
    let numNames := res.2
    let sa12 :=
      if numNames = dc3N12 n then sorted12.map (dc3PosTo12 n)
      else if _ : s12.length < s.length then
        dc3 s12 numNames
      else []
    let rk12 := dc3Rank12 n sa12
    let sa0 := dc3SortB0 s K sa12
    let sa12Pos := (sa12.map (dc3From12 n)).filter (fun i => decide (i < n))
    dc3Merge s rk12 sa0 sa12Pos
termination_by s.length

/-- **Unconditional Correctness of DC3**: for every positive integer string `s : List ℕ` with
entries in `[1, K]`, `dc3 s K` is the exact suffix array `IsSuffixArray s (dc3 s K)`. -/
theorem isSuffixArray_dc3 (s : List ℕ) (K : ℕ) (hpos : ∀ x ∈ s, 1 ≤ x) (hK : ∀ x ∈ s, x ≤ K) :
    IsSuffixArray s (dc3 s K) := by
  induction hn : s.length using Nat.strong_induction_on generalizing s K with
  | ind n ih =>
    unfold dc3
    by_cases h0 : s.length = 0
    · simp only [h0, ↓reduceIte]
      have hs : s = [] := List.eq_nil_of_length_eq_zero h0
      subst hs; exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : s.length = 1
      · simp only [h1, ↓reduceIte]
        exact ⟨by simp [h1], by simp⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s.length = 2
        · simp only [h2, ↓reduceIte]
          match s with
          | [a, b] =>
            have h0_eq : ([a, b] : List ℕ).getD 0 0 = a := rfl
            have h1_eq : ([a, b] : List ℕ).getD 1 0 = b := rfl
            rw [h0_eq, h1_eq]
            by_cases hab : a < b
            · simp only [hab, ↓reduceIte]
              refine ⟨List.Perm.refl _, ?_⟩
              simp [cons_lt_cons_iff, hab]
            · simp only [hab, ↓reduceIte]
              refine ⟨by simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
                         exact List.Perm.swap 0 1 [], ?_⟩
              simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
                and_true, List.drop_succ_cons, List.drop_zero]
              refine ⟨?_, by simp⟩
              rw [cons_lt_cons_iff]
              rcases lt_or_eq_of_le (not_lt.mp hab) with hba | rfl
              · exact Or.inl hba
              · exact Or.inr ⟨rfl, List.Lex.nil⟩
        · simp only [h2, ↓reduceIte]
          have hge3 : 3 ≤ s.length := by omega
          have hn12_lt : dc3N12 s.length < s.length := dc3N12_lt hge3
          let sorted12 := dc3SortSample s K
          let res := dc3NameTriples s sorted12
          let s12 := res.1.toList
          let numNames := res.2
          obtain ⟨hsize12, hnum_le, hbounds12, hord12, hstrict12⟩ := dc3NameTriples_spec hK
          have hlen12 : s12.length = dc3N12 s.length := by
            dsimp only [s12]; rw [Array.length_toList]; exact hsize12
          have hlt_len : s12.length < s.length := hlen12.symm ▸ hn12_lt
          have hs12_ord : ∀ a b (ha : a < dc3N12 s.length) (hb : b < dc3N12 s.length),
              (s12[a]'(hlen12 ▸ ha) < s12[b]'(hlen12 ▸ hb) ↔
                tripleLt (dc3Triple s (dc3From12 s.length a))
                  (dc3Triple s (dc3From12 s.length b))) ∧
              (s12[a]'(hlen12 ▸ ha) = s12[b]'(hlen12 ▸ hb) ↔
                dc3Triple s (dc3From12 s.length a) = dc3Triple s (dc3From12 s.length b)) := by
            intro a b ha hb
            have hgeta : res.1[a]? = some (s12[a]'(hlen12 ▸ ha)) := by
              rw [Array.getElem?_eq_getElem (hsize12 ▸ ha)]; rfl
            have hgetb : res.1[b]? = some (s12[b]'(hlen12 ▸ hb)) := by
              rw [Array.getElem?_eq_getElem (hsize12 ▸ hb)]; rfl
            exact hord12 a b ha hb _ _ hgeta hgetb
          let sa12 := if numNames = dc3N12 s.length then sorted12.map (dc3PosTo12 s.length)
            else if hlt : s12.length < s.length then dc3 s12 numNames else []
          have hsa12_spec : sa12.Perm (List.range (dc3N12 s.length)) ∧
              sa12.Pairwise (fun a b =>
                s.drop (dc3From12 s.length a) < s.drop (dc3From12 s.length b)) := by
            dsimp only [sa12]
            by_cases hfull : numNames = dc3N12 s.length
            · simp only [hfull, ↓reduceIte]
              refine ⟨?_, (hstrict12 hfull).imp fun h => tripleLt_imp_drop_lt hpos h⟩
              rw [← map_dc3PosTo12_samplePos s.length]
              exact (dc3SortSample_perm hK).map _
            · simp only [hfull, ↓reduceIte, hlt_len, ↓reduceDIte]
              have hs12_pos : ∀ x ∈ s12, 1 ≤ x := by
                intro x hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                obtain ⟨r, hr, h1, _⟩ := hbounds12 j (hlen12 ▸ hj)
                have hget : res.1[j]? = some s12[j] := by
                  rw [Array.getElem?_eq_getElem (hsize12 ▸ hlen12 ▸ hj)]; rfl
                have := Option.some.inj (hget.symm.trans hr); omega
              have hs12_K : ∀ x ∈ s12, x ≤ numNames := by
                intro x hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                obtain ⟨r, hr, _, h2⟩ := hbounds12 j (hlen12 ▸ hj)
                have hget : res.1[j]? = some s12[j] := by
                  rw [Array.getElem?_eq_getElem (hsize12 ▸ hlen12 ▸ hj)]; rfl
                have := Option.some.inj (hget.symm.trans hr)
                dsimp only [numNames, res, sorted12] at h2 ⊢
                omega
              have hsa_rec := ih s12.length (hn ▸ hlt_len) s12 numNames hs12_pos hs12_K rfl
              refine ⟨hlen12 ▸ hsa_rec.perm, ?_⟩
              have hpw_mem := hsa_rec.sorted
              rw [List.pairwise_iff_getElem] at hpw_mem ⊢
              intro p q hp hq hpq
              have hpa : (dc3 s12 numNames)[p] < dc3N12 s.length :=
                hlen12 ▸ hsa_rec.getElem_lt hp
              have hqb : (dc3 s12 numNames)[q] < dc3N12 s.length :=
                hlen12 ▸ hsa_rec.getElem_lt hq
              exact (dc3_reduced_drop_lt_iff hpos hlen12 hs12_ord hpa hqb).mp
                (hpw_mem p q hp hq hpq)
          obtain ⟨hsa12_perm, hsa12_sort⟩ := hsa12_spec
          -- Prove `sa0` spec: permutation of `B₀` and strictly sorted by `s.drop`
          let sa0 := dc3SortB0 s K sa12
          have hB0_perm :
              ((sa12.filter (fun j => decide (j < dc3N0 s.length))).map (fun j => 3 * j)).Perm
              ((List.range (dc3N0 s.length)).map (fun j => 3 * j)) := by
            have hf : (sa12.filter (fun j => decide (j < dc3N0 s.length))).Perm
                (List.range (dc3N0 s.length)) := by
              have h1 := hsa12_perm.filter (fun j => decide (j < dc3N0 s.length))
              have h2 :
                  (List.range (dc3N12 s.length)).filter (fun j => decide (j < dc3N0 s.length)) =
                  List.range (dc3N0 s.length) := by
                have hle : dc3N0 s.length ≤ dc3N12 s.length := Nat.le_add_right _ _
                have hsp : List.range (dc3N12 s.length) =
                    List.range (dc3N0 s.length) ++
                    (List.range (dc3N2 s.length)).map (fun t => dc3N0 s.length + t) := by
                  apply List.ext_getElem (by simp [dc3N12])
                  intro k hk1 hk2
                  simp only [List.getElem_range]
                  by_cases hk0 : k < dc3N0 s.length
                  · rw [List.getElem_append_left (by simp [hk0])]; simp
                  · rw [List.getElem_append_right (by simp; omega)]; simp; omega
                rw [hsp, List.filter_append]
                have hf1 : (List.range (dc3N0 s.length)).filter
                    (fun j => decide (j < dc3N0 s.length)) = List.range (dc3N0 s.length) :=
                  List.filter_eq_self.mpr fun x hx => decide_eq_true (List.mem_range.mp hx)
                have hf2 : ((List.range (dc3N2 s.length)).map
                    (fun t => dc3N0 s.length + t)).filter
                    (fun j => decide (j < dc3N0 s.length)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx
                  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
                  simp
                rw [hf1, hf2, List.append_nil]
              exact h2 ▸ h1
            exact hf.map _
          have hsa0_perm : sa0.Perm ((List.range (dc3N0 s.length)).map (fun j => 3 * j)) :=
            (stableCountingSort_perm fun i _ => Nat.lt_succ_of_le (getD_le_of_bound hK i)).trans
              hB0_perm
          have hsa0_sort : sa0.Pairwise (fun a b => s.drop a < s.drop b) := by
            have hpw_f : (sa12.filter (fun j => decide (j < dc3N0 s.length))).Pairwise
                (fun a b => s.drop (3 * a + 1) < s.drop (3 * b + 1)) := by
              have hf := hsa12_sort.filter (fun j => decide (j < dc3N0 s.length))
              rw [List.pairwise_iff_getElem] at hf ⊢
              intro p q hp hq hpq
              have hpa : (sa12.filter (fun j => decide (j < dc3N0 s.length)))[p] < dc3N0 s.length :=
                of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hp)).2
              have hqb : (sa12.filter (fun j => decide (j < dc3N0 s.length)))[q] < dc3N0 s.length :=
                of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hq)).2
              have h := hf p q hp hq hpq
              unfold dc3From12 at h
              simpa [hpa, hqb] using h
            have hpw_m : ((sa12.filter (fun j => decide (j < dc3N0 s.length))).map
                (fun j => 3 * j)).Pairwise (fun a b => s.drop (a + 1) < s.drop (b + 1)) := by
              rw [List.pairwise_map]
              exact hpw_f
            have hstep := stableCountingSort_pairwise (bound := K + 1)
              (key := fun i => s.getD i 0) hpw_m
            rw [List.pairwise_iff_getElem] at hstep ⊢
            intro p q hp hq hpq
            have hp_mem : sa0[p] ∈ (List.range (dc3N0 s.length)).map (fun j => 3 * j) :=
              hsa0_perm.mem_iff.mp (List.getElem_mem hp)
            have hq_mem : sa0[q] ∈ (List.range (dc3N0 s.length)).map (fun j => 3 * j) :=
              hsa0_perm.mem_iff.mp (List.getElem_mem hq)
            obtain ⟨tp, htp, hpeq⟩ := List.mem_map.mp hp_mem
            obtain ⟨tq, htq, hqeq⟩ := List.mem_map.mp hq_mem
            have hp_lt : sa0[p] < s.length := by
              rw [List.mem_range] at htp; unfold dc3N0 at htp; omega
            have hq_lt : sa0[q] < s.length := by
              rw [List.mem_range] at htq; unfold dc3N0 at htq; omega
            rcases hstep p q hp hq hpq with hlt | ⟨heq, hnext⟩
            · exact (drop_lt_step).1 hlt
            · exact ((drop_lt_step).2 heq hp_lt hq_lt).mpr hnext
          -- Prove `sa12Pos` spec: permutation of `B₁ ∪ B₂` (`< s.length`) and strictly sorted
          let sa12Pos := (sa12.map (dc3From12 s.length)).filter (fun i => decide (i < s.length))
          have hsa12Pos_perm :
              sa12Pos.Perm ((List.range s.length).filter (fun i => decide (i % 3 ≠ 0))) := by
            have h1 :
                sa12Pos.Perm ((dc3SamplePos s.length).filter (fun i => decide (i < s.length))) := by
              have hm : (sa12.map (dc3From12 s.length)).Perm (dc3SamplePos s.length) := by
                rw [← map_dc3From12_range s.length]; exact hsa12_perm.map _
              exact hm.filter _
            have hnod1 :
                ((dc3SamplePos s.length).filter (fun i => decide (i < s.length))).Nodup := by
              have hnod_s : (dc3SamplePos s.length).Nodup := by
                rw [← map_dc3From12_range s.length]
                exact List.nodup_range.map_on fun a ha b hb hab => by
                  rw [List.mem_range] at ha hb
                  have := congrArg (dc3PosTo12 s.length) hab
                  rwa [dc3PosTo12_from12 ha, dc3PosTo12_from12 hb] at this
              exact hnod_s.filter _
            have hnod2 : ((List.range s.length).filter (fun i => decide (i % 3 ≠ 0))).Nodup :=
              List.nodup_range.filter _
            have h2 : ((dc3SamplePos s.length).filter (fun i => decide (i < s.length))).Perm
                ((List.range s.length).filter (fun i => decide (i % 3 ≠ 0))) := by
              rw [List.perm_ext_iff_of_nodup hnod1 hnod2]
              intro x
              simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
              constructor
              · rintro ⟨hx, hlt⟩
                refine ⟨hlt, ?_⟩
                rcases mem_dc3SamplePos_iff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
              · rintro ⟨hlt, hmod⟩
                exact ⟨mem_dc3SamplePos_of_lt hlt hmod, hlt⟩
            exact h1.trans h2
          have hsa12Pos_sort : sa12Pos.Pairwise (fun a b => s.drop a < s.drop b) := by
            have hm :
                (sa12.map (dc3From12 s.length)).Pairwise (fun a b => s.drop a < s.drop b) := by
              rw [List.pairwise_map]; exact hsa12_sort
            exact hm.filter _
          -- Combine `sa0` and `sa12Pos` via `dc3Merge`!
          have hB0_eq_filter : ((List.range (dc3N0 s.length)).map (fun j => 3 * j)).Perm
              ((List.range s.length).filter (fun i => decide (i % 3 = 0))) := by
            have hnod1 : ((List.range (dc3N0 s.length)).map (fun j => 3 * j)).Nodup :=
              List.nodup_range.map fun a b h => by omega
            have hnod2 : ((List.range s.length).filter (fun i => decide (i % 3 = 0))).Nodup :=
              List.nodup_range.filter _
            rw [List.perm_ext_iff_of_nodup hnod1 hnod2]
            intro x
            simp only [List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨j, hj, rfl⟩
              unfold dc3N0 at hj; exact ⟨by omega, by omega⟩
            · rintro ⟨hlt, hmod⟩
              unfold dc3N0; exact ⟨x / 3, by omega, by omega⟩
          have hall_perm : (dc3Merge s (dc3Rank12 s.length sa12) sa0 sa12Pos).Perm
              (List.range s.length) := by
            have h1 := dc3Merge_perm s (dc3Rank12 s.length sa12) sa0 sa12Pos
            have h2 := (hsa0_perm.trans hB0_eq_filter).append hsa12Pos_perm
            have h3 : ((List.range s.length).filter (fun i => decide (i % 3 = 0)) ++
                (List.range s.length).filter (fun i => decide (i % 3 ≠ 0))).Perm
                (List.range s.length) := by
              have hnod_l : ((List.range s.length).filter (fun i => decide (i % 3 = 0)) ++
                  (List.range s.length).filter (fun i => decide (i % 3 ≠ 0))).Nodup := by
                rw [List.nodup_append]
                refine ⟨List.nodup_range.filter _, List.nodup_range.filter _,
                  fun a ha b hb hab => ?_⟩
                subst hab
                simp only [List.mem_filter, decide_eq_true_eq] at ha hb
                exact hb.2 ha.2
              rw [List.perm_ext_iff_of_nodup hnod_l List.nodup_range]
              intro x
              simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h; by_cases hm : x % 3 = 0
                · exact Or.inl ⟨h, hm⟩
                · exact Or.inr ⟨h, hm⟩
            exact (h1.trans h2).trans h3
          have hall_sort : (dc3Merge s (dc3Rank12 s.length sa12) sa0 sa12Pos).Pairwise
              (fun a b => s.drop a < s.drop b) := by
            refine dc3Merge_pairwise hsa0_sort hsa12Pos_sort ?_ ?_
            · intro i hi j hj
              have hi' := (hsa0_perm.trans hB0_eq_filter).mem_iff.mp hi
              have hj' := hsa12Pos_perm.mem_iff.mp hj
              simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi' hj'
              exact dc3Cmp_eq_true_iff hpos hsa12_perm hsa12_sort hi'.1 hj'.1 hi'.2 hj'.2
            · intro i hi j hj heq
              have hi' := (hsa0_perm.trans hB0_eq_filter).mem_iff.mp hi
              have hj' := hsa12Pos_perm.mem_iff.mp hj
              simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi' hj'
              have hlen_eq := congrArg List.length heq
              simp only [List.length_drop] at hlen_eq
              omega
          exact ⟨hall_perm, hall_sort⟩

/-- `dc3 s K` equals `Cslib.Algorithms.Lean.SuffixArray.suffixArray s` whenever
`∀ x ∈ s, 1 ≤ x ∧ x ≤ K`. -/
theorem dc3_eq_suffixArray (s : List ℕ) (K : ℕ) (hpos : ∀ x ∈ s, 1 ≤ x) (hK : ∀ x ∈ s, x ≤ K) :
    dc3 s K = suffixArray s :=
  (isSuffixArray_dc3 s K hpos hK).unique (isSuffixArray_suffixArray s)

end Papers.arxiv_2307_01967
