module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.BinarySelectData
public import Papers.arxiv_2311_02427.PermOrbits
public import Papers.arxiv_2311_02427.XFastTrie
public import Papers.arxiv_2311_02427.SmallRankSelectData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Alphabet Chunked Permutation Rank / Select / Access Mathematics (Lemma 8, Regime 3)

This module formalizes the pure combinatorial and bit-space foundation for Regime 3 of Lemma 8
(`lem:rankselect`, `main.tex:341-346`, Golynski–Munro–Rao 2006) when `A > (log₂ N)⁴`:

* **Unary encoding** (`unaryEncode`, `prefixSum`) with exact `bitSelect0` and `bitSelect1`
  inversion identities (avoiding any `BinRank` overhead on the global and per-chunk histograms).
* **Chunk decomposition** of `S` into `C = ⌈N / A⌉` chunks `r3Chunk A S r` of length `≤ A`,
  each endowed with its stable bucket permutation `r3ChunkPerm : Equiv.Perm (Fin N_r)` (`π_r`).
* **Sampled large-bucket predecessor keys** (`r3SampleKeys`, `r3SampleOffs`) at stride
  `B_s = (max 1 (Nat.log 2 A))⁴`, proving strict monotonicity, `< 2^(2 * bitWidth A)` range,
  exact narrowing `base < strRank T c j ≤ min (T.count c) (base + B_s)`, and `O(N / (log A)²)`
  space.

## Main definitions

* `Papers.arxiv_2311_02427.unaryEncode`, `prefixSum`: unary bitvector encoding of count lists.
* `Papers.arxiv_2311_02427.r3NumChunks`, `r3Chunk`, `r3GlobalX`, `r3ChunkA`, `r3ChunkPerm`:
  chunk decomposition, global/local unary histograms, and stable bucket permutation.
* `Papers.arxiv_2311_02427.r3SampleKeys`, `r3SampleOffs`: sampled X-fast trie keys and offsets.

## Main results

* `Papers.arxiv_2311_02427.unaryEncode_bitSelect0`, `unaryEncode_bitSelect1`: exact `select0`
  and `select1` decoding for unary count arrays.
* `Papers.arxiv_2311_02427.r3_global_select_decomp`, `r3_rank_decomp`: chunk reduction of
  `strSelect` and `strRank`.
* `Papers.arxiv_2311_02427.bucketPerm_apply_eq`, `bucketPerm_symm_sym`,
  `strSelect_lt_iff_lt_strRank`: forward/inverse/rank identities on `bucketPerm`.
* `Papers.arxiv_2311_02427.r3Sample_pred_spec`: X-fast predecessor narrowing theorem.
* `Papers.arxiv_2311_02427.permDataBits_le_all`: universal bit bound for `buildPermData`.
-/

public section

namespace Papers.arxiv_2311_02427

/-! ### Unary Encoding of Nonnegative Integer Lists -/

/-- Unary bitvector encoding of a list of counts: each `k` becomes `k` `true`s and one `false`. -/
@[expose] def unaryEncode (xs : List ℕ) : List Bool :=
  xs.flatMap fun k ↦ List.replicate k true ++ [false]

/-- Prefix sum of the first `p` entries of `xs`. -/
@[expose] def prefixSum (xs : List ℕ) (p : ℕ) : ℕ :=
  (xs.take p).sum

theorem unaryEncode_nil : unaryEncode [] = [] := rfl

theorem unaryEncode_cons (k : ℕ) (xs : List ℕ) :
    unaryEncode (k :: xs) = List.replicate k true ++ [false] ++ unaryEncode xs := by
  simp [unaryEncode, List.append_assoc]

theorem unaryEncode_append (xs ys : List ℕ) :
    unaryEncode (xs ++ ys) = unaryEncode xs ++ unaryEncode ys := by
  simp [unaryEncode]

theorem unaryEncode_length (xs : List ℕ) :
    (unaryEncode xs).length = xs.sum + xs.length := by
  induction xs with
  | nil => simp [unaryEncode]
  | cons a as ih =>
    rw [unaryEncode_cons, List.length_append, List.length_append, List.length_replicate,
      List.length_singleton, ih, List.sum_cons, List.length_cons]
    omega

theorem unaryEncode_count_true (xs : List ℕ) :
    (unaryEncode xs).count true = xs.sum := by
  induction xs with
  | nil => simp [unaryEncode]
  | cons a as ih =>
    rw [unaryEncode_cons, List.count_append, List.count_append, List.count_replicate_self,
      List.count_singleton, ih, List.sum_cons]
    simp

theorem unaryEncode_count_false (xs : List ℕ) :
    (unaryEncode xs).count false = xs.length := by
  induction xs with
  | nil => simp [unaryEncode]
  | cons a as ih =>
    rw [unaryEncode_cons, List.count_append, List.count_append, List.count_singleton, ih,
      List.length_cons]
    have hrep : (List.replicate a true).count false = 0 := by
      rw [List.count_replicate]; simp
    rw [hrep]; simp; omega

theorem prefixSum_zero (xs : List ℕ) : prefixSum xs 0 = 0 := rfl

theorem prefixSum_length (xs : List ℕ) : prefixSum xs xs.length = xs.sum := by
  simp [prefixSum]

theorem prefixSum_succ {xs : List ℕ} {p : ℕ} (hp : p < xs.length) :
    prefixSum xs (p + 1) = prefixSum xs p + xs[p]'hp := by
  dsimp only [prefixSum]
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.sum_append,
    List.sum_singleton]

theorem prefixSum_mono (xs : List ℕ) {p q : ℕ} (hpq : p ≤ q) :
    prefixSum xs p ≤ prefixSum xs q := by
  dsimp only [prefixSum]
  have h : xs.take q = xs.take p ++ (xs.drop p).take (q - p) := by
    rw [← List.take_add, Nat.add_sub_cancel' hpq]
  rw [h, List.sum_append]; omega

theorem prefixSum_le_sum (xs : List ℕ) (p : ℕ) : prefixSum xs p ≤ xs.sum := by
  have h := prefixSum_mono xs (Nat.min_le_right p xs.length)
  rw [prefixSum_length] at h
  have htake : xs.take (min p xs.length) = xs.take p := by
    by_cases hp : p ≤ xs.length
    · rw [Nat.min_eq_left hp]
    · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  simpa [prefixSum, htake] using h

private lemma list_count_map_not_true (l : List Bool) :
    (l.map (!·)).count true = l.count false := by
  induction l with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih]

/-- Exact `bitSelect0` formula for `unaryEncode xs`: the `p`-th `false` sits at
`prefixSum xs (p + 1) + p`. -/
theorem unaryEncode_bitSelect0 {xs : List ℕ} {p : ℕ} (hp : p < xs.length) :
    bitSelect0 (unaryEncode xs) p = prefixSum xs (p + 1) + p := by
  have hsplit : xs = xs.take p ++ xs[p]'hp :: xs.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hu : unaryEncode xs =
      unaryEncode (xs.take p) ++ List.replicate (xs[p]'hp) true ++
      false :: unaryEncode (xs.drop (p + 1)) := by
    conv_lhs => rw [hsplit]
    rw [unaryEncode_append, unaryEncode_cons, List.append_assoc, List.append_assoc]; rfl
  set pos := prefixSum xs (p + 1) + p
  have hlen1 : (unaryEncode (xs.take p) ++ List.replicate (xs[p]'hp) true).length = pos := by
    rw [List.length_append, unaryEncode_length, List.length_replicate,
      List.length_take_of_le (le_of_lt hp)]
    dsimp only [pos]; rw [prefixSum_succ hp]; dsimp only [prefixSum]; omega
  have hpos_lt : pos < (unaryEncode xs).length := by
    rw [hu, List.length_append, hlen1, List.length_cons]; omega
  change bitSelect1 ((unaryEncode xs).map (!·)) p = pos
  apply bitSelect1_eq_of_rank (by rw [List.length_map]; exact hpos_lt)
  · rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map]; exact hpos_lt)]
    simp only [Option.getD_some, List.getElem_map]
    have hbit : (unaryEncode xs)[pos]'hpos_lt = false := by
      have hget : (unaryEncode xs)[pos]'hpos_lt =
          ((unaryEncode (xs.take p) ++ List.replicate (xs[p]'hp) true) ++
            false :: unaryEncode (xs.drop (p + 1)))[pos]'(by rw [← hu]; exact hpos_lt) := by
        congr 1
      rw [hget, List.getElem_append_right (by omega)]
      simp [hlen1]
    rw [hbit]; rfl
  · rw [bitRank1_eq, ← List.map_take, list_count_map_not_true]
    have htake : (unaryEncode xs).take pos =
        unaryEncode (xs.take p) ++ List.replicate (xs[p]'hp) true := by
      rw [hu, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [htake, List.count_append, unaryEncode_count_false, List.length_take_of_le (le_of_lt hp)]
    have hrep : (List.replicate (xs[p]'hp) true).count false = 0 := by
      rw [List.count_replicate]; simp
    omega

/-- Prefix sum recovered from `bitSelect0` in `O(1)`: for `0 < p ≤ xs.length`,
`prefixSum xs p = bitSelect0 (unaryEncode xs) (p - 1) - (p - 1)`. -/
theorem unaryEncode_prefixSum_of_bitSelect0 {xs : List ℕ} {p : ℕ} (hp0 : 0 < p)
    (hp : p ≤ xs.length) :
    prefixSum xs p = bitSelect0 (unaryEncode xs) (p - 1) - (p - 1) := by
  have h := unaryEncode_bitSelect0 (xs := xs) (p := p - 1) (by omega)
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at h; omega

/-- Exact `bitSelect1` formula for `unaryEncode xs`: if `t` falls in bucket `p`
(`prefixSum xs p ≤ t < prefixSum xs (p + 1)`), then `bitSelect1 (unaryEncode xs) t = t + p`. -/
theorem unaryEncode_bitSelect1 {xs : List ℕ} {p t : ℕ} (hp : p < xs.length)
    (hlo : prefixSum xs p ≤ t) (hhi : t < prefixSum xs (p + 1)) :
    bitSelect1 (unaryEncode xs) t = t + p := by
  have hsplit : xs = xs.take p ++ xs[p]'hp :: xs.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hu : unaryEncode xs =
      unaryEncode (xs.take p) ++ List.replicate (xs[p]'hp) true ++
      false :: unaryEncode (xs.drop (p + 1)) := by
    conv_lhs => rw [hsplit]
    rw [unaryEncode_append, unaryEncode_cons, List.append_assoc, List.append_assoc]; rfl
  set r := t - prefixSum xs p
  have hr_lt : r < xs[p]'hp := by have := prefixSum_succ hp; omega
  have hrep : List.replicate (xs[p]'hp) true =
      List.replicate r true ++ true :: List.replicate (xs[p]'hp - r - 1) true := by
    have h1 : xs[p]'hp = r + (1 + (xs[p]'hp - r - 1)) := by omega
    conv_lhs => rw [h1, List.replicate_add, List.replicate_add]
    simp
  have hlen1 : (unaryEncode (xs.take p) ++ List.replicate r true).length = t + p := by
    rw [List.length_append, unaryEncode_length, List.length_replicate,
      List.length_take_of_le (le_of_lt hp)]
    have hps : (xs.take p).sum = prefixSum xs p := rfl
    dsimp only [r]; omega
  have hu2 : unaryEncode xs =
      (unaryEncode (xs.take p) ++ List.replicate r true) ++
      true :: (List.replicate (xs[p]'hp - r - 1) true ++
        false :: unaryEncode (xs.drop (p + 1))) := by
    rw [hu, hrep]
    simp [List.append_assoc]
  have hpos_lt : t + p < (unaryEncode xs).length := by
    rw [hu2, List.length_append, hlen1, List.length_cons]; omega
  apply bitSelect1_eq_of_rank hpos_lt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_lt, Option.getD_some]
    have hget : (unaryEncode xs)[t + p]'hpos_lt =
        ((unaryEncode (xs.take p) ++ List.replicate r true) ++
          true :: (List.replicate (xs[p]'hp - r - 1) true ++
            false :: unaryEncode (xs.drop (p + 1))))[t + p]'(by rw [← hu2]; exact hpos_lt) := by
      congr 1
    rw [hget, List.getElem_append_right (by omega)]
    simp [hlen1]
  · rw [bitRank1_eq]
    have htake : (unaryEncode xs).take (t + p) =
        unaryEncode (xs.take p) ++ List.replicate r true := by
      rw [hu2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [htake, List.count_append, unaryEncode_count_true, List.count_replicate_self]
    have hps : (xs.take p).sum = prefixSum xs p := rfl
    dsimp only [r]; omega

/-- Every `t < xs.sum` lies in a bucket interval `[prefixSum xs p, prefixSum xs (p + 1))`. -/
theorem exists_prefixSum_interval {xs : List ℕ} {t : ℕ} (ht : t < xs.sum) :
    ∃ p, ∃ _ : p < xs.length, prefixSum xs p ≤ t ∧ t < prefixSum xs (p + 1) := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    by_cases hta : t < a
    · exact ⟨0, by simp, by simp [prefixSum], by simpa [prefixSum] using hta⟩
    · have ht' : t - a < as.sum := by simp only [List.sum_cons] at ht; omega
      rcases ih ht' with ⟨p, hp, hlo, hhi⟩
      refine ⟨p + 1, by simp; omega, ?_, ?_⟩
      · simp only [prefixSum, List.take_succ_cons, List.sum_cons]; dsimp only [prefixSum] at hlo
        omega
      · simp only [prefixSum, List.take_succ_cons, List.sum_cons]; dsimp only [prefixSum] at hhi
        omega

/-- Bucket interval membership is unique. -/
theorem prefixSum_interval_unique {xs : List ℕ} {p q t : ℕ}
    (h1 : prefixSum xs p ≤ t) (h2 : t < prefixSum xs (p + 1))
    (h3 : prefixSum xs q ≤ t) (h4 : t < prefixSum xs (q + 1)) : p = q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := prefixSum_mono xs (show p + 1 ≤ q by omega); omega
  · have := prefixSum_mono xs (show q + 1 ≤ p by omega); omega

/-! ### Regime 3 Chunk Decomposition & Global/Local Histograms -/

/-- Number of chunks `⌈N / A⌉` of length `≤ A` covering a string of length `N`. -/
@[expose] def r3NumChunks (A N : ℕ) : ℕ :=
  (N + A - 1) / A

/-- `r`-th chunk `S[r * A .. (r + 1) * A)` of length `≤ A`. -/
@[expose] def r3Chunk (A : ℕ) (S : List ℕ) (r : ℕ) : List ℕ :=
  (S.drop (r * A)).take A

/-- Sampling stride `B_s = (max 1 (Nat.log 2 A))⁴` for large-bucket X-fast predecessor keys. -/
@[expose] def r3SampleStep (A : ℕ) : ℕ :=
  (max 1 (Nat.log 2 A)) ^ 4

/-- MRRR permutation parameter `t_r = max 1 (Nat.log 2 (max 2 (Nat.log 2 A)))` (`Θ(log log A)`). -/
@[expose] def r3PermParam (A : ℕ) : ℕ :=
  max 1 (Nat.log 2 (max 2 (Nat.log 2 A)))

/-- Bit-length `L_x = 2 * bitWidth A` for X-fast trie keys `< A² < 2^{L_x}`. -/
@[expose] def r3XFastBits (A : ℕ) : ℕ :=
  2 * bitWidth A

/-- Flat symbol-major list of per-chunk symbol counts (`length = A * C`, `sum = S.length`). -/
@[expose] def r3GlobalCounts (A : ℕ) (S : List ℕ) : List ℕ :=
  (List.range A).flatMap fun c ↦
    (List.range (r3NumChunks A S.length)).map fun r ↦ (r3Chunk A S r).count c

/-- Global unary bitvector `X` encoding all per-symbol per-chunk counts (`length = N + A * C`). -/
@[expose] def r3GlobalX (A : ℕ) (S : List ℕ) : List Bool :=
  unaryEncode (r3GlobalCounts A S)

/-- Per-chunk symbol count list of length `A` (`sum = (r3Chunk A S r).length`). -/
@[expose] def r3ChunkCounts (A : ℕ) (S : List ℕ) (r : ℕ) : List ℕ :=
  (List.range A).map fun c ↦ (r3Chunk A S r).count c

/-- Per-chunk unary bitvector `A_r` (`length = N_r + A`). -/
@[expose] def r3ChunkA (A : ℕ) (S : List ℕ) (r : ℕ) : List Bool :=
  unaryEncode (r3ChunkCounts A S r)

theorem r3SampleStep_pos (A : ℕ) : 1 ≤ r3SampleStep A := by
  dsimp only [r3SampleStep]
  exact Nat.one_le_pow 4 _ (by omega)

theorem r3PermParam_pos (A : ℕ) : 1 ≤ r3PermParam A := by
  dsimp only [r3PermParam]; omega

theorem r3NumChunks_pos {A N : ℕ} (hA : 1 ≤ A) (hN : 1 ≤ N) : 1 ≤ r3NumChunks A N := by
  dsimp only [r3NumChunks]
  exact Nat.div_pos (by omega) (by omega)

theorem r3NumChunks_mul_ge {A : ℕ} (hA : 1 ≤ A) (N : ℕ) : N ≤ r3NumChunks A N * A := by
  dsimp only [r3NumChunks]
  have h := Nat.lt_div_mul_add (a := N + A - 1) (by omega : 0 < A)
  omega

theorem r3NumChunks_mul_lt {A : ℕ} (hA : 1 ≤ A) (N : ℕ) : r3NumChunks A N * A < N + A := by
  dsimp only [r3NumChunks]
  have h := Nat.div_mul_le_self (N + A - 1) A
  omega

theorem r3Chunk_length_le (A : ℕ) (S : List ℕ) (r : ℕ) : (r3Chunk A S r).length ≤ A :=
  List.length_take_le A _

theorem r3Chunk_length_eq (A : ℕ) (S : List ℕ) (r : ℕ) :
    (r3Chunk A S r).length = min A (S.length - r * A) := by
  simp [r3Chunk]

theorem r3Chunk_lt {A : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    ∀ v ∈ r3Chunk A S r, v < A := by
  intro v hv
  exact hS v (List.mem_of_mem_drop (List.mem_of_mem_take hv))

theorem r3Chunk_getElem {A : ℕ} {S : List ℕ} {r j : ℕ} (hjA : j < A)
    (hpos : r * A + j < S.length) :
    (r3Chunk A S r)[j]'(by rw [r3Chunk_length_eq]; omega) = S[r * A + j]'hpos := by
  simp [r3Chunk]

theorem r3_chunk_prefix_count_eq (A : ℕ) (S : List ℕ) (c r : ℕ) :
    ((List.range r).map fun r' ↦ (r3Chunk A S r').count c).sum = strRank S c (r * A) := by
  induction r with
  | zero => simp [strRank_eq]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Nat.succ_mul, strRank_add_take_drop]; rfl

theorem r3_count_chunks_sum {A : ℕ} (hA : 1 ≤ A) (S : List ℕ) (c : ℕ) :
    ((List.range (r3NumChunks A S.length)).map fun r ↦ (r3Chunk A S r).count c).sum =
      S.count c := by
  rw [r3_chunk_prefix_count_eq, strRank_eq,
    List.take_of_length_le (r3NumChunks_mul_ge hA S.length)]

theorem r3GlobalCounts_length (A : ℕ) (S : List ℕ) :
    (r3GlobalCounts A S).length = A * r3NumChunks A S.length := by
  dsimp only [r3GlobalCounts]
  rw [List.length_flatMap]
  have h : ∀ c, ((List.range (r3NumChunks A S.length)).map
      fun r ↦ (r3Chunk A S r).count c).length = r3NumChunks A S.length := fun _ ↦ by simp
  simp only [h, List.map_const', sum_replicate_nat, List.length_range]

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem r3GlobalCounts_sum {A : ℕ} (hA : 1 ≤ A) {S : List ℕ} (hS : ∀ v ∈ S, v < A) :
    (r3GlobalCounts A S).sum = S.length := by
  dsimp only [r3GlobalCounts]
  rw [list_sum_flatMap]
  have h : ∀ c, ((List.range (r3NumChunks A S.length)).map
      fun r ↦ (r3Chunk A S r).count c).sum = S.count c := fun c ↦ r3_count_chunks_sum hA S c
  simp only [h]
  exact sum_count_lt hS

theorem r3GlobalX_length (A : ℕ) (hA : 1 ≤ A) {S : List ℕ} (hS : ∀ v ∈ S, v < A) :
    (r3GlobalX A S).length = S.length + A * r3NumChunks A S.length := by
  rw [r3GlobalX, unaryEncode_length, r3GlobalCounts_sum hA hS, r3GlobalCounts_length]

theorem r3ChunkCounts_length (A : ℕ) (S : List ℕ) (r : ℕ) :
    (r3ChunkCounts A S r).length = A := by
  simp [r3ChunkCounts]

theorem r3ChunkCounts_sum {A : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    (r3ChunkCounts A S r).sum = (r3Chunk A S r).length :=
  sum_count_lt (r3Chunk_lt hS r)

theorem r3ChunkA_length {A : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    (r3ChunkA A S r).length = (r3Chunk A S r).length + A := by
  rw [r3ChunkA, unaryEncode_length, r3ChunkCounts_sum hS r, r3ChunkCounts_length]

/-- Exact prefix sum of `r3GlobalCounts A S` at index `c * C + r` (`c ≤ A`, `r ≤ C`, with
`r = 0` when `c = A`). -/
theorem r3GlobalCounts_prefixSum {A : ℕ} (hA : 1 ≤ A) (S : List ℕ) {c r : ℕ}
    (hcr : c * r3NumChunks A S.length + r ≤ A * r3NumChunks A S.length)
    (hc : c ≤ A) (hr : r ≤ r3NumChunks A S.length) :
    prefixSum (r3GlobalCounts A S) (c * r3NumChunks A S.length + r) =
      ((List.range c).map fun c' ↦ S.count c').sum +
        if c < A then strRank S c (r * A) else 0 := by
  set C := r3NumChunks A S.length
  let f : ℕ → List ℕ := fun c' ↦ (List.range C).map fun r' ↦ (r3Chunk A S r').count c'
  have hflen : ∀ c', (f c').length = C := fun _ ↦ by simp [f]
  have hfsum : ∀ c', (f c').sum = S.count c' := fun c' ↦ r3_count_chunks_sum hA S c'
  have hflat_len : ∀ k, ((List.range k).flatMap f).length = k * C := by
    intro k; rw [List.length_flatMap]; simp [hflen]
  have hflat_sum : ∀ k, ((List.range k).flatMap f).sum = ((List.range k).map fun c' ↦
      S.count c').sum := by
    intro k; rw [list_sum_flatMap]; simp [hfsum]
  rcases eq_or_lt_of_le hc with rfl | hclt
  · have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.add_zero, lt_self_iff_false, ↓reduceIte]
    dsimp only [prefixSum, r3GlobalCounts]
    rw [List.take_of_length_le (by rw [hflat_len]), hflat_sum]
  · simp only [hclt, ↓reduceIte]
    have hsplit : List.range A = List.range c ++ c :: (List.range (A - c - 1)).map (c + 1 + ·) := by
      have h1 : A = c + (1 + (A - c - 1)) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_add]
      simp only [List.range_one, List.map_cons, List.map_map,
        Nat.add_zero, List.cons_append, List.nil_append]
      congr 2; apply List.map_congr_left; intro x _; dsimp; omega
    dsimp only [prefixSum, r3GlobalCounts]
    change (((List.range A).flatMap f).take (c * C + r)).sum = _
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.take_append, hflat_len,
      List.take_of_length_le (by rw [hflat_len]; omega),
      show c * C + r - c * C = r by omega, List.take_append_of_le_length (by rw [hflen]; exact hr),
      List.sum_append, hflat_sum]
    congr 1
    dsimp only [f]
    rw [← List.map_take, List.take_range, Nat.min_eq_left hr, r3_chunk_prefix_count_eq]

/-- Global `select` decomposition onto `(chunk r, local rank kloc)`. -/
theorem r3_global_select_decomp {A : ℕ} (hA : 1 ≤ A) {S : List ℕ} (_hS : ∀ v ∈ S, v < A)
    {c k : ℕ} (hc : c < A) (hk : k < S.count c) :
    let C := r3NumChunks A S.length
    let X := r3GlobalX A S
    let gc := prefixSum (r3GlobalCounts A S) (c * C)
    let pos1 := bitSelect1 X (gc + k)
    let p := pos1 - (gc + k)
    let r := p - c * C
    let kloc := gc + k - prefixSum (r3GlobalCounts A S) p
    gc + k < X.count true ∧
    c * C ≤ p ∧ p < (c + 1) * C ∧ r < C ∧
    kloc < (r3Chunk A S r).count c ∧
    strSelect S c k = r * A + strSelect (r3Chunk A S r) c kloc := by
  dsimp only
  set C := r3NumChunks A S.length
  set xs := r3GlobalCounts A S
  set gc := prefixSum xs (c * C)
  have hgc_eq : gc = ((List.range c).map fun c' ↦ S.count c').sum := by
    have h := r3GlobalCounts_prefixSum hA S (c := c) (r := 0)
      (by have : c * C ≤ A * C := Nat.mul_le_mul_right C (le_of_lt hc); omega)
      (le_of_lt hc) (Nat.zero_le C)
    simpa [gc, xs, C, strRank_eq] using h
  have hgc1_eq : prefixSum xs ((c + 1) * C) = gc + S.count c := by
    have h := r3GlobalCounts_prefixSum hA S (c := c + 1) (r := 0)
      (by have : (c + 1) * C ≤ A * C := Nat.mul_le_mul_right C hc; omega)
      hc (Nat.zero_le C)
    have h0 : (if c + 1 < A then strRank S (c + 1) (0 * A) else 0) = 0 := by
      split_ifs <;> simp [strRank_eq]
    rw [Nat.add_zero, h0, Nat.add_zero, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton] at h
    rw [h, hgc_eq, Nat.add_zero]
  have hlt_sum : gc + k < xs.sum := by
    have hle := prefixSum_le_sum xs ((c + 1) * C)
    omega
  have hX_cnt : (r3GlobalX A S).count true = xs.sum := unaryEncode_count_true xs
  rcases exists_prefixSum_interval hlt_sum with ⟨p, hp_lt, hplo, hphi⟩
  have hxs_len : xs.length = A * C := r3GlobalCounts_length A S
  have hpos1 : bitSelect1 (r3GlobalX A S) (gc + k) = (gc + k) + p :=
    unaryEncode_bitSelect1 hp_lt hplo hphi
  have hp_sub : bitSelect1 (r3GlobalX A S) (gc + k) - (gc + k) = p := by omega
  have hp_ge : c * C ≤ p := by
    by_contra hlt
    have h1 := prefixSum_mono xs (show p + 1 ≤ c * C by omega)
    omega
  have hp_lt_next : p < (c + 1) * C := by
    by_contra hge
    have h1 := prefixSum_mono xs (show (c + 1) * C ≤ p by omega)
    omega
  set r := p - c * C
  have hr_lt : r < C := by
    have : (c + 1) * C = c * C + C := by ring
    omega
  have hp_eq : p = c * C + r := by omega
  have hp_pref : prefixSum xs p = gc + strRank S c (r * A) := by
    rw [hp_eq]
    have h := r3GlobalCounts_prefixSum hA S (c := c) (r := r)
      (by change c * C + r ≤ A * C; rw [← hp_eq]; omega) (le_of_lt hc) (le_of_lt hr_lt)
    simpa [xs, C, hgc_eq, hc] using h
  have hp1_pref : prefixSum xs (p + 1) = gc + strRank S c ((r + 1) * A) := by
    have hp1_eq : p + 1 = c * C + (r + 1) := by omega
    rw [hp1_eq]
    have h := r3GlobalCounts_prefixSum hA S (c := c) (r := r + 1)
      (by change c * C + (r + 1) ≤ A * C; rw [← hp1_eq]; omega) (le_of_lt hc) hr_lt
    simpa [xs, C, hgc_eq, hc] using h
  have hstep : strRank S c ((r + 1) * A) = strRank S c (r * A) + (r3Chunk A S r).count c := by
    rw [Nat.succ_mul, strRank_add_take_drop]; rfl
  set kloc := gc + k - prefixSum xs p
  have hkloc_eq : kloc = k - strRank S c (r * A) := by omega
  have hkloc_lt : kloc < (r3Chunk A S r).count c := by omega
  refine ⟨by omega, by rw [hp_sub]; exact hp_ge, by rw [hp_sub]; exact hp_lt_next,
    by rw [hp_sub]; exact hr_lt, by rw [hp_sub]; exact hkloc_lt, ?_⟩
  rw [hp_sub]
  set pos := strSelect (r3Chunk A S r) c kloc
  have hpos_lt : pos < (r3Chunk A S r).length := strSelect_lt hkloc_lt
  have hpos_A : pos < A := lt_of_lt_of_le hpos_lt (r3Chunk_length_le A S r)
  have hpos_S : r * A + pos < S.length := by rw [r3Chunk_length_eq] at hpos_lt; omega
  apply strSelect_eq_of_rank_and_get hpos_S
  · rw [← r3Chunk_getElem hpos_A hpos_S]
    exact strSelect_getElem hkloc_lt
  · rw [strRank_add_take_drop]
    have htake : (S.drop (r * A)).take pos = (r3Chunk A S r).take pos := by
      dsimp only [r3Chunk]; rw [List.take_take, Nat.min_eq_left (le_of_lt hpos_A)]
    rw [htake]
    have hrk : ((r3Chunk A S r).take pos).count c = kloc := strRank_strSelect hkloc_lt
    omega

/-- Global `rank` decomposition for `i < S.length`. -/
theorem r3_rank_decomp {A : ℕ} (hA : 1 ≤ A) (S : List ℕ) (c : ℕ) {i : ℕ} (hi : i < S.length) :
    let r := i / A
    let j := i % A
    r < r3NumChunks A S.length ∧
    j < (r3Chunk A S r).length ∧
    strRank S c i = strRank S c (r * A) + strRank (r3Chunk A S r) c j := by
  dsimp only
  set r := i / A; set j := i % A
  have hij : r * A + j = i := by dsimp only [r, j]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hjA : j < A := Nat.mod_lt i (by omega)
  have hr_lt : r < r3NumChunks A S.length := by
    have hmul := r3NumChunks_mul_ge hA S.length
    by_contra hge
    have : r3NumChunks A S.length * A ≤ r * A := Nat.mul_le_mul_right A (by omega)
    omega
  have hj_lt : j < (r3Chunk A S r).length := by rw [r3Chunk_length_eq]; omega
  refine ⟨hr_lt, hj_lt, ?_⟩
  conv_lhs => rw [← hij]
  rw [strRank_add_take_drop]
  congr 1
  rw [strRank_eq]; dsimp only [r3Chunk]
  rw [List.take_take, Nat.min_eq_left (le_of_lt hjA)]

/-! ### Stable Bucket Permutation `bucketPerm` -/

/-- Starting bucket position `lo(c)` of symbol `c` in the stable bucket sort of `T`. -/
@[expose] def bucketLo (A : ℕ) (T : List ℕ) (c : ℕ) : ℕ :=
  prefixSum ((List.range A).map fun c' ↦ T.count c') c

/-- Forward map of the stable bucket permutation `π(q)`: maps sorted rank `q` to original index. -/
@[expose] def bucketFwd (A : ℕ) (T : List ℕ) (q : ℕ) : ℕ :=
  let counts := (List.range A).map fun c' ↦ T.count c'
  let c := bitSelect1 (unaryEncode counts) q - q
  strSelect T c (q - bucketLo A T c)

/-- Inverse map of the stable bucket permutation `π⁻¹(j)`: maps position `j` to sorted rank. -/
@[expose] def bucketInv (A : ℕ) (T : List ℕ) (j : ℕ) : ℕ :=
  let c := T.getD j 0
  bucketLo A T c + strRank T c j

theorem bucketLo_succ {A : ℕ} (T : List ℕ) {c : ℕ} (hc : c < A) :
    bucketLo A T (c + 1) = bucketLo A T c + T.count c := by
  dsimp only [bucketLo]
  rw [prefixSum_succ (by simp [hc])]
  simp

theorem bucketLo_top {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) :
    bucketLo A T A = T.length := by
  dsimp only [bucketLo]
  have hlen : ((List.range A).map fun c' ↦ T.count c').length = A := by simp
  conv_lhs => arg 2; rw [← hlen]
  rw [prefixSum_length]
  exact sum_count_lt hT

theorem bucketLo_eq_bitSelect0 {A : ℕ} (T : List ℕ) {c : ℕ} (hc0 : 0 < c) (hc : c ≤ A) :
    bucketLo A T c =
      bitSelect0 (unaryEncode ((List.range A).map fun c' ↦ T.count c')) (c - 1) - (c - 1) :=
  unaryEncode_prefixSum_of_bitSelect0 hc0 (by simpa using hc)

theorem bucketFwd_eq {A : ℕ} {T : List ℕ} {c m : ℕ} (hc : c < A) (hm : m < T.count c) :
    bucketFwd A T (bucketLo A T c + m) = strSelect T c m := by
  set counts := (List.range A).map fun c' ↦ T.count c'
  have hp_lt : c < counts.length := by simp [counts, hc]
  have hsucc : prefixSum counts (c + 1) = prefixSum counts c + T.count c := bucketLo_succ T hc
  have hhi : prefixSum counts c + m < prefixSum counts (c + 1) := by omega
  have hsel := unaryEncode_bitSelect1 hp_lt (le_add_right le_rfl) hhi
  change strSelect T (bitSelect1 (unaryEncode counts) (prefixSum counts c + m) -
      (prefixSum counts c + m)) (prefixSum counts c + m -
      bucketLo A T (bitSelect1 (unaryEncode counts) (prefixSum counts c + m) -
        (prefixSum counts c + m))) = strSelect T c m
  rw [hsel, Nat.add_sub_cancel_left]
  change strSelect T c (prefixSum counts c + m - prefixSum counts c) = strSelect T c m
  rw [Nat.add_sub_cancel_left]

theorem bucketFwd_lt {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) {q : ℕ} (hq : q < T.length) :
    bucketFwd A T q < T.length := by
  set counts := (List.range A).map fun c' ↦ T.count c'
  have hsum : counts.sum = T.length := sum_count_lt hT
  rcases exists_prefixSum_interval (by rw [hsum]; exact hq) with ⟨c, hc_lt, hlo, hhi⟩
  have hcA : c < A := by simpa [counts] using hc_lt
  have hsucc : prefixSum counts (c + 1) = prefixSum counts c + T.count c := bucketLo_succ T hcA
  have hlo' : bucketLo A T c = prefixSum counts c := rfl
  have hhi' : q < bucketLo A T c + T.count c := by omega
  have hq_eq : q = bucketLo A T c + (q - bucketLo A T c) := by omega
  rw [hq_eq, bucketFwd_eq hcA (by omega)]
  exact strSelect_lt (by omega)

private lemma strRank_lt_count_of_getElem {T : List ℕ} {j : ℕ} (hj : j < T.length) :
    strRank T (T[j]'hj) j < T.count (T[j]'hj) := by
  have hstep : strRank T (T[j]'hj) (j + 1) = strRank T (T[j]'hj) j + 1 := by
    rw [strRank_add_take_drop]
    have hdrop : (T.drop j).take 1 = [T[j]'hj] := by rw [List.drop_eq_getElem_cons hj]; rfl
    rw [hdrop]; simp
  have hle := strRank_le_count T (T[j]'hj) (j + 1)
  omega

theorem bucketInv_lt {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) {j : ℕ} (hj : j < T.length) :
    bucketInv A T j < T.length := by
  dsimp only [bucketInv]
  have hget : T.getD j 0 = T[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hget]
  set c := T[j]'hj
  have hcA : c < A := hT c (List.getElem_mem hj)
  have hrk_lt : strRank T c j < T.count c := strRank_lt_count_of_getElem hj
  have hle_top : bucketLo A T (c + 1) ≤ bucketLo A T A := prefixSum_mono _ hcA
  rw [bucketLo_succ T hcA, bucketLo_top hT] at hle_top
  omega

theorem bucketInv_bucketFwd {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) {q : ℕ}
    (hq : q < T.length) : bucketInv A T (bucketFwd A T q) = q := by
  set counts := (List.range A).map fun c' ↦ T.count c'
  have hsum : counts.sum = T.length := sum_count_lt hT
  rcases exists_prefixSum_interval (by rw [hsum]; exact hq) with ⟨c, hc_lt, hlo, hhi⟩
  have hcA : c < A := by simpa [counts] using hc_lt
  have hsucc : prefixSum counts (c + 1) = prefixSum counts c + T.count c := bucketLo_succ T hcA
  have hlo' : bucketLo A T c = prefixSum counts c := rfl
  have hhi' : q < bucketLo A T c + T.count c := by omega
  set m := q - bucketLo A T c
  have hm : m < T.count c := by omega
  have hq_eq : q = bucketLo A T c + m := by omega
  rw [hq_eq, bucketFwd_eq hcA hm]
  dsimp only [bucketInv]
  have hlt := strSelect_lt hm
  have hget : T.getD (strSelect T c m) 0 = c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      strSelect_getElem hm]
  rw [hget, strRank_strSelect hm]

theorem bucketFwd_bucketInv {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) {j : ℕ}
    (hj : j < T.length) : bucketFwd A T (bucketInv A T j) = j := by
  dsimp only [bucketInv]
  have hget : T.getD j 0 = T[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hget]
  set c := T[j]'hj
  have hcA : c < A := hT c (List.getElem_mem hj)
  have hrk_lt : strRank T c j < T.count c := strRank_lt_count_of_getElem hj
  rw [bucketFwd_eq hcA hrk_lt]
  exact strSelect_eq_of_rank_and_get hj rfl rfl

/-- Stable bucket-sort permutation `Equiv.Perm (Fin T.length)` for any `T` over `[0, A)`. -/
@[expose] def bucketPerm {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) :
    Equiv.Perm (Fin T.length) where
  toFun q := ⟨bucketFwd A T q.val, bucketFwd_lt hT q.isLt⟩
  invFun j := ⟨bucketInv A T j.val, bucketInv_lt hT j.isLt⟩
  left_inv q := Fin.ext (bucketInv_bucketFwd hT q.isLt)
  right_inv j := Fin.ext (bucketFwd_bucketInv hT j.isLt)

/-- Stable bucket-sort permutation for chunk `r` of `S`. -/
@[expose] def r3ChunkPerm {A : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    Equiv.Perm (Fin (r3Chunk A S r).length) :=
  bucketPerm (r3Chunk_lt hS r)

theorem bucketPerm_apply_eq {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) {c m : ℕ}
    (hc : c < A) (hm : m < T.count c)
    (hlt : bucketLo A T c + m < T.length) :
    (bucketPerm hT ⟨bucketLo A T c + m, hlt⟩).val = strSelect T c m :=
  bucketFwd_eq hc hm

theorem bucketPerm_symm_sym {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) {j : ℕ}
    (hj : j < T.length) :
    let q := ((bucketPerm hT).symm ⟨j, hj⟩).val
    let U := unaryEncode ((List.range A).map fun c' ↦ T.count c')
    q < U.count true ∧ bitSelect1 U q - q = T[j]'hj := by
  dsimp only
  set counts := (List.range A).map fun c' ↦ T.count c'
  set c := T[j]'hj
  have hcA : c < A := hT c (List.getElem_mem hj)
  have hget : T.getD j 0 = c := by simp [List.getD_eq_getElem?_getD, hj, c]
  have hq : ((bucketPerm hT).symm ⟨j, hj⟩).val = bucketLo A T c + strRank T c j := by
    change bucketInv A T j = _; dsimp only [bucketInv]; rw [hget]
  have hrk_lt : strRank T c j < T.count c := strRank_lt_count_of_getElem hj
  have hq_lt_sum : bucketLo A T c + strRank T c j < counts.sum := by
    rw [sum_count_lt hT, ← hq]; exact ((bucketPerm hT).symm ⟨j, hj⟩).isLt
  refine ⟨by rw [hq, unaryEncode_count_true]; exact hq_lt_sum, ?_⟩
  have hsucc : prefixSum counts (c + 1) = prefixSum counts c + T.count c := bucketLo_succ T hcA
  have hhi : prefixSum counts c + strRank T c j < prefixSum counts (c + 1) := by omega
  have hsel := unaryEncode_bitSelect1 (xs := counts) (p := c)
    (t := prefixSum counts c + strRank T c j) (by simp [counts, hcA]) (le_add_right le_rfl) hhi
  have hsel' : bitSelect1 (unaryEncode counts) (bucketLo A T c + strRank T c j) =
      bucketLo A T c + strRank T c j + c := hsel
  rw [hq, hsel']; omega

/-- Core monotonicity equivalence connecting `strSelect` and `strRank`:
for `m < T.count c` and `j ≤ T.length`, `strSelect T c m < j ↔ m < strRank T c j`. -/
theorem strSelect_lt_iff_lt_strRank {T : List ℕ} {c m j : ℕ} (hm : m < T.count c) :
    strSelect T c m < j ↔ m < strRank T c j := by
  constructor
  · intro hlt
    have hstep : strRank T c (strSelect T c m + 1) = m + 1 := by
      rw [strRank_add_take_drop, strRank_strSelect hm]
      have hdrop : (T.drop (strSelect T c m)).take 1 = [T[strSelect T c m]'(strSelect_lt hm)] := by
        rw [List.drop_eq_getElem_cons (strSelect_lt hm)]; rfl
      rw [hdrop, strSelect_getElem hm]; simp
    have hmono := strRank_mono T c (show strSelect T c m + 1 ≤ j by omega)
    omega
  · intro hlt
    by_contra hge
    have hmono := strRank_mono T c (show j ≤ strSelect T c m by omega)
    rw [strRank_strSelect hm] at hmono
    omega

/-! ### Sampled Large-Bucket Predecessor Keys (`r3SampleKeys`, `r3SampleOffs`) -/

/-- Raw `(key, offset)` pairs sampled every `B_s = r3SampleStep A` occurrences in buckets with
`T.count c > B_s`. -/
@[expose] def r3RawSamples (A : ℕ) (T : List ℕ) : List (ℕ × ℕ) :=
  let B := r3SampleStep A
  (List.range A).flatMap fun c ↦
    let cnt := T.count c
    if B < cnt then
      (List.range ((cnt - 1) / B + 1)).map fun m ↦ (c * A + strSelect T c (m * B), m * B)
    else []

/-- Nonempty sampled `(key, offset)` list (dummy `[(0, 0)]` when all buckets have `cnt ≤ B_s`). -/
@[expose] def r3Samples (A : ℕ) (T : List ℕ) : List (ℕ × ℕ) :=
  let raw := r3RawSamples A T
  if raw.isEmpty then [(0, 0)] else raw

/-- Strictly increasing nonempty key list for the chunk's X-fast trie. -/
@[expose] def r3SampleKeys (A : ℕ) (T : List ℕ) : List ℕ :=
  (r3Samples A T).map Prod.fst

/-- Parallel bucket-offset list (`offset = m * B_s < A`) for each key in `r3SampleKeys`. -/
@[expose] def r3SampleOffs (A : ℕ) (T : List ℕ) : List ℕ :=
  (r3Samples A T).map Prod.snd

theorem r3SampleKeys_nonempty (A : ℕ) (T : List ℕ) : 1 ≤ (r3SampleKeys A T).length := by
  dsimp only [r3SampleKeys, r3Samples]
  split_ifs with h
  · simp
  · simp only [List.length_map]
    cases hr : r3RawSamples A T with
    | nil => simp [hr] at h
    | cons _ _ => simp

theorem r3SampleOffs_length (A : ℕ) (T : List ℕ) :
    (r3SampleOffs A T).length = (r3SampleKeys A T).length := by
  simp [r3SampleOffs, r3SampleKeys]

theorem r3SampleOffs_lt {A : ℕ} (hA : 1 ≤ A) {T : List ℕ} (hTlen : T.length ≤ A) :
    ∀ o ∈ r3SampleOffs A T, o < A := by
  intro o ho
  dsimp only [r3SampleOffs, r3Samples] at ho
  split_ifs at ho
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho; omega
  · simp only [r3RawSamples, List.mem_map, List.mem_flatMap, List.mem_range] at ho
    rcases ho with ⟨⟨k, o'⟩, ⟨c, _, hm⟩, rfl⟩
    split_ifs at hm with hB
    · simp only [List.mem_map, List.mem_range] at hm
      rcases hm with ⟨m, hm_lt, hpair⟩
      have ho_eq : m * r3SampleStep A = o' := (Prod.mk.inj hpair).2
      have h1 : m * r3SampleStep A ≤ (T.count c - 1) / r3SampleStep A * r3SampleStep A :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.div_mul_le_self (T.count c - 1) (r3SampleStep A)
      have h3 : T.count c ≤ T.length := List.count_le_length
      omega
    · simp at hm

theorem r3SampleKeys_lt {A : ℕ} {T : List ℕ} (hTlen : T.length ≤ A) :
    ∀ k ∈ r3SampleKeys A T, k < 2 ^ r3XFastBits A := by
  have h2pow : A * A < 2 ^ r3XFastBits A := by
    have h1 : A < 2 ^ bitWidth A := lt_two_pow_bitWidth le_rfl
    have h2 : A * A < 2 ^ bitWidth A * 2 ^ bitWidth A := Nat.mul_lt_mul'' h1 h1
    rw [← pow_add, show bitWidth A + bitWidth A = r3XFastBits A by dsimp [r3XFastBits]; omega] at h2
    exact h2
  intro k hk
  dsimp only [r3SampleKeys, r3Samples] at hk
  split_ifs at hk
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk; exact Nat.two_pow_pos _
  · simp only [r3RawSamples, List.mem_map, List.mem_flatMap, List.mem_range] at hk
    rcases hk with ⟨⟨k', o⟩, ⟨c, hcA, hm⟩, rfl⟩
    split_ifs at hm with hB
    · simp only [List.mem_map, List.mem_range] at hm
      rcases hm with ⟨m, hm_lt, hpair⟩
      have hk_eq : c * A + strSelect T c (m * r3SampleStep A) = k' := (Prod.mk.inj hpair).1
      have hm_cnt : m * r3SampleStep A < T.count c := by
        have h1 : m * r3SampleStep A ≤ (T.count c - 1) / r3SampleStep A * r3SampleStep A :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 := Nat.div_mul_le_self (T.count c - 1) (r3SampleStep A)
        omega
      have hpos_lt : strSelect T c (m * r3SampleStep A) < A :=
        lt_of_lt_of_le (strSelect_lt hm_cnt) hTlen
      have hmul : (c + 1) * A ≤ A * A := Nat.mul_le_mul_right A hcA
      have hmul2 : (c + 1) * A = c * A + A := by ring
      omega
    · simp at hm

theorem r3SampleKeys_pairwise {A : ℕ} {T : List ℕ} (hTlen : T.length ≤ A) :
    (r3SampleKeys A T).Pairwise (· < ·) := by
  dsimp only [r3SampleKeys, r3Samples]
  split_ifs
  · simp
  · dsimp only [r3RawSamples]
    rw [List.map_flatMap, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro c _
      split_ifs with hB
      · rw [List.map_map, List.pairwise_map]
        refine (List.pairwise_lt_range).imp_of_mem ?_
        intro m₁ m₂ hm₁ hm₂ h12
        simp only [List.mem_range] at hm₁ hm₂
        have hBpos := r3SampleStep_pos A
        have hm₂_cnt : m₂ * r3SampleStep A < T.count c := by
          have h1 : m₂ * r3SampleStep A ≤ (T.count c - 1) / r3SampleStep A * r3SampleStep A :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 := Nat.div_mul_le_self (T.count c - 1) (r3SampleStep A)
          omega
        have hmul_lt : m₁ * r3SampleStep A < m₂ * r3SampleStep A :=
          Nat.mul_lt_mul_of_pos_right h12 (by omega)
        have hsel := strSelect_strictMono hmul_lt hm₂_cnt
        change c * A + strSelect T c (m₁ * r3SampleStep A) <
          c * A + strSelect T c (m₂ * r3SampleStep A)
        omega
      · simp
    · refine (List.pairwise_lt_range).imp_of_mem ?_
      intro c₁ c₂ _ _ h12 a ha b hb
      split_ifs at ha with hB1
      · split_ifs at hb with hB2
        · simp only [List.mem_map, List.mem_range] at ha hb
          rcases ha with ⟨⟨k₁, _⟩, ⟨m₁, hm₁, hp₁⟩, rfl⟩
          rcases hb with ⟨⟨k₂, _⟩, ⟨m₂, _, hp₂⟩, rfl⟩
          have hk₁ := (Prod.mk.inj hp₁).1; have hk₂ := (Prod.mk.inj hp₂).1
          have hm₁_cnt : m₁ * r3SampleStep A < T.count c₁ := by
            have h1 : m₁ * r3SampleStep A ≤ (T.count c₁ - 1) / r3SampleStep A * r3SampleStep A :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 := Nat.div_mul_le_self (T.count c₁ - 1) (r3SampleStep A)
            omega
          have hpos₁ : strSelect T c₁ (m₁ * r3SampleStep A) < A :=
            lt_of_lt_of_le (strSelect_lt hm₁_cnt) hTlen
          have hmul : (c₁ + 1) * A ≤ c₂ * A := Nat.mul_le_mul_right A h12
          have hmul2 : (c₁ + 1) * A = c₁ * A + A := by ring
          omega
        · simp at hb
      · simp at ha

/-- Cardinality upper bound: `(r3SampleKeys A T).length ≤ 2 * T.length / r3SampleStep A + 1`. -/
theorem r3SampleKeys_length_le {A : ℕ} {T : List ℕ} (hT : ∀ v ∈ T, v < A) :
    (r3SampleKeys A T).length ≤ 2 * T.length / r3SampleStep A + 1 := by
  dsimp only [r3SampleKeys, r3Samples]
  split_ifs
  · simp only [List.map_cons, List.map_nil, List.length_singleton]; exact Nat.le_add_left 1 _
  · rw [List.length_map]; dsimp only [r3RawSamples]; rw [List.length_flatMap]
    set B := r3SampleStep A
    have hBpos : 0 < B := r3SampleStep_pos A
    have hmul_sum : ∀ l : List ℕ, (l.map fun c ↦
        (if B < T.count c then
          ((List.range ((T.count c - 1) / B + 1)).map
            fun m ↦ (c * A + strSelect T c (m * B), m * B)).length else 0)).sum * B ≤
        2 * (l.map fun c ↦ T.count c).sum := by
      intro l; induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have hterm : (if B < T.count c then
            ((List.range ((T.count c - 1) / B + 1)).map
              fun m ↦ (c * A + strSelect T c (m * B), m * B)).length else 0) * B ≤
            2 * T.count c := by
          split_ifs with hB
          · simp only [List.length_map, List.length_range]
            have h1 := Nat.div_mul_le_self (T.count c - 1) B
            have h2 : ((T.count c - 1) / B + 1) * B = (T.count c - 1) / B * B + B := by ring
            omega
          · omega
        omega
    have htot := hmul_sum (List.range A)
    rw [sum_count_lt hT] at htot
    have hdiv := (Nat.le_div_iff_mul_le hBpos).mpr htot
    have hsimp : ∀ c, ((if B < T.count c then (List.range ((T.count c - 1) / B + 1)).map
          fun m ↦ (c * A + strSelect T c (m * B), m * B) else []).length) =
        (if B < T.count c then ((List.range ((T.count c - 1) / B + 1)).map
          fun m ↦ (c * A + strSelect T c (m * B), m * B)).length else 0) := by
      intro c; split_ifs <;> simp
    simp only [hsimp]
    omega

/-- Exact X-fast trie predecessor narrowing theorem for large buckets (`B_s < T.count c`):
querying `key = c * A + (j - 1)` when `0 < j` and `strSelect T c 0 < j` produces a valid
predecessor `idx` whose stored offset `base = (r3SampleOffs A T).getD idx 0` satisfies
`base < strRank T c j ≤ min (T.count c) (base + r3SampleStep A)`. -/
theorem r3Sample_pred_spec {A : ℕ} (hA : 1 ≤ A) {T : List ℕ} (hTlen : T.length ≤ A)
    {c j : ℕ} (hc : c < A) (hbig : r3SampleStep A < T.count c) (hj0 : 0 < j)
    (hjT : j ≤ T.length) (hfirst : strSelect T c 0 < j) :
    let K := r3SampleKeys A T
    let O := r3SampleOffs A T
    let qKey := c * A + (j - 1)
    K.getD 0 0 ≤ qKey ∧
    qKey < 2 ^ r3XFastBits A ∧
    ∀ idx < K.length, K.getD idx 0 ≤ qKey →
      (∀ idx' < K.length, idx < idx' → qKey < K.getD idx' 0) →
      let base := O.getD idx 0
      base < strRank T c j ∧ strRank T c j ≤ min (T.count c) (base + r3SampleStep A) := by
  dsimp only
  set B := r3SampleStep A
  have hBpos : 0 < B := r3SampleStep_pos A
  set raw := r3RawSamples A T
  have hmem_m : ∀ m, m < (T.count c - 1) / B + 1 →
      (c * A + strSelect T c (m * B), m * B) ∈ raw := by
    intro m hm
    dsimp only [raw, r3RawSamples]
    rw [List.mem_flatMap]
    refine ⟨c, List.mem_range.mpr hc, ?_⟩
    simp only [show r3SampleStep A < T.count c from hbig, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨m, hm, rfl⟩
  have hmem0 : (c * A + strSelect T c 0, 0) ∈ raw := by
    simpa using hmem_m 0 (Nat.succ_pos _)
  have hraw_ne : raw.isEmpty = false := by
    cases hr : raw with
    | nil => simp [hr] at hmem0
    | cons _ _ => rfl
  have hsamples_eq : r3Samples A T = raw := by simp [r3Samples, hraw_ne, raw]
  have hK_eq : r3SampleKeys A T = raw.map Prod.fst := by simp [r3SampleKeys, hsamples_eq]
  have hO_eq : r3SampleOffs A T = raw.map Prod.snd := by simp [r3SampleOffs, hsamples_eq]
  have hsort : (r3SampleKeys A T).Pairwise (· < ·) := r3SampleKeys_pairwise hTlen
  have hqKey_lt : c * A + (j - 1) < 2 ^ r3XFastBits A := by
    have h1 : A < 2 ^ bitWidth A := lt_two_pow_bitWidth le_rfl
    have h2 : A * A < 2 ^ bitWidth A * 2 ^ bitWidth A := Nat.mul_lt_mul'' h1 h1
    rw [← pow_add, show bitWidth A + bitWidth A = r3XFastBits A by dsimp [r3XFastBits]; omega] at h2
    have h3 : (c + 1) * A ≤ A * A := Nat.mul_le_mul_right A hc
    have h4 : (c + 1) * A = c * A + A := by ring
    omega
  have hk0_mem : c * A + strSelect T c 0 ∈ r3SampleKeys A T := by
    rw [hK_eq]; exact List.mem_map.mpr ⟨_, hmem0, rfl⟩
  have hK0_le : (r3SampleKeys A T).getD 0 0 ≤ c * A + (j - 1) := by
    rcases List.getElem_of_mem hk0_mem with ⟨i0, hi0, hval0⟩
    have h0_lt : 0 < (r3SampleKeys A T).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt, Option.getD_some]
    have hle : (r3SampleKeys A T)[0]'h0_lt ≤ (r3SampleKeys A T)[i0]'hi0 := by
      rcases Nat.eq_zero_or_pos i0 with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hsort 0 i0 h0_lt hi0 hpos)
    omega
  refine ⟨hK0_le, hqKey_lt, ?_⟩
  intro idx hidx_lt hle_q hgt_q
  have hidx_raw : idx < raw.length := by rw [hK_eq, List.length_map] at hidx_lt; exact hidx_lt
  have hpair_mem : raw[idx]'hidx_raw ∈ raw := List.getElem_mem hidx_raw
  have hK_idx : (r3SampleKeys A T).getD idx 0 = (raw[idx]'hidx_raw).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    simp [hK_eq]
  have hO_idx : (r3SampleOffs A T).getD idx 0 = (raw[idx]'hidx_raw).2 := by
    have hidxO : idx < (r3SampleOffs A T).length := by rw [r3SampleOffs_length]; exact hidx_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxO, Option.getD_some]
    simp [hO_eq]
  rw [hK_idx] at hle_q
  -- Prove `(raw[idx]).1 ≥ c * A + strSelect T c 0`, so `raw[idx]` belongs to symbol `c`!
  have hK_get : ∀ i (hi : i < (r3SampleKeys A T).length),
      (r3SampleKeys A T)[i]'hi = (raw[i]'(by rw [hK_eq, List.length_map] at hi; exact hi)).1 := by
    intro i hi
    have h1 : (r3SampleKeys A T)[i]'hi =
        (raw.map Prod.fst)[i]'(by rw [← hK_eq]; exact hi) := by congr 1
    rw [h1, List.getElem_map]
  have hge_first : c * A + strSelect T c 0 ≤ (raw[idx]'hidx_raw).1 := by
    rcases List.getElem_of_mem hk0_mem with ⟨i0, hi0, hval0⟩
    by_contra hlt
    have hidx_lt_i0 : idx < i0 := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt2
      · rw [hK_get i0 hi0] at hval0; omega
      · have h1 := List.pairwise_iff_getElem.mp hsort i0 idx hi0 hidx_lt hlt2
        rw [hK_get i0 hi0, hK_get idx hidx_lt] at h1
        rw [hK_get i0 hi0] at hval0; omega
    have hgt0 := hgt_q i0 hi0 hidx_lt_i0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some, hval0] at hgt0
    omega
  -- Extract `(c', m)` for `raw[idx]` and show `c' = c`.
  dsimp only [raw, r3RawSamples] at hpair_mem
  rw [List.mem_flatMap] at hpair_mem
  rcases hpair_mem with ⟨c', hc'A, hm'⟩
  have hc'A' : c' < A := List.mem_range.mp hc'A
  split_ifs at hm' with hB'
  · simp only [List.mem_map, List.mem_range] at hm'
    rcases hm' with ⟨m, hm_lt, hpair_eq⟩
    have hm_cnt : m * B < T.count c' := by
      have hm_lt' : m < (T.count c' - 1) / B + 1 := hm_lt
      have h1 : m * B ≤ (T.count c' - 1) / B * B := Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.div_mul_le_self (T.count c' - 1) B
      have hB'' : B < T.count c' := hB'
      omega
    have hpos_lt : strSelect T c' (m * B) < A := lt_of_lt_of_le (strSelect_lt hm_cnt) hTlen
    have hf1 : (raw[idx]'hidx_raw).1 = c' * A + strSelect T c' (m * B) :=
      (congrArg Prod.fst hpair_eq).symm
    have hf2 : (raw[idx]'hidx_raw).2 = m * B := (congrArg Prod.snd hpair_eq).symm
    have hc'_eq : c' = c := by
      have hdiv1 : (c' * A + strSelect T c' (m * B)) / A = c' := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpos_lt,
          Nat.zero_add]
      have hdiv2 : (c * A + (j - 1)) / A = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hdiv3 : (c * A + strSelect T c 0) / A = c := by
        have h0lt : strSelect T c 0 < A := lt_of_lt_of_le (strSelect_lt (by omega)) hTlen
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h0lt, Nat.zero_add]
      have hle1 : c ≤ c' := by
        rw [← hdiv3, ← hdiv1]; exact Nat.div_le_div_right (by omega)
      have hle2 : c' ≤ c := by
        rw [← hdiv1, ← hdiv2]; exact Nat.div_le_div_right (by omega)
      omega
    rcases hc'_eq with rfl
    rw [hO_idx, hf2]
    refine ⟨?_, ?_⟩
    · exact (strSelect_lt_iff_lt_strRank hm_cnt).mp (by omega)
    · refine le_min (strRank_le_count T c' j) ?_
      by_cases hlast : (m + 1) * B < T.count c'
      · have hm1_lt : m + 1 < (T.count c' - 1) / B + 1 := by
          have : m + 1 ≤ (T.count c' - 1) / B :=
            (Nat.le_div_iff_mul_le hBpos).mpr (by omega)
          omega
        have hmem1 : c' * A + strSelect T c' ((m + 1) * B) ∈ r3SampleKeys A T := by
          rw [hK_eq]; exact List.mem_map.mpr ⟨_, hmem_m (m + 1) hm1_lt, rfl⟩
        rcases List.getElem_of_mem hmem1 with ⟨i1, hi1, hval1⟩
        have hsel_lt : strSelect T c' (m * B) < strSelect T c' ((m + 1) * B) :=
          strSelect_strictMono (by nlinarith) hlast
        have hidx_lt_i1 : idx < i1 := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt2
          · rw [hK_get i1 hi1] at hval1; omega
          · have h1 := List.pairwise_iff_getElem.mp hsort i1 idx hi1 hidx_lt hlt2
            rw [hK_get i1 hi1, hK_get idx hidx_lt] at h1
            rw [hK_get i1 hi1] at hval1; omega
        have hgt1 := hgt_q i1 hi1 hidx_lt_i1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some, hval1]
          at hgt1
        have hnotlt : ¬ strSelect T c' ((m + 1) * B) < j := by omega
        have := (strSelect_lt_iff_lt_strRank (j := j) hlast).not.mp hnotlt
        have hexp : (m + 1) * B = m * B + B := by ring
        omega
      · have hle := strRank_le_count T c' j
        have hexp : (m + 1) * B = m * B + B := by ring
        omega
  · simp at hm'

/-! ### Semantic Characterization Equations for Regime 3 Parameters -/

theorem r3NumChunks_eq (A N : ℕ) : r3NumChunks A N = (N + A - 1) / A := rfl

theorem r3Chunk_eq (A : ℕ) (S : List ℕ) (r : ℕ) : r3Chunk A S r = (S.drop (r * A)).take A := rfl

theorem r3SampleStep_eq (A : ℕ) : r3SampleStep A = (max 1 (Nat.log 2 A)) ^ 4 := rfl

theorem r3PermParam_eq (A : ℕ) :
    r3PermParam A = max 1 (Nat.log 2 (max 2 (Nat.log 2 A))) := rfl

theorem r3XFastBits_eq (A : ℕ) : r3XFastBits A = 2 * bitWidth A := rfl

theorem r3GlobalX_eq (A : ℕ) (S : List ℕ) : r3GlobalX A S = unaryEncode (r3GlobalCounts A S) := rfl

theorem r3ChunkPerm_eq {A : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkPerm hS r = bucketPerm (r3Chunk_lt hS r) := rfl

end Papers.arxiv_2311_02427
