module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dyadic Sequence Embedding and Lempel–Ziv Complexity

Symbolic-sequence embeddings and complexity functionals for binary excursion codes of interval maps:

1. **Dyadic sequence embedding (`Papers.arxiv_2307_14518.dyadicEmbedding`)**: embeds a finite
   binary word $w = [S_1, \dots, S_N] \in \{0, 1\}^N$ into $[0, 1]$ via the truncated dyadic series
   $\sum_{i=1}^N S_i / 2^i$, satisfying sharp range bounds $0 \le K(w) \le 1 - 2^{-N}$,
   closed-form evaluations on constant words, and strict lexicographic monotonicity and
   injectivity on binary sequences of equal length.
2. **Greedy Lempel–Ziv phrase partition and complexity
   (`Papers.arxiv_2307_14518.lzPhrasePartition`, `Papers.arxiv_2307_14518.lzComplexity`)**:
   partitions a finite binary word sequentially into shortest substrings not yet present among
   previous phrases in the partition, subtracting $1$ when the terminal phrase duplicates an
   earlier phrase. Establishes concatenation reconstruction, nonemptiness of phrases,
   duplicate-freeness of `dropLast`, exact agreement with distinct-phrase cardinality
   `(lzPhrasePartition w).dedup.length`, positivity and linear upper bounds, and verification on the
   benchmark word `[010110010111]` yielding partition `{0, 1, 01, 10, 010, 11, 1}` and complexity
   $6$.
3. **Normalized Lempel–Ziv complexity and eventually periodic asymptotics
   (`Papers.arxiv_2307_14518.normalizedLzComplexity`, `Papers.arxiv_2307_14518.prefixWord`)**:
   defines $\overline{C}(w) = \frac{\ln N}{N} C(w)$ for words of length $N$, proves the
   quantitative sublinear bound $C(s_{[0, N)}) \le (M + p + 1)\sqrt{N}$ for every binary sequence
   $s : \mathbb{N} \to \mathrm{Bool}$ eventually periodic of period $p > 0$ after index $M$, and
   deduces $\overline{C}(s_{[0, N)}) \to 0$ as $N \to \infty$, with specializations to constant
   words and eventually period-$1$ and period-$2$ sequences.

## Main declarations

- `Papers.arxiv_2307_14518.dyadicEmbedding`, `Papers.arxiv_2307_14518.dyadicEmbedding_nonneg`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_le_one_sub_inv_two_pow`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_mem_Icc`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_replicate_false`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_replicate_true`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_lt_of_lex_lt`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_lt_iff_lex_lt`,
  `Papers.arxiv_2307_14518.dyadicEmbedding_injective_of_length_eq`.
- `Papers.arxiv_2307_14518.nextLzPhraseLen`, `Papers.arxiv_2307_14518.lzPhrasePartitionAux`,
  `Papers.arxiv_2307_14518.lzPhrasePartition`, `Papers.arxiv_2307_14518.lzComplexity`,
  `Papers.arxiv_2307_14518.flatten_lzPhrasePartition`,
  `Papers.arxiv_2307_14518.ne_nil_of_mem_lzPhrasePartition`,
  `Papers.arxiv_2307_14518.nodup_dropLast_lzPhrasePartition`,
  `Papers.arxiv_2307_14518.lzComplexity_eq_dedup_length`,
  `Papers.arxiv_2307_14518.lzComplexity_eq_card_toFinset`,
  `Papers.arxiv_2307_14518.lzComplexity_pos_of_ne_nil`,
  `Papers.arxiv_2307_14518.lzComplexity_le_length`,
  `Papers.arxiv_2307_14518.paperExampleWord`,
  `Papers.arxiv_2307_14518.lzPhrasePartition_paperExampleWord`,
  `Papers.arxiv_2307_14518.lzComplexity_paperExampleWord`.
- `Papers.arxiv_2307_14518.normalizedLzComplexity`,
  `Papers.arxiv_2307_14518.normalizedLzComplexity_nonneg`,
  `Papers.arxiv_2307_14518.prefixWord`,
  `Papers.arxiv_2307_14518.lzComplexity_prefixWord_le_mul_sqrt`,
  `Papers.arxiv_2307_14518.tendsto_normalizedLzComplexity_of_eventuallyPeriodic`,
  `Papers.arxiv_2307_14518.tendsto_normalizedLzComplexity_replicate`,
  `Papers.arxiv_2307_14518.tendsto_normalizedLzComplexity_eventually_const`,
  `Papers.arxiv_2307_14518.tendsto_normalizedLzComplexity_eventually_period_two`.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):

- Section II.B, lines 223–228 (dyadic sequence embedding $K = \sum_{i=1}^N S_i / 2^i$ into
  $[0, 1]$, one-sided constant-word evaluations, and prefix-order separation):
  `dyadicEmbedding`, `dyadicEmbedding_append`, `dyadicEmbedding_nonneg`,
  `dyadicEmbedding_le_one_sub_inv_two_pow`, `dyadicEmbedding_mem_Icc`,
  `dyadicEmbedding_replicate_false`, `dyadicEmbedding_replicate_true`,
  `dyadicEmbedding_lt_of_lex_lt`, `dyadicEmbedding_lt_iff_lex_lt`,
  `dyadicEmbedding_injective_of_length_eq`.
- Section III.B, lines 383–386 (greedy Lempel–Ziv phrase partition, terminal-duplicate adjustment,
  and the benchmark sequence `[010110010111]` of complexity $6$):
  `nextLzPhraseLen`, `lzPhrasePartitionAux`, `lzPhrasePartition`, `lzComplexity`,
  `flatten_lzPhrasePartition`, `ne_nil_of_mem_lzPhrasePartition`,
  `nodup_dropLast_lzPhrasePartition`, `lzComplexity_eq_dedup_length`,
  `lzComplexity_eq_card_toFinset`, `lzComplexity_pos_of_ne_nil`, `lzComplexity_le_length`,
  `paperExampleWord`, `lzPhrasePartition_paperExampleWord`, `lzComplexity_paperExampleWord`.
- Section III.B, lines 386–389 (normalized Lempel–Ziv complexity $\overline{C} = \frac{\ln N}{N} C$
  and vanishing complexity on trajectories converging to fixed points or period-$2$ orbits, or
  maintaining constant sign):
  `normalizedLzComplexity`, `normalizedLzComplexity_nonneg`, `prefixWord`,
  `lzComplexity_prefixWord_le_mul_sqrt`,
  `tendsto_normalizedLzComplexity_of_eventuallyPeriodic`,
  `tendsto_normalizedLzComplexity_replicate`,
  `tendsto_normalizedLzComplexity_eventually_const`,
  `tendsto_normalizedLzComplexity_eventually_period_two`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Finset
open scoped Topology

/-! ### Dyadic sequence embedding -/

/-- Truncated dyadic embedding of a finite binary sequence $w = [w_0, \dots, w_{N-1}]$ into
$[0, 1]$, mapping $w$ to $\sum_{i=0}^{N-1} \mathbf{1}_{w_i = \mathrm{true}} / 2^{i+1}$. -/
noncomputable def dyadicEmbedding (w : List Bool) : ℝ :=
  ∑ i : Fin w.length, (if w[i] then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.val + 1)

theorem dyadicEmbedding_def (w : List Bool) :
    dyadicEmbedding w =
      ∑ i : Fin w.length, (if w[i] then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.val + 1) :=
  rfl

@[simp, grind =]
theorem dyadicEmbedding_nil : dyadicEmbedding [] = 0 := by
  simp [dyadicEmbedding]

@[simp, grind =]
theorem dyadicEmbedding_cons (b : Bool) (bs : List Bool) :
    dyadicEmbedding (b :: bs) = (if b then (1 : ℝ) / 2 else 0) + dyadicEmbedding bs / 2 := by
  rw [dyadicEmbedding, dyadicEmbedding, div_eq_mul_inv (∑ _, _) 2, Finset.sum_mul]
  simp only [Fin.getElem_fin]
  change (∑ i : Fin (bs.length + 1),
      (if (b :: bs)[i.val] then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.val + 1)) = _
  rw [Fin.sum_univ_succ]
  congr 1
  · cases b <;> norm_num
  · refine sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, List.getElem_cons_succ, pow_succ]
    ring

/-- Concatenating binary words shifts the suffix contribution by $2^{-|u|}$. -/
theorem dyadicEmbedding_append (u v : List Bool) :
    dyadicEmbedding (u ++ v) = dyadicEmbedding u + dyadicEmbedding v / (2 : ℝ) ^ u.length := by
  induction u with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, dyadicEmbedding_cons, ih, List.length_cons, pow_succ]
    ring

/-- The dyadic embedding of any finite binary word is nonnegative. -/
theorem dyadicEmbedding_nonneg (w : List Bool) : 0 ≤ dyadicEmbedding w := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [dyadicEmbedding_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- The dyadic embedding of a binary word of length $N$ is bounded above by $1 - 2^{-N}$. -/
theorem dyadicEmbedding_le_one_sub_inv_two_pow (w : List Bool) :
    dyadicEmbedding w ≤ 1 - 1 / (2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [dyadicEmbedding_cons, List.length_cons, pow_succ]
    have hsplit : 1 - 1 / ((2 : ℝ) ^ bs.length * 2) = 1 / 2 + (1 - 1 / (2 : ℝ) ^ bs.length) / 2 :=
      by ring
    rw [hsplit]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Every finite binary word embeds into the closed unit interval $[0, 1]$. -/
theorem dyadicEmbedding_mem_Icc (w : List Bool) : dyadicEmbedding w ∈ Set.Icc 0 1 := by
  refine ⟨dyadicEmbedding_nonneg w, (dyadicEmbedding_le_one_sub_inv_two_pow w).trans ?_⟩
  have hpow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w.length := by positivity
  linarith

/-- The all-`false` binary word of length $N$ embeds to $0$. -/
@[simp, grind =]
theorem dyadicEmbedding_replicate_false (N : ℕ) :
    dyadicEmbedding (List.replicate N false) = 0 := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- The all-`true` binary word of length $N$ embeds to $1 - 2^{-N}$. -/
@[simp, grind =]
theorem dyadicEmbedding_replicate_true (N : ℕ) :
    dyadicEmbedding (List.replicate N true) = 1 - 1 / (2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, dyadicEmbedding_cons, ↓reduceIte, ih, pow_succ]
    ring

/-- On binary words of equal length, `dyadicEmbedding` is strictly monotone with respect to
lexicographic order. -/
theorem dyadicEmbedding_lt_of_lex_lt {u v : List Bool} (hlen : u.length = v.length)
    (hlex : List.Lex (· < ·) u v) : dyadicEmbedding u < dyadicEmbedding v := by
  induction hlex with
  | nil => simp at hlen
  | @rel a as b bs hab =>
    obtain ⟨rfl, rfl⟩ : a = false ∧ b = true := by
      revert hab
      cases a <;> cases b <;> decide
    simp only [dyadicEmbedding_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hu : dyadicEmbedding as ≤ 1 - 1 / (2 : ℝ) ^ as.length :=
      dyadicEmbedding_le_one_sub_inv_two_pow as
    have hpow : (0 : ℝ) < 1 / (2 : ℝ) ^ as.length := by positivity
    have hv : 0 ≤ dyadicEmbedding bs := dyadicEmbedding_nonneg bs
    linarith
  | @cons a as bs _ ih =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hlt := ih hlen
    simp only [dyadicEmbedding_cons]
    linarith

private lemma lex_trichotomy_of_length_eq {u v : List Bool} (hlen : u.length = v.length) :
    List.Lex (· < ·) u v ∨ u = v ∨ List.Lex (· < ·) v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (List.Lex.rel hab)
      · rcases ih hlen with hlt | rfl | hgt
        · exact Or.inl (List.Lex.cons hlt)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons hgt))
      · exact Or.inr (Or.inr (List.Lex.rel hba))

/-- On binary words of equal length, `dyadicEmbedding` is injective. -/
theorem dyadicEmbedding_injective_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (heq : dyadicEmbedding u = dyadicEmbedding v) : u = v := by
  rcases lex_trichotomy_of_length_eq hlen with hlt | heq' | hgt
  · exact absurd heq (dyadicEmbedding_lt_of_lex_lt hlen hlt).ne
  · exact heq'
  · exact absurd heq.symm (dyadicEmbedding_lt_of_lex_lt hlen.symm hgt).ne

/-- On binary words of equal length, strict inequality of dyadic embeddings is equivalent to
strict lexicographic order. -/
theorem dyadicEmbedding_lt_iff_lex_lt {u v : List Bool} (hlen : u.length = v.length) :
    dyadicEmbedding u < dyadicEmbedding v ↔ List.Lex (· < ·) u v := by
  refine ⟨fun hlt ↦ ?_, dyadicEmbedding_lt_of_lex_lt hlen⟩
  rcases lex_trichotomy_of_length_eq hlen with hlex | rfl | hgt
  · exact hlex
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt_of_gt (dyadicEmbedding_lt_of_lex_lt hlen.symm hgt))

/-! ### Greedy Lempel–Ziv distinct-phrase partition and complexity -/

/-- Length of the next greedy Lempel–Ziv phrase extracted from `rem` given already-observed phrases
`seen`: the smallest $k \in \{1, \dots, |\mathrm{rem}|\}$ with `rem.take k ∉ seen`, defaulting to
`rem.length` when every nonempty prefix of `rem` already belongs to `seen` (and $0$ on `[]`). -/
def nextLzPhraseLen (seen : List (List Bool)) (rem : List Bool) : ℕ :=
  match ((List.range rem.length).map (· + 1)).find? (fun k ↦ decide (rem.take k ∉ seen)) with
  | some k => k
  | none => rem.length

theorem nextLzPhraseLen_def (seen : List (List Bool)) (rem : List Bool) :
    nextLzPhraseLen seen rem =
      match ((List.range rem.length).map (· + 1)).find? (fun k ↦ decide (rem.take k ∉ seen)) with
      | some k => k
      | none => rem.length :=
  rfl

@[simp, grind =]
theorem nextLzPhraseLen_nil (seen : List (List Bool)) : nextLzPhraseLen seen [] = 0 :=
  rfl

/-- For nonempty `rem`, `nextLzPhraseLen seen rem` is strictly positive. -/
theorem nextLzPhraseLen_pos_of_ne_nil (seen : List (List Bool)) {rem : List Bool}
    (hrem : rem ≠ []) : 0 < nextLzPhraseLen seen rem := by
  rw [nextLzPhraseLen]
  split
  · rename_i k hk
    have hmem := List.mem_of_find?_eq_some hk
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    omega
  · exact List.length_pos_iff.mpr hrem

/-- The greedy phrase length never exceeds the remaining suffix length. -/
theorem nextLzPhraseLen_le_length (seen : List (List Bool)) (rem : List Bool) :
    nextLzPhraseLen seen rem ≤ rem.length := by
  rw [nextLzPhraseLen]
  split
  · rename_i k hk
    have hmem := List.mem_of_find?_eq_some hk
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    omega
  · exact le_rfl

/-- Every nonempty strict prefix of the chosen greedy phrase already belongs to `seen`. -/
theorem take_mem_of_lt_nextLzPhraseLen {seen : List (List Bool)} {rem : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j < nextLzPhraseLen seen rem) : rem.take j ∈ seen := by
  have hjlen : j - 1 < rem.length := by
    have hle := nextLzPhraseLen_le_length seen rem
    omega
  have hjmem : j ∈ (List.range rem.length).map (· + 1) := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨j - 1, hjlen, by omega⟩
  rw [nextLzPhraseLen] at hjk
  split at hjk
  · rename_i k hk
    rw [List.find?_eq_some_iff_append] at hk
    rcases hk with ⟨_, ys, xs, hxs, hbefore⟩
    have hj_not_after : j ∉ k :: xs := by
      have hsub : (k :: xs).Sublist ((List.range rem.length).map (· + 1)) := by
        rw [hxs]
        exact List.sublist_append_right ys (k :: xs)
      have hsorted : ((List.range rem.length).map (· + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1
      have hcons_pw := hsorted.sublist hsub
      rw [List.pairwise_cons] at hcons_pw
      intro hj_in
      simp only [List.mem_cons] at hj_in
      rcases hj_in with rfl | hj_xs
      · exact Nat.lt_irrefl _ hjk
      · exact Nat.lt_asymm hjk (hcons_pw.1 j hj_xs)
    have hj_in_before : j ∈ ys := by
      rw [hxs, List.mem_append] at hjmem
      exact hjmem.resolve_right hj_not_after
    have hfalse := hbefore j hj_in_before
    simpa using hfalse
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    have hfalse := hnone j hjmem
    simpa using hfalse

/-- Whenever `nextLzPhraseLen seen rem < rem.length`, the chosen greedy phrase does not belong to
`seen`. -/
theorem take_nextLzPhraseLen_notMem_of_lt_length {seen : List (List Bool)} {rem : List Bool}
    (hlt : nextLzPhraseLen seen rem < rem.length) :
    rem.take (nextLzPhraseLen seen rem) ∉ seen := by
  rw [nextLzPhraseLen] at hlt ⊢
  split at hlt
  · rename_i k hk
    have hprop := List.find?_some hk
    simpa using hprop
  · exact absurd hlt (Nat.lt_irrefl _)

/-- Auxiliary accumulator-passing greedy Lempel–Ziv phrase parser on a remaining suffix `rem`
given previously emitted phrases `seen`. -/
def lzPhrasePartitionAux (seen : List (List Bool)) (rem : List Bool) : List (List Bool) :=
  if rem = [] then
    []
  else
    let k := nextLzPhraseLen seen rem
    let p := rem.take k
    p :: lzPhrasePartitionAux (p :: seen) (rem.drop k)
termination_by rem.length
decreasing_by
  rename_i h
  have hk : 0 < nextLzPhraseLen seen rem := nextLzPhraseLen_pos_of_ne_nil seen h
  have hlen : 0 < rem.length := List.length_pos_iff.mpr h
  simp only [List.length_drop]
  omega

theorem lzPhrasePartitionAux_def (seen : List (List Bool)) (rem : List Bool) :
    lzPhrasePartitionAux seen rem =
      if rem = [] then
        []
      else
        let k := nextLzPhraseLen seen rem
        let p := rem.take k
        p :: lzPhrasePartitionAux (p :: seen) (rem.drop k) := by
  rw [lzPhrasePartitionAux]

@[simp, grind =]
theorem lzPhrasePartitionAux_nil (seen : List (List Bool)) : lzPhrasePartitionAux seen [] = [] := by
  rw [lzPhrasePartitionAux_def]
  simp

theorem lzPhrasePartitionAux_of_ne_nil (seen : List (List Bool)) {rem : List Bool}
    (hrem : rem ≠ []) :
    lzPhrasePartitionAux seen rem =
      rem.take (nextLzPhraseLen seen rem) ::
        lzPhrasePartitionAux (rem.take (nextLzPhraseLen seen rem) :: seen)
          (rem.drop (nextLzPhraseLen seen rem)) := by
  rw [lzPhrasePartitionAux_def]
  simp [hrem]

@[simp, grind =]
theorem lzPhrasePartitionAux_eq_nil_iff {seen : List (List Bool)} {rem : List Bool} :
    lzPhrasePartitionAux seen rem = [] ↔ rem = [] := by
  by_cases h : rem = []
  · simp [h]
  · simp [lzPhrasePartitionAux_of_ne_nil seen h, h]

/-- Greedy Lempel–Ziv phrase partition of a finite binary sequence `w`, extracting at each step the
shortest nonempty prefix not among the previously extracted phrases (or the full remainder at the
end of `w`). -/
def lzPhrasePartition (w : List Bool) : List (List Bool) :=
  lzPhrasePartitionAux [] w

theorem lzPhrasePartition_def (w : List Bool) :
    lzPhrasePartition w = lzPhrasePartitionAux [] w :=
  rfl

@[simp, grind =]
theorem lzPhrasePartition_nil : lzPhrasePartition [] = [] := by
  simp [lzPhrasePartition]

@[simp, grind =]
theorem lzPhrasePartition_eq_nil_iff {w : List Bool} : lzPhrasePartition w = [] ↔ w = [] := by
  simp [lzPhrasePartition]

/-- Lempel–Ziv complexity of a finite binary sequence `w`: the number of phrases in
`lzPhrasePartition w`, minus $1$ if the final phrase duplicates an earlier phrase in the
partition. -/
def lzComplexity (w : List Bool) : ℕ :=
  let ps := lzPhrasePartition w
  if h : ps = [] then
    0
  else
    let init := ps.dropLast
    let last := ps.getLast h
    if last ∈ init then ps.length - 1 else ps.length

theorem lzComplexity_def (w : List Bool) :
    lzComplexity w =
      let ps := lzPhrasePartition w
      if h : ps = [] then
        0
      else
        let init := ps.dropLast
        let last := ps.getLast h
        if last ∈ init then ps.length - 1 else ps.length :=
  rfl

@[simp, grind =]
theorem lzComplexity_nil : lzComplexity [] = 0 := by
  simp [lzComplexity]

private lemma flatten_lzPhrasePartitionAux (seen : List (List Bool)) (rem : List Bool) :
    (lzPhrasePartitionAux seen rem).flatten = rem := by
  induction hlen : rem.length using Nat.strong_induction_on generalizing seen rem with
  | ind n ih =>
    by_cases hrem : rem = []
    · simp [hrem]
    · rw [lzPhrasePartitionAux_of_ne_nil seen hrem, List.flatten_cons]
      have hk : 0 < nextLzPhraseLen seen rem := nextLzPhraseLen_pos_of_ne_nil seen hrem
      have hpos : 0 < rem.length := List.length_pos_iff.mpr hrem
      have hdrop_lt : (rem.drop (nextLzPhraseLen seen rem)).length < n := by
        simp only [List.length_drop]
        omega
      rw [ih _ hdrop_lt _ _ rfl, List.take_append_drop]

/-- Concatenating all phrases of `lzPhrasePartition w` reconstructs `w`. -/
@[simp, grind =]
theorem flatten_lzPhrasePartition (w : List Bool) : (lzPhrasePartition w).flatten = w :=
  flatten_lzPhrasePartitionAux [] w

private lemma ne_nil_of_mem_lzPhrasePartitionAux {seen : List (List Bool)} {rem : List Bool}
    {p : List Bool} (hp : p ∈ lzPhrasePartitionAux seen rem) : p ≠ [] := by
  induction hlen : rem.length using Nat.strong_induction_on generalizing seen rem with
  | ind n ih =>
    by_cases hrem : rem = []
    · simp [hrem] at hp
    · rw [lzPhrasePartitionAux_of_ne_nil seen hrem, List.mem_cons] at hp
      have hk : 0 < nextLzPhraseLen seen rem := nextLzPhraseLen_pos_of_ne_nil seen hrem
      rcases hp with rfl | hp_tail
      · simp only [ne_eq, List.take_eq_nil_iff, not_or]
        exact ⟨by omega, hrem⟩
      · have hpos : 0 < rem.length := List.length_pos_iff.mpr hrem
        have hdrop_lt : (rem.drop (nextLzPhraseLen seen rem)).length < n := by
          simp only [List.length_drop]
          omega
        exact ih _ hdrop_lt hp_tail rfl

/-- Every phrase in `lzPhrasePartition w` is nonempty. -/
theorem ne_nil_of_mem_lzPhrasePartition {w : List Bool} {p : List Bool}
    (hp : p ∈ lzPhrasePartition w) : p ≠ [] :=
  ne_nil_of_mem_lzPhrasePartitionAux hp

private lemma dropLast_lzPhrasePartitionAux_disjoint_and_nodup (seen : List (List Bool))
    (rem : List Bool) :
    (∀ q ∈ (lzPhrasePartitionAux seen rem).dropLast, q ∉ seen) ∧
      (lzPhrasePartitionAux seen rem).dropLast.Nodup := by
  induction hlen : rem.length using Nat.strong_induction_on generalizing seen rem with
  | ind n ih =>
    by_cases hrem : rem = []
    · simp [hrem]
    · rw [lzPhrasePartitionAux_of_ne_nil seen hrem]
      set k := nextLzPhraseLen seen rem
      set p := rem.take k
      by_cases hdrop : rem.drop k = []
      · simp [hdrop]
      · have hk_lt : k < rem.length := by
          simp only [List.drop_eq_nil_iff, not_le] at hdrop
          exact hdrop
        have hp_not_seen : p ∉ seen := take_nextLzPhraseLen_notMem_of_lt_length hk_lt
        have htail_ne : lzPhrasePartitionAux (p :: seen) (rem.drop k) ≠ [] := by
          simp [hdrop]
        have hk_pos : 0 < k := nextLzPhraseLen_pos_of_ne_nil seen hrem
        have hdrop_lt : (rem.drop k).length < n := by
          simp only [List.length_drop]
          omega
        obtain ⟨hdisj, hnodup⟩ := ih _ hdrop_lt (p :: seen) (rem.drop k) rfl
        rw [List.dropLast_cons_of_ne_nil htail_ne]
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq_tail
          · exact hp_not_seen
          · have hq_not := hdisj q hq_tail
            simp only [List.mem_cons, not_or] at hq_not
            exact hq_not.2
        · rw [List.nodup_cons]
          refine ⟨fun hp_mem ↦ ?_, hnodup⟩
          have hp_not := hdisj p hp_mem
          simp at hp_not

/-- All phrases of `lzPhrasePartition w` except possibly the final phrase are pairwise distinct. -/
theorem nodup_dropLast_lzPhrasePartition (w : List Bool) :
    (lzPhrasePartition w).dropLast.Nodup :=
  (dropLast_lzPhrasePartitionAux_disjoint_and_nodup [] w).2

/-- `lzComplexity w` equals the number of distinct phrases in `lzPhrasePartition w` measured by
`dedup.length`. -/
theorem lzComplexity_eq_dedup_length (w : List Bool) :
    lzComplexity w = (lzPhrasePartition w).dedup.length := by
  rw [lzComplexity_def]
  set ps := lzPhrasePartition w
  by_cases hps : ps = []
  · simp [hps]
  · simp only [hps, ↓reduceDIte]
    set init := ps.dropLast
    set last := ps.getLast hps
    have hsplit : init ++ [last] = ps := List.dropLast_append_getLast hps
    have hnodup : init.Nodup := nodup_dropLast_lzPhrasePartition w
    have hlen_ps : ps.length = init.length + 1 := by
      rw [← hsplit, List.length_append, List.length_singleton]
    have htoFinset : ps.toFinset = insert last init.toFinset := by
      rw [← hsplit]
      ext x
      simp
    rw [← List.card_toFinset, htoFinset]
    by_cases hmem : last ∈ init
    · have hmem_fs : last ∈ init.toFinset := List.mem_toFinset.mpr hmem
      simp only [hmem, ↓reduceIte, Finset.insert_eq_of_mem hmem_fs,
        List.toFinset_card_of_nodup hnodup, hlen_ps, Nat.add_sub_cancel]
    · have hmem_fs : last ∉ init.toFinset := mt List.mem_toFinset.mp hmem
      simp only [hmem, ↓reduceIte, card_insert_of_notMem hmem_fs,
        List.toFinset_card_of_nodup hnodup, hlen_ps]

/-- `lzComplexity w` equals the cardinality of `(lzPhrasePartition w).toFinset`. -/
theorem lzComplexity_eq_card_toFinset (w : List Bool) :
    lzComplexity w = (lzPhrasePartition w).toFinset.card := by
  rw [lzComplexity_eq_dedup_length, List.card_toFinset]

/-- Every nonempty binary sequence has strictly positive Lempel–Ziv complexity. -/
theorem lzComplexity_pos_of_ne_nil {w : List Bool} (hw : w ≠ []) : 0 < lzComplexity w := by
  rw [lzComplexity_eq_dedup_length, List.length_pos_iff, ne_eq, List.dedup_eq_nil,
    lzPhrasePartition_eq_nil_iff]
  exact hw

private lemma sublist_sum_le {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [List.sum_cons]
    exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    simp only [List.sum_cons]
    omega

/-- The Lempel–Ziv complexity of a finite binary sequence never exceeds its length. -/
theorem lzComplexity_le_length (w : List Bool) : lzComplexity w ≤ w.length := by
  rw [lzComplexity_eq_dedup_length]
  set ps := lzPhrasePartition w
  have hones : ps.dedup.length ≤ (ps.dedup.map List.length).sum := by
    have hle : ∀ q ∈ ps.dedup, 1 ≤ q.length := fun q hq ↦
      List.length_pos_iff.mpr (ne_nil_of_mem_lzPhrasePartition (List.mem_dedup.mp hq))
    calc
      ps.dedup.length = (ps.dedup.map fun _ ↦ 1).sum := by simp
      _ ≤ (ps.dedup.map List.length).sum := List.sum_le_sum hle
  have hsub : (ps.dedup.map List.length).sum ≤ (ps.map List.length).sum :=
    sublist_sum_le (List.dedup_sublist ps |>.map List.length)
  have hflat : (ps.map List.length).sum = w.length := by
    rw [← List.length_flatten, flatten_lzPhrasePartition]
  exact hones.trans (hsub.trans hflat.le)

/-- Benchmark 12-bit sequence `[010110010111]`. -/
def paperExampleWord : List Bool :=
  [false, true, false, true, true, false, false, true, false, true, true, true]

theorem paperExampleWord_def :
    paperExampleWord =
      [false, true, false, true, true, false, false, true, false, true, true, true] :=
  rfl

private lemma lzPhrasePartitionAux_step {seen : List (List Bool)} {rem p rem' : List Bool}
    {k : ℕ} (hrem : rem ≠ []) (hk : nextLzPhraseLen seen rem = k) (hp : rem.take k = p)
    (hd : rem.drop k = rem') :
    lzPhrasePartitionAux seen rem = p :: lzPhrasePartitionAux (p :: seen) rem' := by
  rw [lzPhrasePartitionAux_of_ne_nil seen hrem, hk, hp, hd]

/-- The benchmark sequence `[010110010111]` is partitioned into `{0, 1, 01, 10, 010, 11, 1}`. -/
theorem lzPhrasePartition_paperExampleWord :
    lzPhrasePartition paperExampleWord =
      [[false], [true], [false, true], [true, false], [false, true, false], [true, true],
        [true]] := by
  rw [lzPhrasePartition, paperExampleWord]
  refine (lzPhrasePartitionAux_step (by decide) (k := 1) (by decide) rfl rfl).trans (congrArg _ ?_)
  refine (lzPhrasePartitionAux_step (by decide) (k := 1) (by decide) rfl rfl).trans (congrArg _ ?_)
  refine (lzPhrasePartitionAux_step (by decide) (k := 2) (by decide) rfl rfl).trans (congrArg _ ?_)
  refine (lzPhrasePartitionAux_step (by decide) (k := 2) (by decide) rfl rfl).trans (congrArg _ ?_)
  refine (lzPhrasePartitionAux_step (by decide) (k := 3) (by decide) rfl rfl).trans (congrArg _ ?_)
  refine (lzPhrasePartitionAux_step (by decide) (k := 2) (by decide) rfl rfl).trans (congrArg _ ?_)
  refine (lzPhrasePartitionAux_step (by decide) (k := 1) (by decide) rfl rfl).trans (congrArg _ ?_)
  exact lzPhrasePartitionAux_nil _

/-- The benchmark sequence `[010110010111]` has Lempel–Ziv complexity $6$. -/
theorem lzComplexity_paperExampleWord : lzComplexity paperExampleWord = 6 := by
  rw [lzComplexity_def, lzPhrasePartition_paperExampleWord]
  decide

/-! ### Normalized Lempel–Ziv complexity and eventually periodic asymptotics -/

/-- Normalized Lempel–Ziv complexity $\overline{C}(w) = \frac{\ln |w|}{|w|} C(w)$ of a finite binary
word `w`. -/
noncomputable def normalizedLzComplexity (w : List Bool) : ℝ :=
  (Real.log w.length / w.length) * (lzComplexity w : ℝ)

theorem normalizedLzComplexity_def :
    normalizedLzComplexity =
      fun w : List Bool ↦ (Real.log w.length / w.length) * (lzComplexity w : ℝ) :=
  rfl

@[simp, grind =]
theorem normalizedLzComplexity_apply (w : List Bool) :
    normalizedLzComplexity w = (Real.log w.length / w.length) * (lzComplexity w : ℝ) :=
  rfl

/-- Normalized Lempel–Ziv complexity is nonnegative on every finite binary word. -/
theorem normalizedLzComplexity_nonneg (w : List Bool) : 0 ≤ normalizedLzComplexity w := by
  rw [normalizedLzComplexity_apply]
  by_cases hw : w = []
  · simp [hw]
  · have hpos : 1 ≤ w.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hw)
    have hcast : (1 : ℝ) ≤ w.length := by exact_mod_cast hpos
    have hlog : 0 ≤ Real.log w.length := Real.log_nonneg hcast
    positivity

/-- Length-$N$ initial prefix $[s(0), s(1), \dots, s(N-1)]$ of an infinite binary sequence
`s : ℕ → Bool`. -/
def prefixWord (s : ℕ → Bool) (N : ℕ) : List Bool :=
  List.ofFn fun i : Fin N ↦ s i.val

theorem prefixWord_def (s : ℕ → Bool) (N : ℕ) :
    prefixWord s N = List.ofFn fun i : Fin N ↦ s i.val :=
  rfl

@[simp, grind =]
theorem length_prefixWord (s : ℕ → Bool) (N : ℕ) : (prefixWord s N).length = N := by
  simp [prefixWord]

@[simp, grind =]
theorem prefixWord_zero (s : ℕ → Bool) : prefixWord s 0 = [] := by
  simp [prefixWord]

@[simp]
theorem prefixWord_const (b : Bool) (N : ℕ) :
    prefixWord (fun _ ↦ b) N = List.replicate N b := by
  simp [prefixWord]

private lemma exists_slice_of_mem_flatten {α : Type*} {ps : List (List α)} {q : List α}
    (hq : q ∈ ps) :
    ∃ i : ℕ, i + q.length ≤ ps.flatten.length ∧ q = (ps.flatten.drop i).take q.length := by
  induction ps with
  | nil => simp at hq
  | cons p rest ih =>
    simp only [List.mem_cons, List.flatten_cons, List.length_append] at hq ⊢
    rcases hq with rfl | hq_rest
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨i, hi, hq_eq⟩ := ih hq_rest
      refine ⟨p.length + i, by omega, ?_⟩
      simp only [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right p.length i),
        List.nil_append, Nat.add_sub_cancel_left]
      exact hq_eq

private lemma drop_take_prefixWord_eq_ofFn (s : ℕ → Bool) {N i L : ℕ} (hiL : i + L ≤ N) :
    ((prefixWord s N).drop i).take L = List.ofFn fun k : Fin L ↦ s (i + k.val) := by
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · simp only [List.length_take, List.length_drop, length_prefixWord, List.length_ofFn]
    omega
  · simp [prefixWord]

private lemma add_mul_period_eq {s : ℕ → Bool} {M p : ℕ} (hper : ∀ n ≥ M, s (n + p) = s n) :
    ∀ q n : ℕ, M ≤ n → s (n + p * q) = s n := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    intro n hn
    have hstep : n + p * (q + 1) = (n + p * q) + p := by ring
    rw [hstep, hper (n + p * q) (by omega), ih n hn]

private lemma card_phrases_of_length_le {s : ℕ → Bool} {M p : ℕ} (hp : 0 < p)
    (hper : ∀ n ≥ M, s (n + p) = s n) (N L : ℕ) :
    ((lzPhrasePartition (prefixWord s N)).toFinset.filter fun q ↦ q.length = L).card ≤ M + p := by
  let sliceAt (j : ℕ) : List Bool := List.ofFn fun k : Fin L ↦ s (j + k.val)
  let A : Finset (List Bool) :=
    (Finset.range M).image sliceAt ∪ (Finset.range p).image fun r ↦ sliceAt (M + r)
  have hsub :
      ((lzPhrasePartition (prefixWord s N)).toFinset.filter fun q ↦ q.length = L) ⊆ A := by
    intro q hq
    simp only [mem_filter, List.mem_toFinset] at hq
    obtain ⟨hq_mem, rfl⟩ := hq
    obtain ⟨i, hi_le, hq_slice⟩ := exists_slice_of_mem_flatten hq_mem
    rw [flatten_lzPhrasePartition] at hi_le hq_slice
    rw [length_prefixWord] at hi_le
    rw [drop_take_prefixWord_eq_ofFn s hi_le] at hq_slice
    by_cases hiM : i < M
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hiM, hq_slice.symm⟩)
    · push Not at hiM
      refine mem_union_right _ (mem_image.mpr ⟨(i - M) % p, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩)
      refine Eq.trans ?_ hq_slice.symm
      dsimp only [sliceAt]
      congr 1
      funext k
      have hdiv : i + k.val = (M + (i - M) % p + k.val) + p * ((i - M) / p) := by
        have hdm := Nat.div_add_mod (i - M) p
        omega
      rw [hdiv, add_mul_period_eq hper ((i - M) / p) _ (by omega)]
  calc
    ((lzPhrasePartition (prefixWord s N)).toFinset.filter fun q ↦ q.length = L).card
      ≤ A.card := card_le_card hsub
    _ ≤ ((Finset.range M).image sliceAt).card +
          ((Finset.range p).image fun r ↦ sliceAt (M + r)).card := card_union_le _ _
    _ ≤ (Finset.range M).card + (Finset.range p).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = M + p := by simp

/-- Quantitative sublinear Lempel–Ziv complexity bound for eventually periodic binary sequences:
if $s(n + p) = s(n)$ for all $n \ge M$ with $p > 0$, then every length-$N$ prefix satisfies
$C(s_{[0, N)}) \le (M + p + 1) \lfloor \sqrt{N} \rfloor$. -/
theorem lzComplexity_prefixWord_le_mul_sqrt {s : ℕ → Bool} {M p : ℕ} (hp : 0 < p)
    (hper : ∀ n ≥ M, s (n + p) = s n) (N : ℕ) :
    lzComplexity (prefixWord s N) ≤ (M + p + 1) * Nat.sqrt N := by
  rw [lzComplexity_eq_card_toFinset]
  set ps := lzPhrasePartition (prefixWord s N)
  set S := ps.toFinset
  set m := Nat.sqrt N
  have hpart :
      S.card = (S.filter fun q ↦ q.length ≤ m).card + (S.filter fun q ↦ ¬ q.length ≤ m).card :=
    (card_filter_add_card_filter_not (fun q : List Bool ↦ q.length ≤ m)).symm
  have hshort_sub :
      (S.filter fun q ↦ q.length ≤ m) ⊆
        (Finset.Icc 1 m).biUnion fun L ↦ S.filter fun q ↦ q.length = L := by
    intro q hq
    simp only [mem_filter, Finset.mem_biUnion, Finset.mem_Icc] at hq ⊢
    have hq_pos : 1 ≤ q.length :=
      Nat.succ_le_of_lt
        (List.length_pos_iff.mpr (ne_nil_of_mem_lzPhrasePartition (List.mem_toFinset.mp hq.1)))
    exact ⟨q.length, ⟨hq_pos, hq.2⟩, hq.1, rfl⟩
  have hshort : (S.filter fun q ↦ q.length ≤ m).card ≤ (M + p) * m := by
    calc
      (S.filter fun q ↦ q.length ≤ m).card
        ≤ ((Finset.Icc 1 m).biUnion fun L ↦ S.filter fun q ↦ q.length = L).card :=
          card_le_card hshort_sub
      _ ≤ ∑ L ∈ Finset.Icc 1 m, (S.filter fun q ↦ q.length = L).card := card_biUnion_le
      _ ≤ ∑ _L ∈ Finset.Icc 1 m, (M + p) :=
          sum_le_sum fun L _ ↦ card_phrases_of_length_le hp hper N L
      _ = (M + p) * m := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, smul_eq_mul]
          ring
  have hsum_S : ∑ q ∈ S, q.length ≤ N := by
    have hdedup_eq : ps.dedup.toFinset = S := by
      ext q
      simp [S]
    rw [← hdedup_eq, List.sum_toFinset _ (List.nodup_dedup ps)]
    calc
      (ps.dedup.map List.length).sum
        ≤ (ps.map List.length).sum := sublist_sum_le ((List.dedup_sublist ps).map List.length)
      _ = (prefixWord s N).length := by rw [← List.length_flatten, flatten_lzPhrasePartition]
      _ = N := length_prefixWord s N
  have hlong_mul : (S.filter fun q ↦ ¬ q.length ≤ m).card * (m + 1) ≤ N := by
    calc
      (S.filter fun q ↦ ¬ q.length ≤ m).card * (m + 1)
        = ∑ _q ∈ S.filter (fun q ↦ ¬ q.length ≤ m), (m + 1) := by simp
      _ ≤ ∑ q ∈ S.filter (fun q ↦ ¬ q.length ≤ m), q.length := by
          refine sum_le_sum fun q hq ↦ ?_
          simp only [mem_filter, not_le] at hq
          exact hq.2
      _ ≤ ∑ q ∈ S, q.length := sum_le_sum_of_subset (filter_subset _ S)
      _ ≤ N := hsum_S
  have hN_lt : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
  have hlong : (S.filter fun q ↦ ¬ q.length ≤ m).card ≤ m := by
    have hlt_mul : (S.filter fun q ↦ ¬ q.length ≤ m).card * (m + 1) < (m + 1) * (m + 1) :=
      lt_of_le_of_lt hlong_mul hN_lt
    have hlt : (S.filter fun q ↦ ¬ q.length ≤ m).card < m + 1 :=
      Nat.lt_of_mul_lt_mul_right hlt_mul
    omega
  calc
    S.card = (S.filter fun q ↦ q.length ≤ m).card + (S.filter fun q ↦ ¬ q.length ≤ m).card := hpart
    _ ≤ (M + p) * m + m := Nat.add_le_add hshort hlong
    _ = (M + p + 1) * m := by ring

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
  have hb : b ≤ max b 0 := le_max_left b 0
  have h0 : 0 ≤ max b 0 := le_max_right b 0
  have hx0 : 0 ≤ x := (sq_nonneg (max b 0)).trans hx
  exact hb.trans ((Real.le_sqrt h0 hx0).mpr hx)

/-- For any eventually periodic binary sequence $s : \mathbb{N} \to \mathrm{Bool}$, the normalized
Lempel–Ziv complexity of its length-$N$ prefixes converges to $0$ as $N \to \infty$. -/
theorem tendsto_normalizedLzComplexity_of_eventuallyPeriodic {s : ℕ → Bool}
    (hper : ∃ M p : ℕ, 0 < p ∧ ∀ n ≥ M, s (n + p) = s n) :
    Tendsto (fun N ↦ normalizedLzComplexity (prefixWord s N)) atTop (𝓝 0) := by
  rcases hper with ⟨M, p, hp, hMp⟩
  set C : ℝ := ((M + p + 1 : ℕ) : ℝ)
  have hupper_tendsto :
      Tendsto (fun N : ℕ ↦ (4 * C) / Real.sqrt (Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    have hsqrt2 : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.sqrt (N : ℝ))) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsqrt2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun N ↦ normalizedLzComplexity_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [normalizedLzComplexity_apply, length_prefixWord]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_one
  have hlz : (lzComplexity (prefixWord s N) : ℝ) ≤ C * (Nat.sqrt N : ℝ) := by
    dsimp only [C]
    exact_mod_cast lzComplexity_prefixWord_le_mul_sqrt hp hMp N
  have hnsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hsq' : ((Nat.sqrt N : ℝ)) ^ 2 = ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hsq']
    exact_mod_cast hsq
  set x := Real.sqrt (Real.sqrt (N : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hx_sq : x ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx_pow4 : x ^ 4 = (N : ℝ) := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hx_sq]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hlog_le : Real.log (N : ℝ) ≤ 4 * x := by
    have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    rw [← hx_pow4, Real.log_pow]
    push_cast
    linarith
  have hC_nonneg : 0 ≤ C := by positivity
  calc
    (Real.log (N : ℝ) / (N : ℝ)) * (lzComplexity (prefixWord s N) : ℝ)
      ≤ (Real.log (N : ℝ) / (N : ℝ)) * (C * Real.sqrt (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (hlz.trans ?_) (div_nonneg hlog_nonneg hN_pos.le)
        exact mul_le_mul_of_nonneg_left hnsqrt hC_nonneg
    _ ≤ ((4 * x) / (N : ℝ)) * (C * Real.sqrt (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_right hlog_le hN_pos.le
    _ = (4 * C) / x := by
        rw [← hx_sq, ← hx_pow4]
        field_simp
    _ = (4 * C) / Real.sqrt (Real.sqrt (N : ℝ)) := rfl

/-- Constant binary words `List.replicate N b` have asymptotically vanishing normalized Lempel–Ziv
complexity as $N \to \infty$. -/
theorem tendsto_normalizedLzComplexity_replicate (b : Bool) :
    Tendsto (fun N ↦ normalizedLzComplexity (List.replicate N b)) atTop (𝓝 0) := by
  simpa only [prefixWord_const] using
    tendsto_normalizedLzComplexity_of_eventuallyPeriodic (s := fun _ ↦ b)
      ⟨0, 1, Nat.zero_lt_one, fun _ _ ↦ rfl⟩

/-- Binary sequences that are eventually constant ($s(n + 1) = s(n)$ for all $n \ge M$) have
asymptotically vanishing normalized Lempel–Ziv complexity as $N \to \infty$. -/
theorem tendsto_normalizedLzComplexity_eventually_const {s : ℕ → Bool}
    (hconst : ∃ M : ℕ, ∀ n ≥ M, s (n + 1) = s n) :
    Tendsto (fun N ↦ normalizedLzComplexity (prefixWord s N)) atTop (𝓝 0) := by
  rcases hconst with ⟨M, hM⟩
  exact tendsto_normalizedLzComplexity_of_eventuallyPeriodic ⟨M, 1, Nat.zero_lt_one, hM⟩

/-- Binary sequences that are eventually $2$-periodic ($s(n + 2) = s(n)$ for all $n \ge M$) have
asymptotically vanishing normalized Lempel–Ziv complexity as $N \to \infty$. -/
theorem tendsto_normalizedLzComplexity_eventually_period_two {s : ℕ → Bool}
    (hper : ∃ M : ℕ, ∀ n ≥ M, s (n + 2) = s n) :
    Tendsto (fun N ↦ normalizedLzComplexity (prefixWord s N)) atTop (𝓝 0) := by
  rcases hper with ⟨M, hM⟩
  exact tendsto_normalizedLzComplexity_of_eventuallyPeriodic ⟨M, 2, Nat.zero_lt_two, hM⟩

end Papers.arxiv_2307_14518
end
