module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarno N. Alanko, Elena Biagi, Simon J.
   Puglisi, "Longest Common Prefix Arrays for Succinct k-Spectra", arXiv:2306.04850,
   https://arxiv.org/abs/2306.04850. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.WithBot
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and SBWT Definitions for Succinct $k$-Spectra

This module formalizes Section 2 (`sec:prelims`, Definitions 1–7) of Alanko, Biagi, and Puglisi,
"Longest Common Prefix Arrays for Succinct $k$-Spectra" (`arXiv:2306.04850`, `main.tex:164-288`).

Strings over a finite linearly ordered alphabet `Σ` are modeled as `List Σ`, and left-padded
strings over `Σ ∪ {$}` (where `$` is strictly smaller than every letter in `Σ`) are modeled as
`List (WithBot Σ)` with `⊥` representing `$`. Colexicographic order is `u.reverse ≤ v.reverse`
using Mathlib's lexicographic `LinearOrder` on lists, and longest common suffix length `lcsLen`
is defined directly via `List.lcpLen u.reverse v.reverse` from
`CslibFrontier.Foundations.Data.List.CommonPrefix`.

## Main definitions

* `lcsLen`: length of the longest common suffix of two lists.
* `kSpectrum`, `kSpectrumMulti`: the $k$-spectrum $S_k(T)$ and $S_k(T_1, \dots, T_m)$ (Def. 1).
* `kPrefixSet`, `kPrefixSetMulti`: the $k$-prefix set $P_k(T)$ (`def:prefix_set`, Def. 2).
* `kSourceSet`: the $k$-source set $R_k(K)$ (`def:k_source_node`, Def. 3).
* `extendedKSpectrum`: the extended $k$-spectrum $S'_k(T_1, \dots, T_m)$
  (`def:extended_k_spectrum`, Def. 4).
* `sortedSpectrum`, `sbwtSize`, `sortedKmer`: colexicographically sorted extended $k$-spectrum.
* `sbwtSubset`, `sbwtSequence`: the Spectral Burrows-Wheeler Transform (SBWT) sequence (Def. 5).
* `plainMatrixSBWT`: the plain binary matrix representation of the SBWT (`def:PlainMatrix`,
  Def. 6).
* `lcsVal`, `lcsArray`: the longest common suffix (LCS) array (`def:LCS-array`, Def. 7).

## Main results

* `bot_prefix_of_mem_extendedKSpectrum`: every $k$-mer in $S'_k$ has all `$` characters as a
  prefix.
* `exists_predecessor_of_mem_extendedKSpectrum`: every $k$-mer in $S'_k \setminus \{\$^k\}$ has a
  predecessor in $S'_k$ whose $(k-1)$-suffix matches its $(k-1)$-prefix.
* `sortedKmer_zero`: the colexicographically smallest element of $S'_k$ is $\$^k$.
* `lcsArray_eq_lcpArray_rev`: Footnote 1 (`main.tex:148`) equivalence between the LCS array of
  the colex-ordered extended $k$-spectrum and the LCP array of the lex-ordered reversed spectrum.
-/

public section

namespace Papers.arxiv_2306_04850

/-! ### Longest common suffix and colexicographic order -/

section ColexLcs

variable {α : Type*}

/-- Length of the longest common suffix of two lists, defined via `List.lcpLen` on reversals. -/
def lcsLen [DecidableEq α] (u v : List α) : ℕ :=
  List.lcpLen u.reverse v.reverse

/-- Colexicographic non-strict order on lists: lexicographic order on reversed lists. -/
def colexLe [LinearOrder α] (u v : List α) : Prop :=
  u.reverse ≤ v.reverse

/-- Colexicographic strict order on lists: strict lexicographic order on reversed lists. -/
def colexLt [LinearOrder α] (u v : List α) : Prop :=
  u.reverse < v.reverse

theorem colexLe_iff [LinearOrder α] {u v : List α} : colexLe u v ↔ u.reverse ≤ v.reverse :=
  Iff.rfl

theorem colexLt_iff [LinearOrder α] {u v : List α} : colexLt u v ↔ u.reverse < v.reverse :=
  Iff.rfl

theorem lcsLen_comm [DecidableEq α] (u v : List α) : lcsLen u v = lcsLen v u :=
  List.lcpLen_comm u.reverse v.reverse

theorem lcsLen_eq_lcpLen_reverse [DecidableEq α] (u v : List α) :
    lcsLen u v = List.lcpLen u.reverse v.reverse := by
  rfl

@[simp]
theorem lcsLen_self [DecidableEq α] (u : List α) : lcsLen u u = u.length := by
  simpa only [lcsLen, List.length_reverse] using List.lcpLen_self u.reverse

@[simp]
theorem lcsLen_nil_left [DecidableEq α] (v : List α) : lcsLen [] v = 0 := by
  simp only [lcsLen, List.reverse_nil, List.lcpLen_nil_left]

@[simp]
theorem lcsLen_nil_right [DecidableEq α] (u : List α) : lcsLen u [] = 0 := by
  simp only [lcsLen, List.reverse_nil, List.lcpLen_nil_right]

theorem lcsLen_le_length_left [DecidableEq α] (u v : List α) : lcsLen u v ≤ u.length := by
  simpa only [lcsLen, List.length_reverse] using List.lcpLen_le_length_left u.reverse v.reverse

theorem lcsLen_le_length_right [DecidableEq α] (u v : List α) : lcsLen u v ≤ v.length := by
  simpa only [lcsLen, List.length_reverse] using List.lcpLen_le_length_right u.reverse v.reverse

theorem lcsLen_append_singleton [DecidableEq α] (u v : List α) (a b : α) :
    lcsLen (u ++ [a]) (v ++ [b]) = if a = b then lcsLen u v + 1 else 0 := by
  simp only [lcsLen, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.lcpLen_cons_cons]

@[simp]
theorem lcsLen_append_singleton_self [DecidableEq α] (u v : List α) (a : α) :
    lcsLen (u ++ [a]) (v ++ [a]) = lcsLen u v + 1 := by
  simp only [lcsLen_append_singleton, ↓reduceIte]

/-- `m ≤ lcsLen u v` iff both lists have length at least `m` and share the same `m`-suffix. -/
theorem le_lcsLen_iff [DecidableEq α] {u v : List α} {m : ℕ} :
    m ≤ lcsLen u v ↔ m ≤ u.length ∧ m ≤ v.length ∧ u.drop (u.length - m) = v.drop (v.length - m) :=
  by
  rw [lcsLen, List.le_lcpLen_iff, List.length_reverse, List.length_reverse]
  constructor
  · rintro ⟨hu, hv, htake⟩
    refine ⟨hu, hv, ?_⟩
    have h1 : (u.reverse.take m).reverse = (v.reverse.take m).reverse := congrArg List.reverse htake
    simpa only [List.take_reverse, List.reverse_reverse] using h1
  · rintro ⟨hu, hv, hdrop⟩
    refine ⟨hu, hv, ?_⟩
    have h1 : (u.drop (u.length - m)).reverse = (v.drop (v.length - m)).reverse :=
      congrArg List.reverse hdrop
    simpa only [List.take_reverse] using h1

/-- If `u` and `v` have equal length `k` and `m ≤ k`, then `m ≤ lcsLen u v` iff they agree on
every index from `k - m` to `k - 1`. -/
theorem le_lcsLen_iff_getElem [DecidableEq α] {u v : List α} {k m : ℕ}
    (hu : u.length = k) (hv : v.length = k) (hm : m ≤ k) :
    m ≤ lcsLen u v ↔
      ∀ j : ℕ, (hj : j < m) →
        u[k - 1 - j]'(by omega) = v[k - 1 - j]'(by omega) := by
  rw [le_lcsLen_iff, hu, hv]
  constructor
  · rintro ⟨_, _, hdrop⟩ j hj
    have hget := congrArg (fun l : List α ↦ l[m - 1 - j]?) hdrop
    simp only [List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : k - m + (m - 1 - j) < u.length),
      List.getElem?_eq_getElem (by omega : k - m + (m - 1 - j) < v.length),
      Option.some.injEq] at hget
    have heq : k - m + (m - 1 - j) = k - 1 - j := by omega
    simpa only [heq] using hget
  · intro hget
    refine ⟨hm, hm, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_drop, hu, hv]
    · intro i hi1 _
      simp only [List.length_drop, hu] at hi1
      simp only [List.getElem_drop]
      have hj : m - 1 - i < m := by omega
      have hspec := hget (m - 1 - i) hj
      have heq : k - 1 - (m - 1 - i) = k - m + i := by omega
      simpa only [heq] using hspec

/-- Two equal-length distinct lists have `lcsLen u v < k`. -/
theorem lcsLen_lt_of_ne [DecidableEq α] {u v : List α} {k : ℕ}
    (hu : u.length = k) (hv : v.length = k) (hne : u ≠ v) :
    lcsLen u v < k := by
  by_contra h
  push Not at h
  have hle : k ≤ lcsLen u v := h
  rw [le_lcsLen_iff, hu, hv, Nat.sub_self, List.drop_zero, List.drop_zero] at hle
  exact hne hle.2.2

/-- A suffix of `u` has length at most `lcsLen u v` iff it is also a suffix of `v`. -/
theorem length_le_lcsLen_of_suffix_iff [DecidableEq α] {w u v : List α} (hw : w <:+ u) :
    w.length ≤ lcsLen u v ↔ w <:+ v := by
  rw [lcsLen, ← List.length_reverse]
  obtain ⟨p, rfl⟩ := hw
  rw [List.reverse_append]
  simpa only [List.reverse_prefix] using
    (List.length_le_lcpLen_append_iff (u := w.reverse) (x := p.reverse) (v := v.reverse))

/-- Colexicographic convexity of suffix sets: if `s <:+ a`, `s <:+ b`, and `a ≤_colex c ≤_colex b`,
then `s <:+ c`. -/
theorem isSuffix_of_colex_le [LinearOrder α] {s a b c : List α}
    (ha : s <:+ a) (hb : s <:+ b) (hac : colexLe a c) (hcb : colexLe c b) :
    s <:+ c := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact List.IsPrefix.of_prefix_of_le_of_le ha hb hac hcb

/-- Monotonicity of `lcsLen` in colexicographic order (left endpoint). -/
theorem lcsLen_le_lcsLen_of_colex_le_left [LinearOrder α] {u v x : List α}
    (huv : colexLe u v) (hvx : colexLe v x) :
    lcsLen u x ≤ lcsLen u v :=
  List.lcpLen_le_lcpLen_of_le_of_le_left huv hvx

/-- Monotonicity of `lcsLen` in colexicographic order (right endpoint). -/
theorem lcsLen_le_lcsLen_of_colex_le_right [LinearOrder α] {u v x : List α}
    (huv : colexLe u v) (hvx : colexLe v x) :
    lcsLen u x ≤ lcsLen v x :=
  List.lcpLen_le_lcpLen_of_le_of_le_right huv hvx

/-- Strict colex comparison of lists after appending a single character. -/
theorem colexLt_append_singleton_iff [LinearOrder α] (u v : List α) (a b : α) :
    colexLt (u ++ [a]) (v ++ [b]) ↔ a < b ∨ a = b ∧ colexLt u v := by
  simp only [colexLt, List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact List.cons_lex_cons_iff

/-- Two equal-length lists with `u <_{colex} v` differ at the rightmost mismatch position
`k - 1 - lcsLen u v`, with `u[k - 1 - l] < v[k - 1 - l]`. -/
theorem getElem_lt_of_colexLt [LinearOrder α] {u v : List α} {k : ℕ}
    (hu : u.length = k) (hv : v.length = k) (hlt : colexLt u v) :
    have hl : lcsLen u v < k :=
      lcsLen_lt_of_ne hu hv (fun heq ↦ by simp only [colexLt, heq, lt_self_iff_false] at hlt)
    u[k - 1 - lcsLen u v]'(by omega) < v[k - 1 - lcsLen u v]'(by omega) := by
  have hne : u ≠ v := fun heq ↦ by simp only [colexLt, heq, lt_self_iff_false] at hlt
  have hl : lcsLen u v < k := lcsLen_lt_of_ne hu hv hne
  have hneq : u[k - 1 - lcsLen u v]'(by omega) ≠ v[k - 1 - lcsLen u v]'(by omega) := by
    intro heq
    have hle : lcsLen u v + 1 ≤ lcsLen u v := by
      rw [le_lcsLen_iff_getElem hu hv (by omega)]
      intro j hj
      by_cases hj' : j < lcsLen u v
      · exact (le_lcsLen_iff_getElem hu hv (by omega)).mp le_rfl j hj'
      · have hjeq : j = lcsLen u v := by omega
        subst hjeq
        exact heq
    omega
  rcases lt_or_gt_of_ne hneq with hlt_el | hgt_el
  · exact hlt_el
  · exfalso
    have hrev_lt : v.reverse < u.reverse := by
      have htake : v.reverse.take (lcsLen u v) = u.reverse.take (lcsLen u v) :=
        ((List.le_lcpLen_iff.mp (le_rfl : lcsLen u v ≤ List.lcpLen u.reverse v.reverse)).2.2).symm
      have hv_split : v.reverse = v.reverse.take (lcsLen u v) ++ v.reverse.drop (lcsLen u v) :=
        (List.take_append_drop _ _).symm
      have hu_split : u.reverse = u.reverse.take (lcsLen u v) ++ u.reverse.drop (lcsLen u v) :=
        (List.take_append_drop _ _).symm
      have hdrop_lt : v.reverse.drop (lcsLen u v) < u.reverse.drop (lcsLen u v) := by
        have hv_l : lcsLen u v < v.reverse.length := by rw [List.length_reverse, hv]; exact hl
        have hu_l : lcsLen u v < u.reverse.length := by rw [List.length_reverse, hu]; exact hl
        rw [List.drop_eq_getElem_cons hv_l, List.drop_eq_getElem_cons hu_l]
        apply List.Lex.rel
        simp only [List.getElem_reverse, hu, hv]
        exact hgt_el
      rw [hv_split, hu_split, htake]
      clear htake hv_split hu_split hgt_el hneq hne
      induction (u.reverse.take (lcsLen u v)) with
      | nil => simpa only [List.nil_append] using hdrop_lt
      | cons a t ih =>
        simp only [List.cons_append]
        exact List.Lex.cons ih
    exact lt_asymm hlt hrev_lt

end ColexLcs

/-! ### Section 2: $k$-spectrum, $k$-prefix set, $k$-source set, and extended $k$-spectrum -/

section SpectrumDefs

variable {α : Type*}

/-- Definition 1 (`main.tex:171-173`): the $k$-spectrum $S_k(T)$ of a string $T$ is the set of all
distinct substrings of length $k$ occurring in $T$. -/
def kSpectrum [DecidableEq α] (k : ℕ) (T : List α) : Finset (List α) :=
  (((List.range (T.length + 1 - k)).filter (fun i ↦ i + k ≤ T.length)).map
    (fun i ↦ (T.drop i).take k)).toFinset

/-- The $k$-spectrum $S_k(T_1, \dots, T_m)$ of a set of strings is the union of the individual
$k$-spectra (`main.tex:178`). -/
def kSpectrumMulti [DecidableEq α] (k : ℕ) (Ts : Finset (List α)) : Finset (List α) :=
  Ts.biUnion (kSpectrum k)

/-- Left-padded prefix $\$^{k-i} T[1..i]$ of length $k$ (for $i \le \min(k, |T|)$). -/
def padPrefix (k : ℕ) (T : List α) (i : ℕ) : List (WithBot α) :=
  List.replicate (k - i) (⊥ : WithBot α) ++ (T.take i).map (↑)

/-- Definition 2 (`def:prefix_set`, `main.tex:175-177`): the $k$-prefix set $P_k(T)$ of a string
$T$ is the set of left-padded prefixes $\{\$^{k-i} T[1..i] \mid i = 0, \dots, k - 1\}$ (capped at
$|T|$ when $|T| < k - 1$ so every padded prefix has length $k$). -/
def kPrefixSet [DecidableEq α] (k : ℕ) (T : List α) : Finset (List (WithBot α)) :=
  (Finset.range (min k (T.length + 1))).image (padPrefix k T)

/-- The $k$-prefix set $P_k(T_1, \dots, T_m)$ of a set of strings (`main.tex:178`). -/
def kPrefixSetMulti [DecidableEq α] (k : ℕ) (Ts : Finset (List α)) : Finset (List (WithBot α)) :=
  Ts.biUnion (kPrefixSet k)

/-- Definition 3 (`def:k_source_node`, `main.tex:180-183`): the $k$-source set $R_k(K)$ of a set
of $k$-mers $K$ consists of those $x \in K$ with no $y \in K$ satisfying
$y[2..k] = x[1..k-1]$. -/
def kSourceSet [DecidableEq α] (k : ℕ) (K : Finset (List α)) : Finset (List α) :=
  K.filter fun x ↦ ¬ ∃ y ∈ K, y.drop 1 = x.take (k - 1)

/-- Definition 4 (`def:extended_k_spectrum`, `main.tex:185-188`): the extended $k$-spectrum
$S'_k(T_1, \dots, T_m) = S_k(T_1, \dots, T_m) \cup P_k(R_k(S_k(T_1, \dots, T_m))) \cup \{\$^k\}$. -/
def extendedKSpectrum [DecidableEq α] (k : ℕ) (Ts : Finset (List α)) :
    Finset (List (WithBot α)) :=
  (kSpectrumMulti k Ts).image (List.map (↑)) ∪
    kPrefixSetMulti k (kSourceSet k (kSpectrumMulti k Ts)) ∪
    {List.replicate k (⊥ : WithBot α)}

theorem mem_kSpectrum_iff [DecidableEq α] {k : ℕ} {T w : List α} :
    w ∈ kSpectrum k T ↔ w.length = k ∧ w <:+: T := by
  simp only [kSpectrum, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨_, hik⟩, rfl⟩
    refine ⟨by simp only [List.length_take, List.length_drop]; omega, ?_⟩
    exact ⟨T.take i, T.drop (i + k), by
      have hd : (T.drop i).drop k = T.drop (i + k) := by rw [List.drop_drop, Nat.add_comm]
      rw [List.append_assoc, ← hd, List.take_append_drop, List.take_append_drop]⟩
  · rintro ⟨hw, s, t, hst⟩
    refine ⟨s.length, ⟨?_, ?_⟩, ?_⟩
    · have hlen : T.length = s.length + k + t.length := by
        rw [← hst, List.length_append, List.length_append, hw]
      omega
    · have hlen : T.length = s.length + k + t.length := by
        rw [← hst, List.length_append, List.length_append, hw]
      omega
    · rw [← hst, List.append_assoc, List.drop_left, List.take_left' hw]

theorem length_of_mem_kSpectrum [DecidableEq α] {k : ℕ} {T w : List α}
    (hw : w ∈ kSpectrum k T) : w.length = k :=
  (mem_kSpectrum_iff.mp hw).1

theorem mem_kSpectrumMulti_iff [DecidableEq α] {k : ℕ} {Ts : Finset (List α)} {w : List α} :
    w ∈ kSpectrumMulti k Ts ↔ ∃ T ∈ Ts, w.length = k ∧ w <:+: T := by
  simp only [kSpectrumMulti, Finset.mem_biUnion, mem_kSpectrum_iff]

theorem length_of_mem_kSpectrumMulti [DecidableEq α] {k : ℕ} {Ts : Finset (List α)} {w : List α}
    (hw : w ∈ kSpectrumMulti k Ts) : w.length = k :=
  let ⟨_, _, hlen, _⟩ := mem_kSpectrumMulti_iff.mp hw
  hlen

theorem length_padPrefix {k : ℕ} {T : List α} {i : ℕ} (hi : i ≤ k) (hT : i ≤ T.length) :
    (padPrefix k T i).length = k := by
  simp only [padPrefix, List.length_append, List.length_replicate, List.length_map,
    List.length_take]
  omega

theorem padPrefix_eq_replicate_append (k : ℕ) (T : List α) (i : ℕ) :
    padPrefix k T i = List.replicate (k - i) (⊥ : WithBot α) ++ (T.take i).map (↑) := by
  rfl

theorem mem_kPrefixSet_iff [DecidableEq α] {k : ℕ} {T : List α} {x : List (WithBot α)} :
    x ∈ kPrefixSet k T ↔ ∃ i < k, i ≤ T.length ∧ padPrefix k T i = x := by
  simp only [kPrefixSet, Finset.mem_image, Finset.mem_range, lt_min_iff]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    exact ⟨i, hi1, by omega, rfl⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact ⟨i, ⟨hi1, by omega⟩, rfl⟩

theorem mem_kPrefixSet_of_length_eq [DecidableEq α] {k : ℕ} {T : List α} (hT : T.length = k)
    {x : List (WithBot α)} :
    x ∈ kPrefixSet k T ↔ ∃ i < k, padPrefix k T i = x := by
  rw [mem_kPrefixSet_iff]
  exact ⟨fun ⟨i, hi, _, hx⟩ ↦ ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, by omega, hx⟩⟩

theorem length_of_mem_kPrefixSet [DecidableEq α] {k : ℕ} {T : List α} {x : List (WithBot α)}
    (hx : x ∈ kPrefixSet k T) : x.length = k := by
  rcases mem_kPrefixSet_iff.mp hx with ⟨i, hi1, hi2, rfl⟩
  exact length_padPrefix (by omega) hi2

theorem mem_kSourceSet_iff [DecidableEq α] {k : ℕ} {K : Finset (List α)} {x : List α} :
    x ∈ kSourceSet k K ↔ x ∈ K ∧ ¬ ∃ y ∈ K, y.drop 1 = x.take (k - 1) := by
  simp only [kSourceSet, Finset.mem_filter]

theorem mem_kPrefixSetMulti_iff [DecidableEq α] {k : ℕ} {Ts : Finset (List α)}
    {x : List (WithBot α)} :
    x ∈ kPrefixSetMulti k Ts ↔ ∃ T ∈ Ts, x ∈ kPrefixSet k T := by
  simp only [kPrefixSetMulti, Finset.mem_biUnion]

theorem mem_extendedKSpectrum_iff [DecidableEq α] {k : ℕ} {Ts : Finset (List α)}
    {x : List (WithBot α)} :
    x ∈ extendedKSpectrum k Ts ↔
      (∃ w ∈ kSpectrumMulti k Ts, w.map (↑) = x) ∨
      x ∈ kPrefixSetMulti k (kSourceSet k (kSpectrumMulti k Ts)) ∨
      x = List.replicate k (⊥ : WithBot α) := by
  simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, or_assoc]

theorem replicate_bot_mem_extendedKSpectrum [DecidableEq α] (k : ℕ) (Ts : Finset (List α)) :
    List.replicate k (⊥ : WithBot α) ∈ extendedKSpectrum k Ts := by
  simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_singleton, or_true]

theorem card_extendedKSpectrum_pos [DecidableEq α] (k : ℕ) (Ts : Finset (List α)) :
    0 < (extendedKSpectrum k Ts).card :=
  Finset.card_pos.mpr ⟨List.replicate k ⊥, replicate_bot_mem_extendedKSpectrum k Ts⟩

theorem length_of_mem_extendedKSpectrum [DecidableEq α] {k : ℕ} {Ts : Finset (List α)}
    {x : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts) : x.length = k := by
  simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
    kPrefixSetMulti, Finset.mem_biUnion] at hx
  rcases hx with (⟨w, hw, rfl⟩ | ⟨T, _, hxT⟩) | rfl
  · rw [List.length_map, length_of_mem_kSpectrumMulti hw]
  · exact length_of_mem_kPrefixSet hxT
  · exact List.length_replicate

/-- Every element of `extendedKSpectrum k Ts` has the form `⊥^p ++ w.map (↑)` for some `p ≤ k` and
`w : List α` of length `k - p`. -/
theorem bot_prefix_of_mem_extendedKSpectrum [DecidableEq α] {k : ℕ} {Ts : Finset (List α)}
    {x : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts) :
    ∃ p ≤ k, ∃ w : List α, w.length = k - p ∧
      x = List.replicate p (⊥ : WithBot α) ++ w.map (↑) := by
  simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
    kPrefixSetMulti, Finset.mem_biUnion] at hx
  rcases hx with (⟨w, hw, rfl⟩ | ⟨T, _, hxT⟩) | rfl
  · exact ⟨0, Nat.zero_le k, w, by simp only [Nat.sub_zero, length_of_mem_kSpectrumMulti hw], rfl⟩
  · rcases mem_kPrefixSet_iff.mp hxT with ⟨i, hik, hiT, rfl⟩
    refine ⟨k - i, Nat.sub_le k i, T.take i, ?_, rfl⟩
    simp only [List.length_take]
    omega
  · exact ⟨k, le_rfl, [], by simp only [List.length_nil, Nat.sub_self], by
      simp only [List.map_nil, List.append_nil]⟩

/-- If `x ∈ extendedKSpectrum k Ts` has `⊥` at position `j`, then every earlier position `i ≤ j`
also holds `⊥`. -/
theorem getElem_eq_bot_of_le [DecidableEq α] {k : ℕ} {Ts : Finset (List α)}
    {x : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts) {i j : ℕ}
    (hij : i ≤ j) (hj : j < x.length) (hbot : x[j] = ⊥) :
    x[i]'(by omega) = ⊥ := by
  rcases bot_prefix_of_mem_extendedKSpectrum hx with ⟨p, _, w, _, rfl⟩
  by_cases hjp : j < p
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; omega)]
    simp only [List.getElem_replicate]
  · exfalso
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)] at hbot
    simp only [List.getElem_map] at hbot
    exact WithBot.coe_ne_bot hbot

/-- The all-`$` string `⊥^k` is the unique element of `extendedKSpectrum k Ts` whose last character
is `⊥` (for `0 < k`). -/
theorem eq_replicate_bot_of_getLast_eq_bot [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {Ts : Finset (List α)} {x : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts)
    (hlast : x[k - 1]'(by rw [length_of_mem_extendedKSpectrum hx]; omega) = ⊥) :
    x = List.replicate k (⊥ : WithBot α) := by
  have hlen := length_of_mem_extendedKSpectrum hx
  apply List.ext_getElem (by rw [hlen, List.length_replicate])
  intro i hi _
  rw [List.getElem_replicate]
  exact getElem_eq_bot_of_le hx (by omega) (by omega) hlast

/-- Every `x ∈ extendedKSpectrum k Ts` distinct from `⊥^k` ends in a non-`$` character `c : α`. -/
theorem exists_last_coe_of_ne_replicate_bot [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {Ts : Finset (List α)} {x : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts)
    (hne : x ≠ List.replicate k (⊥ : WithBot α)) :
    ∃ c : α, x = x.take (k - 1) ++ [(c : WithBot α)] := by
  have hlen := length_of_mem_extendedKSpectrum hx
  have hnotbot : x[k - 1]'(by omega) ≠ ⊥ := fun hbot ↦
    hne (eq_replicate_bot_of_getLast_eq_bot hk hx hbot)
  rcases WithBot.ne_bot_iff_exists.mp hnotbot with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hsplit : x = x.take (k - 1) ++ x.drop (k - 1) := (List.take_append_drop _ _).symm
  have hdrop : x.drop (k - 1) = [(c : WithBot α)] := by
    rw [List.drop_eq_getElem_cons (by omega), hc]
    have hnil : x.drop (k - 1 + 1) = [] := by
      rw [List.drop_eq_nil_iff]
      omega
    rw [hnil]
  rw [← hdrop]
  exact hsplit

/-- Predecessor property of the extended $k$-spectrum (`main.tex:184-194`): for `0 < k`, every
$k$-mer `x ∈ S'_k \ {$^k}` has a predecessor `y ∈ S'_k` satisfying `y.drop 1 = x.take (k - 1)`. -/
theorem exists_predecessor_of_mem_extendedKSpectrum [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {Ts : Finset (List α)} {x : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts)
    (hne : x ≠ List.replicate k (⊥ : WithBot α)) :
    ∃ y ∈ extendedKSpectrum k Ts, y.drop 1 = x.take (k - 1) := by
  simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
    kPrefixSetMulti, Finset.mem_biUnion] at hx
  rcases hx with (⟨w, hw, rfl⟩ | ⟨T, hT, hxT⟩) | rfl
  · by_cases hsrc : ∃ y ∈ kSpectrumMulti k Ts, y.drop 1 = w.take (k - 1)
    · rcases hsrc with ⟨y, hy, hyd⟩
      refine ⟨y.map (↑), ?_, ?_⟩
      · simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
      · rw [← List.map_drop, ← List.map_take, hyd]
    · have hw_src : w ∈ kSourceSet k (kSpectrumMulti k Ts) :=
        mem_kSourceSet_iff.mpr ⟨hw, hsrc⟩
      have hw_len : w.length = k := length_of_mem_kSpectrumMulti hw
      refine ⟨padPrefix k w (k - 1), ?_, ?_⟩
      · simp only [extendedKSpectrum, Finset.mem_union, kPrefixSetMulti, Finset.mem_biUnion]
        exact Or.inl (Or.inr ⟨w, hw_src,
          mem_kPrefixSet_iff.mpr ⟨k - 1, by omega, by omega, rfl⟩⟩)
      · simp only [padPrefix, show k - (k - 1) = 1 by omega, List.replicate_one,
          List.singleton_append, List.drop_succ_cons, List.drop_zero, List.map_take]
  · rcases mem_kPrefixSet_iff.mp hxT with ⟨i, hik, hiT, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      exfalso
      apply hne
      simp only [padPrefix, Nat.sub_zero, List.take_zero, List.map_nil, List.append_nil]
    · refine ⟨padPrefix k T (i - 1), ?_, ?_⟩
      · simp only [extendedKSpectrum, Finset.mem_union, kPrefixSetMulti, Finset.mem_biUnion]
        exact Or.inl (Or.inr ⟨T, hT,
          mem_kPrefixSet_iff.mpr ⟨i - 1, by omega, by omega, rfl⟩⟩)
      · have hsub : k - (i - 1) = (k - i) + 1 := by omega
        simp only [padPrefix, hsub, List.replicate_succ, List.cons_append, List.drop_succ_cons,
          List.drop_zero]
        rw [List.take_append]
        have hrep : (List.replicate (k - i) (⊥ : WithBot α)).take (k - 1) =
            List.replicate (k - i) (⊥ : WithBot α) := by
          rw [List.take_of_length_le (by simp only [List.length_replicate]; omega)]
        rw [hrep, List.length_replicate, show k - 1 - (k - i) = i - 1 by omega, ← List.map_take,
          List.take_take, Nat.min_eq_left (by omega)]
  · exact absurd rfl hne

/-- Whenever the $k$-source set is nonempty, `extendedKSpectrum k Ts` has cardinality strictly
greater than `k` (all `k` padded prefixes plus the source $k$-mer itself). -/
theorem lt_card_extendedKSpectrum_of_source_nonempty [DecidableEq α] {k : ℕ}
    {Ts : Finset (List α)} (hsrc : (kSourceSet k (kSpectrumMulti k Ts)).Nonempty) :
    k < (extendedKSpectrum k Ts).card := by
  rcases hsrc with ⟨w, hw⟩
  have hw_spec : w ∈ kSpectrumMulti k Ts := (mem_kSourceSet_iff.mp hw).1
  have hw_len : w.length = k := length_of_mem_kSpectrumMulti hw_spec
  have hsub : insert (w.map (↑)) (kPrefixSet k w) ⊆ extendedKSpectrum k Ts := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    simp only [extendedKSpectrum, Finset.mem_union, Finset.mem_image, kPrefixSetMulti,
      Finset.mem_biUnion]
    rcases hx with rfl | hxp
    · exact Or.inl (Or.inl ⟨w, hw_spec, rfl⟩)
    · exact Or.inl (Or.inr ⟨w, hw, hxp⟩)
  have hnotmem : w.map ((↑) : α → WithBot α) ∉ kPrefixSet k w := by
    intro hm
    rcases mem_kPrefixSet_iff.mp hm with ⟨i, hik, _, heq⟩
    have h0 := congrArg (fun l : List (WithBot α) ↦ l[0]?) heq
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    have hleft : (padPrefix k w i)[0]? = some ⊥ := by
      rw [padPrefix, hm, List.replicate_succ, List.cons_append, List.getElem?_cons_zero]
    have hright : (w.map ((↑) : α → WithBot α))[0]? = (w[0]?).map (↑) := by
      simp only [List.getElem?_map]
    rw [hleft, hright] at h0
    have hw0 : 0 < w.length := by omega
    rw [List.getElem?_eq_getElem hw0] at h0
    simp only [Option.map_some, Option.some.injEq] at h0
    exact WithBot.bot_ne_coe h0
  have hcard_pref : (kPrefixSet k w).card = k := by
    rw [kPrefixSet, Finset.card_image_of_injOn, Finset.card_range, hw_len,
      Nat.min_eq_left (by omega)]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hcnt : (padPrefix k w i).count (⊥ : WithBot α) = (padPrefix k w j).count (⊥ : WithBot α) :=
      congrArg (List.count ⊥) hij
    have hci : (padPrefix k w i).count (⊥ : WithBot α) = k - i := by
      simp only [padPrefix, List.count_append, List.count_replicate_self]
      have h0 : ((w.take i).map ((↑) : α → WithBot α)).count ⊥ = 0 :=
        List.count_eq_zero.mpr fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨a, _, ha⟩
          exact WithBot.coe_ne_bot ha
      omega
    have hcj : (padPrefix k w j).count (⊥ : WithBot α) = k - j := by
      simp only [padPrefix, List.count_append, List.count_replicate_self]
      have h0 : ((w.take j).map ((↑) : α → WithBot α)).count ⊥ = 0 :=
        List.count_eq_zero.mpr fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨a, _, ha⟩
          exact WithBot.coe_ne_bot ha
      omega
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, hcard_pref] at hcard
  omega

/-- Two distinct elements of `extendedKSpectrum k Ts` cannot share a suffix containing `⊥`. -/
theorem no_bot_in_common_suffix [DecidableEq α] {k : ℕ} {Ts : Finset (List α)}
    {x y : List (WithBot α)} (hx : x ∈ extendedKSpectrum k Ts) (hy : y ∈ extendedKSpectrum k Ts)
    (hne : x ≠ y) {j : ℕ} (hj : j < lcsLen x y) :
    x[k - 1 - j]'(by
      have := length_of_mem_extendedKSpectrum hx
      have := lcsLen_le_length_left x y
      omega) ≠ ⊥ := by
  have hxlen := length_of_mem_extendedKSpectrum hx
  have hylen := length_of_mem_extendedKSpectrum hy
  have hlt := lcsLen_lt_of_ne hxlen hylen hne
  intro hbot
  apply hne
  apply List.ext_getElem (by omega)
  intro i hi _
  by_cases hile : i ≤ k - 1 - j
  · have hybot : y[k - 1 - j]'(by omega) = ⊥ := by
      have heq := (le_lcsLen_iff_getElem hxlen hylen (by omega)).mp le_rfl j hj
      rw [← heq, hbot]
    rw [getElem_eq_bot_of_le hx hile (by omega) hbot,
      getElem_eq_bot_of_le hy hile (by omega) hybot]
  · have hj' : k - 1 - i < lcsLen x y := by omega
    have heq := (le_lcsLen_iff_getElem hxlen hylen (by omega)).mp le_rfl (k - 1 - i) hj'
    have hidx : k - 1 - (k - 1 - i) = i := by omega
    simpa only [hidx] using heq

end SpectrumDefs

/-! ### Colexicographically sorted spectrum, SBWT, Plain Matrix SBWT, and LCS array -/

section SBWTDefs

variable {α : Type*} [LinearOrder α]

/-- The extended $k$-spectrum sorted in strictly increasing colexicographical order. -/
def sortedSpectrum (k : ℕ) (Ts : Finset (List α)) : List (List (WithBot α)) :=
  (((extendedKSpectrum k Ts).image List.reverse).sort (· ≤ ·)).map List.reverse

/-- Number of $k$-mers $n = |S'_k(T_1, \dots, T_m)|$ in the extended $k$-spectrum / SBWT. -/
def sbwtSize (k : ℕ) (Ts : Finset (List α)) : ℕ :=
  (extendedKSpectrum k Ts).card

theorem sbwtSize_eq_card (k : ℕ) (Ts : Finset (List α)) :
    sbwtSize k Ts = (extendedKSpectrum k Ts).card := by
  rfl

theorem sbwtSize_pos (k : ℕ) (Ts : Finset (List α)) : 0 < sbwtSize k Ts :=
  card_extendedKSpectrum_pos k Ts

theorem length_sortedSpectrum (k : ℕ) (Ts : Finset (List α)) :
    (sortedSpectrum k Ts).length = sbwtSize k Ts := by
  simp only [sortedSpectrum, sbwtSize, List.length_map, Finset.length_sort,
    Finset.card_image_of_injective _ List.reverse_injective]

theorem mem_sortedSpectrum_iff {k : ℕ} {Ts : Finset (List α)} {x : List (WithBot α)} :
    x ∈ sortedSpectrum k Ts ↔ x ∈ extendedKSpectrum k Ts := by
  simp only [sortedSpectrum, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [List.reverse_reverse] using hy
  · intro hx
    exact ⟨x.reverse, ⟨x, hx, rfl⟩, List.reverse_reverse x⟩

theorem pairwise_colexLt_sortedSpectrum (k : ℕ) (Ts : Finset (List α)) :
    (sortedSpectrum k Ts).Pairwise colexLt := by
  rw [sortedSpectrum, List.pairwise_map]
  have hsort := ((extendedKSpectrum k Ts).image List.reverse).pairwise_sort (· ≤ ·)
  have hnd : ((extendedKSpectrum k Ts).image List.reverse |>.sort (· ≤ ·)).Pairwise (· ≠ ·) :=
    ((extendedKSpectrum k Ts).image List.reverse).sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hsort hnd ⊢
  intro i j hi hj hij
  have hle := hsort i j hi hj hij
  have hne := hnd i j hi hj hij
  simpa only [colexLt, List.reverse_reverse] using lt_of_le_of_ne hle hne

/-- Uniqueness characterization of `sortedSpectrum`: any strictly colex-increasing list with the
same membership as `extendedKSpectrum k Ts` equals `sortedSpectrum k Ts`. -/
theorem sortedSpectrum_eq_of_pairwise_colexLt {k : ℕ} {Ts : Finset (List α)}
    {L : List (List (WithBot α))} (hpair : L.Pairwise colexLt)
    (hmem : ∀ x, x ∈ L ↔ x ∈ extendedKSpectrum k Ts) :
    sortedSpectrum k Ts = L := by
  have hpair_s := pairwise_colexLt_sortedSpectrum k Ts
  have hnd_s : (sortedSpectrum k Ts).Nodup :=
    hpair_s.imp fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
  have hnd_L : L.Nodup :=
    hpair.imp fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
  have hperm : (sortedSpectrum k Ts).Perm L :=
    (List.perm_ext_iff_of_nodup hnd_s hnd_L).mpr fun x ↦ by
      rw [mem_sortedSpectrum_iff, hmem]
  have hrev_eq : (sortedSpectrum k Ts).map List.reverse = L.map List.reverse := by
    apply List.Perm.eq_of_pairwise (le := (· < ·))
    · intro _ _ _ _ h1 h2; exact absurd h2 (lt_asymm h1)
    · rw [List.pairwise_map]; exact hpair_s
    · rw [List.pairwise_map]; exact hpair
    · exact hperm.map List.reverse
  exact (List.map_injective_iff.mpr List.reverse_injective) hrev_eq

/-- The $i$-th $k$-mer (0-indexed) in colexicographic order of $S'_k(T_1, \dots, T_m)$. -/
def sortedKmer (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) : List (WithBot α) :=
  (sortedSpectrum k Ts)[i.val]'(by rw [length_sortedSpectrum]; exact i.isLt)

theorem getElem_sortedSpectrum (k : ℕ) (Ts : Finset (List α)) {i : ℕ} (hi : i < sbwtSize k Ts) :
    (sortedSpectrum k Ts)[i]'(by rw [length_sortedSpectrum]; exact hi) =
      sortedKmer k Ts ⟨i, hi⟩ := by
  rfl

theorem sortedKmer_mem (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) :
    sortedKmer k Ts i ∈ extendedKSpectrum k Ts :=
  mem_sortedSpectrum_iff.mp (List.getElem_mem _)

theorem length_sortedKmer (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) :
    (sortedKmer k Ts i).length = k :=
  length_of_mem_extendedKSpectrum (sortedKmer_mem k Ts i)

theorem sortedKmer_strictMono {k : ℕ} {Ts : Finset (List α)} {i j : Fin (sbwtSize k Ts)}
    (hij : i < j) : colexLt (sortedKmer k Ts i) (sortedKmer k Ts j) :=
  (List.pairwise_iff_getElem.mp (pairwise_colexLt_sortedSpectrum k Ts))
    i.val j.val (by rw [length_sortedSpectrum]; exact i.isLt)
    (by rw [length_sortedSpectrum]; exact j.isLt) hij

theorem sortedKmer_mono {k : ℕ} {Ts : Finset (List α)} {i j : Fin (sbwtSize k Ts)}
    (hij : i ≤ j) : colexLe (sortedKmer k Ts i) (sortedKmer k Ts j) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (sortedKmer_strictMono hlt)

theorem sortedKmer_injective (k : ℕ) (Ts : Finset (List α)) :
    Function.Injective (sortedKmer k Ts) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h := sortedKmer_strictMono hlt
    rw [hij] at h
    exact absurd h (lt_irrefl _)
  · exact heq
  · have h := sortedKmer_strictMono hgt
    rw [hij] at h
    exact absurd h (lt_irrefl _)

theorem sortedKmer_lt_iff {k : ℕ} {Ts : Finset (List α)} {i j : Fin (sbwtSize k Ts)} :
    i < j ↔ colexLt (sortedKmer k Ts i) (sortedKmer k Ts j) := by
  constructor
  · exact sortedKmer_strictMono
  · intro hlt
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (sortedKmer_strictMono h)) (lt_irrefl _)

theorem sortedKmer_le_iff {k : ℕ} {Ts : Finset (List α)} {i j : Fin (sbwtSize k Ts)} :
    i ≤ j ↔ colexLe (sortedKmer k Ts i) (sortedKmer k Ts j) := by
  constructor
  · exact sortedKmer_mono
  · intro hle
    by_contra h
    push Not at h
    exact not_lt_of_ge hle (sortedKmer_strictMono h)

theorem exists_sortedKmer_eq {k : ℕ} {Ts : Finset (List α)} {x : List (WithBot α)}
    (hx : x ∈ extendedKSpectrum k Ts) :
    ∃ i : Fin (sbwtSize k Ts), sortedKmer k Ts i = x := by
  have hm : x ∈ sortedSpectrum k Ts := mem_sortedSpectrum_iff.mpr hx
  rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
  exact ⟨⟨i, by rwa [length_sortedSpectrum] at hi⟩, rfl⟩

/-- `⊥^k` is colexicographically at most every length-`k` list over `WithBot α`. -/
theorem colexLe_replicate_bot {k : ℕ} {x : List (WithBot α)} (hx : x.length = k) :
    colexLe (List.replicate k (⊥ : WithBot α)) x := by
  change (List.replicate k (⊥ : WithBot α)).reverse ≤ x.reverse
  rw [List.reverse_replicate]
  have hrev : x.reverse.length = k := by rw [List.length_reverse, hx]
  generalize x.reverse = y at hrev
  clear hx x
  induction k generalizing y with
  | zero =>
    cases y with
    | nil => exact le_rfl
    | cons _ _ => simp only [List.length_cons] at hrev; omega
  | succ k ih =>
    cases y with
    | nil => simp only [List.length_nil] at hrev; omega
    | cons a t =>
      rw [List.replicate_succ, List.cons_le_cons_iff']
      by_cases ha : a = ⊥
      · right
        exact ⟨ha.symm, ih t (by simp only [List.length_cons] at hrev; omega)⟩
      · left
        exact bot_lt_iff_ne_bot.mpr ha

/-- The colexicographically first element (`i = 0`) of `sortedSpectrum k Ts` is `⊥^k`. -/
theorem sortedKmer_zero (k : ℕ) (Ts : Finset (List α)) :
    sortedKmer k Ts ⟨0, sbwtSize_pos k Ts⟩ = List.replicate k (⊥ : WithBot α) := by
  obtain ⟨j, hj⟩ := exists_sortedKmer_eq (replicate_bot_mem_extendedKSpectrum k Ts)
  have hle : colexLe (sortedKmer k Ts j) (sortedKmer k Ts ⟨0, sbwtSize_pos k Ts⟩) := by
    rw [hj]
    exact colexLe_replicate_bot (length_sortedKmer k Ts _)
  have hj0 : j ≤ ⟨0, sbwtSize_pos k Ts⟩ := sortedKmer_le_iff.mpr hle
  have hjeq : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
  rwa [hjeq] at hj

/-- For `0 < k` and `0 < i`, `sortedKmer k Ts i` is distinct from `⊥^k` and hence ends in a
non-`$` symbol `c : α`. -/
theorem exists_last_coe_sortedKmer_of_pos {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {i : Fin (sbwtSize k Ts)} (hi : 0 < i.val) :
    ∃ c : α, sortedKmer k Ts i = (sortedKmer k Ts i).take (k - 1) ++ [(c : WithBot α)] := by
  apply exists_last_coe_of_ne_replicate_bot hk (sortedKmer_mem k Ts i)
  intro heq
  have hinj := sortedKmer_injective k Ts (heq.trans (sortedKmer_zero k Ts).symm)
  have : i.val = 0 := congrArg Fin.val hinj
  omega

/-- Definition 5 (`main.tex:192-194`): the $i$-th subset $X_i \subseteq \Sigma$ of the Spectral
Burrows-Wheeler Transform (SBWT). It is empty if $i > 0$ and $x_{i-1}[2..k] = x_i[2..k]$;
otherwise it contains all $c \in \Sigma$ such that $x_i[2..k] c \in S'_k$. -/
def sbwtSubset [Fintype α] (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) : Finset α :=
  if _ : 0 < i.val ∧
      (sortedKmer k Ts ⟨i.val - 1, by omega⟩).drop 1 = (sortedKmer k Ts i).drop 1 then
    ∅
  else
    Finset.univ.filter fun c : α ↦
      (sortedKmer k Ts i).drop 1 ++ [(c : WithBot α)] ∈ extendedKSpectrum k Ts

/-- The full SBWT sequence $X_1, \dots, X_n$ (0-indexed as a list of length $n$). -/
def sbwtSequence [Fintype α] (k : ℕ) (Ts : Finset (List α)) : List (Finset α) :=
  List.ofFn (sbwtSubset k Ts)

theorem mem_sbwtSubset_local_iff [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {i : Fin (sbwtSize k Ts)} {c : α} :
    c ∈ sbwtSubset k Ts i ↔
      ¬ (0 < i.val ∧
          (sortedKmer k Ts ⟨i.val - 1, by omega⟩).drop 1 = (sortedKmer k Ts i).drop 1) ∧
      (sortedKmer k Ts i).drop 1 ++ [(c : WithBot α)] ∈ extendedKSpectrum k Ts := by
  unfold sbwtSubset
  split_ifs with h
  · exact ⟨fun hm ↦ absurd hm (Finset.notMem_empty _), fun ⟨hn, _⟩ ↦ absurd h hn⟩
  · exact ⟨fun hm ↦ ⟨h, (Finset.mem_filter.mp hm).2⟩,
      fun ⟨_, hm⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩

theorem length_sbwtSequence [Fintype α] (k : ℕ) (Ts : Finset (List α)) :
    (sbwtSequence k Ts).length = sbwtSize k Ts := by
  simp only [sbwtSequence, List.length_ofFn]

theorem getElem_sbwtSequence [Fintype α] (k : ℕ) (Ts : Finset (List α))
    {i : ℕ} (hi : i < sbwtSize k Ts) :
    (sbwtSequence k Ts)[i]'(by rw [length_sbwtSequence]; exact hi) = sbwtSubset k Ts ⟨i, hi⟩ := by
  simp only [sbwtSequence, List.getElem_ofFn]

/-- Definition 6 (`def:PlainMatrix`, `main.tex:242-245`): the plain binary matrix representation
$M \in \{0, 1\}^{\sigma \times n}$ of the SBWT, with $M[c, j] = \text{true} \iff c \in X_j$. -/
def plainMatrixSBWT [Fintype α] (k : ℕ) (Ts : Finset (List α)) :
    Matrix α (Fin (sbwtSize k Ts)) Bool :=
  Matrix.of fun c i ↦ decide (c ∈ sbwtSubset k Ts i)

theorem plainMatrixSBWT_apply [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α)
    (i : Fin (sbwtSize k Ts)) :
    plainMatrixSBWT k Ts c i = decide (c ∈ sbwtSubset k Ts i) := by
  simp only [plainMatrixSBWT, Matrix.of_apply]

theorem plainMatrixSBWT_eq_true_iff [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α)
    (i : Fin (sbwtSize k Ts)) :
    plainMatrixSBWT k Ts c i = true ↔ c ∈ sbwtSubset k Ts i := by
  simp only [plainMatrixSBWT_apply, decide_eq_true_eq]

/-- Definition 7 (`def:LCS-array`, `main.tex:248-251`): entry `i` of the LCS array (`LCS[0] = 0`,
and `LCS[i] = lcsLen x_{i-1} x_i` for `i > 0`). -/
def lcsVal (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) : ℕ :=
  if _ : 0 < i.val then
    lcsLen (sortedKmer k Ts ⟨i.val - 1, by omega⟩) (sortedKmer k Ts i)
  else
    0

/-- Definition 7 (`def:LCS-array`, `main.tex:248-251`): the Longest Common Suffix (LCS) array of
length $n = |S'_k(T_1, \dots, T_m)|$. -/
def lcsArray (k : ℕ) (Ts : Finset (List α)) : List ℕ :=
  List.ofFn (lcsVal k Ts)

theorem length_lcsArray (k : ℕ) (Ts : Finset (List α)) :
    (lcsArray k Ts).length = sbwtSize k Ts := by
  simp only [lcsArray, List.length_ofFn]

theorem lcsVal_zero (k : ℕ) (Ts : Finset (List α)) :
    lcsVal k Ts ⟨0, sbwtSize_pos k Ts⟩ = 0 := by
  simp only [lcsVal, lt_self_iff_false, ↓reduceDIte]

theorem lcsVal_of_pos (k : ℕ) (Ts : Finset (List α)) {i : Fin (sbwtSize k Ts)} (hi : 0 < i.val) :
    lcsVal k Ts i = lcsLen (sortedKmer k Ts ⟨i.val - 1, by omega⟩) (sortedKmer k Ts i) := by
  simp only [lcsVal, hi, ↓reduceDIte]

theorem getElem_lcsArray (k : ℕ) (Ts : Finset (List α)) {i : ℕ} (hi : i < sbwtSize k Ts) :
    (lcsArray k Ts)[i]'(by rw [length_lcsArray]; exact hi) = lcsVal k Ts ⟨i, hi⟩ := by
  simp only [lcsArray, List.getElem_ofFn]

theorem lcsVal_lt_k {k : ℕ} {Ts : Finset (List α)} (hk : 0 < k) (i : Fin (sbwtSize k Ts)) :
    lcsVal k Ts i < k := by
  by_cases hi : 0 < i.val
  · rw [lcsVal_of_pos k Ts hi]
    apply lcsLen_lt_of_ne (length_sortedKmer k Ts _) (length_sortedKmer k Ts _)
    intro heq
    have hinj := sortedKmer_injective k Ts heq
    have : i.val - 1 = i.val := congrArg Fin.val hinj
    omega
  · have hi0 : i = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
    rw [hi0, lcsVal_zero]
    exact hk

/-- Footnote 1 (`main.tex:148`): the LCS array of the colexicographically ordered extended
$k$-spectrum coincides entrywise with the LCP array (`List.lcpLen`) of the lexicographically
ordered reversed extended $k$-spectrum. -/
theorem lcsArray_eq_lcpArray_rev (k : ℕ) (Ts : Finset (List α)) :
    let revSorted := ((extendedKSpectrum k Ts).image List.reverse).sort (· ≤ ·)
    ∀ (i : ℕ) (hi : i < sbwtSize k Ts),
      (lcsArray k Ts)[i]'(by rw [length_lcsArray]; exact hi) =
        if h : 0 < i then
          List.lcpLen
            (revSorted[i - 1]'(by
              simp only [revSorted, Finset.length_sort,
                Finset.card_image_of_injective _ List.reverse_injective]
              exact Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) hi))
            (revSorted[i]'(by
              simp only [revSorted, Finset.length_sort,
                Finset.card_image_of_injective _ List.reverse_injective]
              exact hi))
        else 0 := by
  intro revSorted i hi
  rw [getElem_lcsArray k Ts hi]
  by_cases h : 0 < i
  · simp only [h, ↓reduceDIte, lcsVal_of_pos k Ts (i := ⟨i, hi⟩) h, lcsLen, sortedKmer,
      sortedSpectrum, List.getElem_map, List.reverse_reverse, revSorted]
  · simp only [h, ↓reduceDIte, lcsVal]

end SBWTDefs

end Papers.arxiv_2306_04850
