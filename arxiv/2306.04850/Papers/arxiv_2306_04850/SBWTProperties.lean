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

public import Papers.arxiv_2306_04850.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Fundamental SBWT Bijection, Rank Formula, and Right Extensions

This module establishes the structural properties of the Spectral Burrows-Wheeler Transform
(SBWT) underlying Sections 3–5 of Alanko, Biagi, and Puglisi (`arXiv:2306.04850`).

## Main definitions

* `sbwtStep`: right-shifting a $k$-mer in `sortedSpectrum` and appending a character `c : α`.
* `sbwtRank`, `sbwtCount`, `cArray`: rank queries, total occurrences, and the cumulative $C$
  array over the SBWT subsets (`main.tex:381`).
* `IsColexInterval`: predicate characterizing the colexicographic interval $[\ell, r]_\alpha$
  of a suffix string $\alpha$ (`main.tex:381`).
* `enumerateRight`, `extendRight`: the `EnumerateRight` and `ExtendRight` SBWT operations
  (`main.tex:381`).

## Main results

* `existsUnique_sbwt_pred`: every non-`⊥^k` element of $S'_k$ has a unique incoming SBWT edge.
* `sbwtStep_strictMono`: for fixed $c \in \Sigma$, SBWT edges labeled $c$ preserve colex order.
* `sbwt_rank_target`: the LF / right-extension formula mapping $(i, c)$ with $c \in X_i$ to
  exact 0-indexed colex rank $1 + C[c] + \mathrm{rank}_c(i)$ (1-indexed: $2 + C[c] +
  \mathrm{rank}_c(i - 1)$).
* `sum_sbwtSubset_card`: $\sum_i |X_i| = n - 1$ for $k > 0$.
* `mem_enumerateRight_iff` and `isColexInterval_extendRight`: exact correctness of
  `EnumerateRight` and `ExtendRight` on every colexicographic interval $[\ell, r]_\alpha$ with
  $|\alpha| < k$ (`main.tex:381`).
-/

public section

namespace Papers.arxiv_2306_04850

section SBWTBijection

variable {α : Type*} [LinearOrder α]

/-- Right-shift `sortedKmer k Ts i` by dropping its first character and appending `c : α`. -/
def sbwtStep (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) (c : α) :
    List (WithBot α) :=
  (sortedKmer k Ts i).drop 1 ++ [(c : WithBot α)]

theorem length_sbwtStep {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts))
    (c : α) : (sbwtStep k Ts i c).length = k := by
  simp only [sbwtStep, List.length_append, List.length_drop, length_sortedKmer,
    List.length_singleton]
  omega

theorem getLast?_sbwtStep (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) (c : α) :
    (sbwtStep k Ts i c).getLast? = some (c : WithBot α) := by
  simp only [sbwtStep, List.getLast?_concat]

theorem getElem_sbwtStep_last {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (i : Fin (sbwtSize k Ts)) (c : α) :
    (sbwtStep k Ts i c)[k - 1]'(by rw [length_sbwtStep hk]; omega) = (c : WithBot α) := by
  have hlen_d : ((sortedKmer k Ts i).drop 1).length = k - 1 := by
    simp only [List.length_drop, length_sortedKmer]
  simp only [sbwtStep]
  rw [List.getElem_append_right (by omega)]
  simp only [hlen_d, Nat.sub_self, List.getElem_singleton]

theorem getElem_sbwtStep_of_lt {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (i : Fin (sbwtSize k Ts)) (c : α) {m : ℕ} (hm : m < k - 1) :
    (sbwtStep k Ts i c)[m]'(by rw [length_sbwtStep hk]; omega) =
      (sortedKmer k Ts i)[m + 1]'(by rw [length_sortedKmer]; omega) := by
  have hlen_d : ((sortedKmer k Ts i).drop 1).length = k - 1 := by
    simp only [List.length_drop, length_sortedKmer]
  simp only [sbwtStep]
  rw [List.getElem_append_left (by omega), List.getElem_drop]
  congr 1
  omega

/-- Stepping two $k$-mers right by the same character `c` increases their `lcsLen` by at most
`1`. -/
theorem lcsLen_sbwtStep_le {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (i j : Fin (sbwtSize k Ts)) (c : α) :
    lcsLen (sbwtStep k Ts i c) (sbwtStep k Ts j c) ≤
      lcsLen (sortedKmer k Ts i) (sortedKmer k Ts j) + 1 := by
  set m := lcsLen (sbwtStep k Ts i c) (sbwtStep k Ts j c)
  cases hm : m with
  | zero => exact Nat.zero_le _
  | succ m' =>
    have hu' := length_sbwtStep hk Ts i c
    have hv' := length_sbwtStep hk Ts j c
    have hmk : m' + 1 ≤ k := by
      rw [← hm, ← hu']
      exact (le_lcsLen_iff.mp (le_rfl : m ≤ lcsLen _ _)).1
    have hle : m' ≤ lcsLen (sortedKmer k Ts i) (sortedKmer k Ts j) := by
      rw [le_lcsLen_iff_getElem (length_sortedKmer k Ts i) (length_sortedKmer k Ts j) (by omega)]
      intro t ht
      have hget := (le_lcsLen_iff_getElem hu' hv' hmk).mp (le_of_eq hm.symm) (t + 1) (by omega)
      have hidx_lt : k - 1 - (t + 1) < k - 1 := by omega
      rw [getElem_sbwtStep_of_lt hk Ts i c hidx_lt,
        getElem_sbwtStep_of_lt hk Ts j c hidx_lt] at hget
      have heq : k - 1 - (t + 1) + 1 = k - 1 - t := by omega
      simpa only [heq] using hget
    omega

/-- Suffix of `sortedKmer k Ts i` derived from a suffix of `sbwtStep k Ts i c`. -/
theorem suffix_of_append_coe_suffix_sbwtStep {k : ℕ} {Ts : Finset (List α)}
    {i : Fin (sbwtSize k Ts)} {c d : α} {s : List (WithBot α)}
    (hsuf : s ++ [(c : WithBot α)] <:+ sbwtStep k Ts i d) :
    c = d ∧ s <:+ sortedKmer k Ts i := by
  rcases hsuf with ⟨p, hp⟩
  rw [sbwtStep, ← List.append_assoc] at hp
  have hlast := congrArg List.getLast? hp
  simp only [List.getLast?_concat, Option.some.injEq, WithBot.coe_eq_coe] at hlast
  subst hlast
  have hp_eq : p ++ s = (sortedKmer k Ts i).drop 1 := by
    simpa only [List.append_cancel_right_eq] using hp
  exact ⟨rfl, List.IsSuffix.trans ⟨p, hp_eq⟩ (List.drop_suffix 1 _)⟩

private theorem pos_of_sortedKmer_eq_sbwtStep {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {i j : Fin (sbwtSize k Ts)} {c : α}
    (hj : sortedKmer k Ts j = sbwtStep k Ts i c) : 0 < j.val := by
  by_contra h0
  have hj0 : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
  rw [hj0, sortedKmer_zero] at hj
  have hlast := congrArg List.getLast? hj
  have hk_ne : k ≠ 0 := by omega
  simp only [List.getLast?_replicate, hk_ne, ↓reduceIte, sbwtStep, List.getLast?_concat,
    Option.some.injEq] at hlast
  exact WithBot.bot_ne_coe hlast

private theorem pos_of_append_coe_suffix {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {j : Fin (sbwtSize k Ts)} {s : List (WithBot α)} {c : α}
    (hsuf : (s ++ [(c : WithBot α)]) <:+ sortedKmer k Ts j) : 0 < j.val := by
  by_contra h0
  have hj0 : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
  rw [hj0, sortedKmer_zero] at hsuf
  rcases hsuf with ⟨p, hp⟩
  have hlast := congrArg List.getLast? hp
  have hk_ne : k ≠ 0 := by omega
  simp only [List.getLast?_replicate, hk_ne, ↓reduceIte, ← List.append_assoc, List.getLast?_concat,
    Option.some.injEq] at hlast
  exact WithBot.coe_ne_bot hlast

/-- If `i₁ < i₂` share the same `(k - 1)`-suffix, then `i₂` shares it with `i₂ - 1` as well. -/
theorem drop_one_eq_prev_of_lt {k : ℕ} {Ts : Finset (List α)} {i₁ i₂ : Fin (sbwtSize k Ts)}
    (hlt : i₁ < i₂)
    (heq : (sortedKmer k Ts i₁).drop 1 = (sortedKmer k Ts i₂).drop 1) :
    (sortedKmer k Ts ⟨i₂.val - 1, by omega⟩).drop 1 = (sortedKmer k Ts i₂).drop 1 := by
  have h1 : (sortedKmer k Ts i₂).drop 1 <:+ sortedKmer k Ts i₁ := by
    rw [← heq]
    exact List.drop_suffix 1 _
  have h2 : (sortedKmer k Ts i₂).drop 1 <:+ sortedKmer k Ts i₂ := List.drop_suffix 1 _
  have hmid : (sortedKmer k Ts i₂).drop 1 <:+ sortedKmer k Ts ⟨i₂.val - 1, by omega⟩ :=
    isSuffix_of_colex_le h1 h2
      (sortedKmer_mono (show i₁ ≤ ⟨i₂.val - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
      (sortedKmer_mono (show ⟨i₂.val - 1, by omega⟩ ≤ i₂ from Fin.mk_le_mk.mpr (by omega)))
  rcases hmid with ⟨p, hp⟩
  have hlen_p : p.length = 1 ∨ k = 0 := by
    have hlen1 := length_sortedKmer k Ts ⟨i₂.val - 1, by omega⟩
    have hlen2 := length_sortedKmer k Ts i₂
    have hlp : p.length + ((sortedKmer k Ts i₂).drop 1).length = k := by
      rw [← List.length_append, hp, hlen1]
    simp only [List.length_drop, hlen2] at hlp
    omega
  rcases hlen_p with hp1 | hk0
  · rw [← hp, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  · subst hk0
    have h0a := List.eq_nil_of_length_eq_zero (length_sortedKmer 0 Ts ⟨i₂.val - 1, by omega⟩)
    have h0b := List.eq_nil_of_length_eq_zero (length_sortedKmer 0 Ts i₂)
    rw [h0a, h0b]

/-- Global characterization of membership in `sbwtSubset k Ts i`: `i` is the colex-first index
sharing its `(k - 1)`-suffix, and `x_i[2..k] c ∈ S'_k`. -/
theorem mem_sbwtSubset_iff [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {i : Fin (sbwtSize k Ts)} {c : α} :
    c ∈ sbwtSubset k Ts i ↔
      (∀ j : Fin (sbwtSize k Ts), j < i →
        (sortedKmer k Ts j).drop 1 ≠ (sortedKmer k Ts i).drop 1) ∧
      sbwtStep k Ts i c ∈ extendedKSpectrum k Ts := by
  rw [mem_sbwtSubset_local_iff, sbwtStep]
  constructor
  · rintro ⟨hnot, hmem⟩
    exact ⟨fun j hji heq ↦ hnot ⟨by omega, drop_one_eq_prev_of_lt hji heq⟩, hmem⟩
  · rintro ⟨hmin, hmem⟩
    refine ⟨fun ⟨hpos, heq⟩ ↦ ?_, hmem⟩
    exact hmin ⟨i.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) heq

theorem sbwtStep_mem_of_mem_sbwtSubset [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {i : Fin (sbwtSize k Ts)} {c : α} (hc : c ∈ sbwtSubset k Ts i) :
    sbwtStep k Ts i c ∈ extendedKSpectrum k Ts :=
  (mem_sbwtSubset_iff.mp hc).2

/-- If `x` and `y` have equal length `k`, `x <_{colex} y`, and `x.drop 1 ≠ y.drop 1`, then
`x.drop 1 <_{colex} y.drop 1`. -/
theorem colexLt_drop_one_of_ne {k : ℕ} {x y : List (WithBot α)}
    (hx : x.length = k) (hy : y.length = k) (hlt : colexLt x y) (hne : x.drop 1 ≠ y.drop 1) :
    colexLt (x.drop 1) (y.drop 1) := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy] at hne
    exact hne rfl
  have hl_lt : lcsLen x y < k - 1 := by
    by_contra hge
    push Not at hge
    have hle : k - 1 ≤ lcsLen x y := hge
    rw [le_lcsLen_iff, hx, hy, show k - (k - 1) = 1 by omega] at hle
    exact hne hle.2.2
  have hlt_elem := getElem_lt_of_colexLt hx hy hlt
  have hrev_dx : (x.drop 1).reverse = x.reverse.take (k - 1) := by
    rw [List.reverse_drop, hx]
  have hrev_dy : (y.drop 1).reverse = y.reverse.take (k - 1) := by
    rw [List.reverse_drop, hy]
  rw [colexLt_iff, hrev_dx, hrev_dy]
  set m := lcsLen x y
  have htake_m : x.reverse.take m = y.reverse.take m := by
    have hdrop := (le_lcsLen_iff.mp (le_rfl : m ≤ lcsLen x y)).2.2
    have hrev := congrArg List.reverse hdrop
    simpa only [List.take_reverse] using hrev
  have hx_split : x.reverse.take (k - 1) =
      x.reverse.take m ++ (x.reverse.take (k - 1)).drop m := by
    have h1 := (List.take_append_drop m (x.reverse.take (k - 1))).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
  have hy_split : y.reverse.take (k - 1) =
      y.reverse.take m ++ (y.reverse.take (k - 1)).drop m := by
    have h1 := (List.take_append_drop m (y.reverse.take (k - 1))).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
  have hdrop_lt : (x.reverse.take (k - 1)).drop m < (y.reverse.take (k - 1)).drop m := by
    have hmx : m < (x.reverse.take (k - 1)).length := by
      simp only [List.length_take, List.length_reverse, hx]; omega
    have hmy : m < (y.reverse.take (k - 1)).length := by
      simp only [List.length_take, List.length_reverse, hy]; omega
    rw [List.drop_eq_getElem_cons hmx, List.drop_eq_getElem_cons hmy]
    apply List.Lex.rel
    simp only [List.getElem_take, List.getElem_reverse, hx, hy]
    exact hlt_elem
  rw [hx_split, hy_split, htake_m]
  clear hx_split hy_split htake_m hlt_elem hne
  induction (y.reverse.take m) with
  | nil => simpa only [List.nil_append] using hdrop_lt
  | cons a t ih =>
    simp only [List.cons_append]
    exact List.Lex.cons ih

/-- Strict monotonicity of SBWT right-extensions for a fixed character `c : α`. -/
theorem sbwtStep_strictMono [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {i₁ i₂ : Fin (sbwtSize k Ts)} {c : α}
    (hlt : i₁ < i₂) (hc₁ : c ∈ sbwtSubset k Ts i₁) (hc₂ : c ∈ sbwtSubset k Ts i₂) :
    colexLt (sbwtStep k Ts i₁ c) (sbwtStep k Ts i₂ c) := by
  have _ := hc₁
  have hne := (mem_sbwtSubset_iff.mp hc₂).1 i₁ hlt
  rw [sbwtStep, sbwtStep, colexLt_append_singleton_iff]
  exact Or.inr ⟨rfl, colexLt_drop_one_of_ne (length_sortedKmer k Ts i₁)
    (length_sortedKmer k Ts i₂) (sortedKmer_strictMono hlt) hne⟩

/-- Strict colex comparison between two SBWT edges `(i₁, c₁)` and `(i₂, c₂)`. -/
theorem sbwtStep_colexLt_iff [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {i₁ i₂ : Fin (sbwtSize k Ts)} {c₁ c₂ : α}
    (hc₁ : c₁ ∈ sbwtSubset k Ts i₁) (hc₂ : c₂ ∈ sbwtSubset k Ts i₂) :
    colexLt (sbwtStep k Ts i₁ c₁) (sbwtStep k Ts i₂ c₂) ↔
      c₁ < c₂ ∨ (c₁ = c₂ ∧ i₁ < i₂) := by
  constructor
  · intro hlt
    rw [sbwtStep, sbwtStep, colexLt_append_singleton_iff] at hlt
    rcases hlt with hclt | ⟨hceq, hdrop⟩
    · exact Or.inl (WithBot.coe_lt_coe.mp hclt)
    · have hceq' : c₁ = c₂ := WithBot.coe_injective hceq
      subst hceq'
      right
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy i₁ i₂ with h | rfl | h
      · exact h
      · rw [colexLt_iff] at hdrop
        exact absurd hdrop (lt_irrefl _)
      · have hrev := colexLt_drop_one_of_ne (length_sortedKmer k Ts i₂)
          (length_sortedKmer k Ts i₁) (sortedKmer_strictMono h)
          ((mem_sbwtSubset_iff.mp hc₁).1 i₂ h)
        rw [colexLt_iff] at hdrop hrev
        exact absurd (lt_trans hdrop hrev) (lt_irrefl _)
  · rintro (hclt | ⟨rfl, hilt⟩)
    · rw [sbwtStep, sbwtStep, colexLt_append_singleton_iff]
      exact Or.inl (WithBot.coe_lt_coe.mpr hclt)
    · exact sbwtStep_strictMono hilt hc₁ hc₂

/-- Every non-`⊥^k` element `sortedKmer k Ts j` (`0 < j`) has a unique incoming SBWT edge
`(i, c)` with `c ∈ sbwtSubset k Ts i` and `sbwtStep k Ts i c = sortedKmer k Ts j`. -/
theorem existsUnique_sbwt_pred [Fintype α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {j : Fin (sbwtSize k Ts)} (hj : 0 < j.val) :
    ∃! p : Fin (sbwtSize k Ts) × α,
      p.2 ∈ sbwtSubset k Ts p.1 ∧ sbwtStep k Ts p.1 p.2 = sortedKmer k Ts j := by
  obtain ⟨c, hc_eq⟩ := exists_last_coe_sortedKmer_of_pos hk hj
  have hne_bot : sortedKmer k Ts j ≠ List.replicate k (⊥ : WithBot α) := by
    intro h0
    have hinj := sortedKmer_injective k Ts (h0.trans (sortedKmer_zero k Ts).symm)
    have : j.val = 0 := congrArg Fin.val hinj
    omega
  obtain ⟨y, hy_mem, hy_drop⟩ :=
    exists_predecessor_of_mem_extendedKSpectrum hk (sortedKmer_mem k Ts j) hne_bot
  obtain ⟨i₀, hi₀⟩ := exists_sortedKmer_eq hy_mem
  let S : Finset (Fin (sbwtSize k Ts)) :=
    Finset.univ.filter fun i ↦ (sortedKmer k Ts i).drop 1 = (sortedKmer k Ts j).take (k - 1)
  have hS_ne : S.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi₀]; exact hy_drop⟩⟩
  let i := S.min' hS_ne
  have hi_mem : i ∈ S := Finset.min'_mem S hS_ne
  have hi_drop : (sortedKmer k Ts i).drop 1 = (sortedKmer k Ts j).take (k - 1) :=
    (Finset.mem_filter.mp hi_mem).2
  have hstep : sbwtStep k Ts i c = sortedKmer k Ts j := by
    rw [sbwtStep, hi_drop, ← hc_eq]
  have hc_sub : c ∈ sbwtSubset k Ts i := by
    rw [mem_sbwtSubset_iff]
    refine ⟨fun i' hi' heq ↦ ?_, by rw [hstep]; exact sortedKmer_mem k Ts j⟩
    have hi'_mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hi_drop⟩
    exact not_lt_of_ge (Finset.min'_le S i' hi'_mem) hi'
  refine ⟨(i, c), ⟨hc_sub, hstep⟩, ?_⟩
  rintro ⟨i', c'⟩ ⟨hc'_sub, hstep'⟩
  dsimp only at hc'_sub hstep'
  have hboth : sbwtStep k Ts i' c' = sbwtStep k Ts i c := hstep'.trans hstep.symm
  have hlast := congrArg List.getLast? hboth
  simp only [sbwtStep, List.getLast?_concat, Option.some.injEq, WithBot.coe_eq_coe] at hlast
  subst hlast
  have hdrop_eq : (sortedKmer k Ts i').drop 1 = (sortedKmer k Ts i).drop 1 := by
    simp only [sbwtStep, List.append_cancel_right_eq] at hboth
    exact hboth
  have hi_eq : i' = i := by
    rcases lt_trichotomy i' i with hlt | heq | hgt
    · exact absurd hdrop_eq ((mem_sbwtSubset_iff.mp hc_sub).1 i' hlt)
    · exact heq
    · exact absurd hdrop_eq.symm ((mem_sbwtSubset_iff.mp hc'_sub).1 i hgt)
  rw [hi_eq]

/-- Rank query on the SBWT (`main.tex:381`): number of subsets `X_0, ..., X_{r-1}` containing `c`.
In 1-indexed notation this is $\mathrm{rank}_c(r)$ for $0 \le r \le n$. -/
def sbwtRank [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
    fun i ↦ i.val < r ∧ c ∈ sbwtSubset k Ts i).card

/-- Total number of occurrences of `c` in the SBWT sequence. -/
def sbwtCount [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) : ℕ :=
  sbwtRank k Ts c (sbwtSize k Ts)

/-- Cumulative $C$ array (`main.tex:381`): $C[c]$ is the total number of characters in the SBWT
strictly smaller than $c$. -/
def cArray [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) : ℕ :=
  ∑ d ∈ (Finset.univ : Finset α).filter (· < c), sbwtCount k Ts d

theorem sbwtRank_zero [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) :
    sbwtRank k Ts c 0 = 0 := by
  simp only [sbwtRank, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty]

theorem sbwtRank_mono [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : sbwtRank k Ts c r₁ ≤ sbwtRank k Ts c r₂ := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨by omega, hi.2⟩

theorem sbwtRank_succ [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α)
    {r : ℕ} (hr : r < sbwtSize k Ts) :
    sbwtRank k Ts c (r + 1) =
      sbwtRank k Ts c r + if c ∈ sbwtSubset k Ts ⟨r, hr⟩ then 1 else 0 := by
  unfold sbwtRank
  let s := (Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
    fun i ↦ i.val < r ∧ c ∈ sbwtSubset k Ts i
  let t := (Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
    fun i ↦ i.val < r + 1 ∧ c ∈ sbwtSubset k Ts i
  change t.card = s.card + if c ∈ sbwtSubset k Ts ⟨r, hr⟩ then 1 else 0
  by_cases hc : c ∈ sbwtSubset k Ts ⟨r, hr⟩
  · have ht : t = insert ⟨r, hr⟩ s := by
      ext i
      simp only [t, s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hci⟩
        by_cases heq : i.val = r
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hci⟩
      · rintro (heq | ⟨hlt, hci⟩)
        · refine ⟨by omega, ?_⟩
          have : i = ⟨r, hr⟩ := Fin.ext heq
          rwa [this]
        · exact ⟨by omega, hci⟩
    have hnot : (⟨r, hr⟩ : Fin (sbwtSize k Ts)) ∉ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, false_and,
        not_false_eq_true]
    rw [ht, Finset.card_insert_of_notMem hnot]
    simp only [hc, ↓reduceIte]
  · have ht : t = s := by
      ext i
      simp only [t, s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hci⟩
        refine ⟨?_, hci⟩
        by_contra hge
        have hival : i.val = r := by omega
        have heq : i = ⟨r, hr⟩ := Fin.ext hival
        rw [heq] at hci
        exact hc hci
      · rintro ⟨hlt, hci⟩
        exact ⟨by omega, hci⟩
    rw [ht]
    simp only [hc, ↓reduceIte, Nat.add_zero]

theorem sbwtRank_le_sbwtCount [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) (r : ℕ) :
    sbwtRank k Ts c r ≤ sbwtCount k Ts c := by
  unfold sbwtCount sbwtRank
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨i.isLt, hi.2⟩

theorem sbwtRank_of_ge [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) {r : ℕ}
    (hr : sbwtSize k Ts ≤ r) : sbwtRank k Ts c r = sbwtCount k Ts c := by
  unfold sbwtCount sbwtRank
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt,
    show i.val < r from Nat.lt_of_lt_of_le i.isLt hr]

theorem sbwtCount_eq_card_filter [Fintype α] (k : ℕ) (Ts : Finset (List α)) (c : α) :
    sbwtCount k Ts c =
      ((Finset.univ : Finset (Fin (sbwtSize k Ts))).filter fun i ↦ c ∈ sbwtSubset k Ts i).card := by
  unfold sbwtCount sbwtRank
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]

/-- The set of all SBWT edges `(i, c)` with `c ∈ sbwtSubset k Ts i`. -/
def sbwtEdges [Fintype α] (k : ℕ) (Ts : Finset (List α)) :
    Finset (Fin (sbwtSize k Ts) × α) :=
  Finset.univ.filter fun p ↦ p.2 ∈ sbwtSubset k Ts p.1

/-- Fundamental LF / right-extension rank formula (`main.tex:381`): if `0 < k`, `c ∈ X_i`, and
`sortedKmer k Ts j = sbwtStep k Ts i c`, then the 0-indexed colex rank `j.val` equals
`1 + cArray k Ts c + sbwtRank k Ts c i.val`. -/
theorem sbwt_rank_target [Fintype α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {i j : Fin (sbwtSize k Ts)} {c : α}
    (hc : c ∈ sbwtSubset k Ts i) (hj : sortedKmer k Ts j = sbwtStep k Ts i c) :
    j.val = 1 + cArray k Ts c + sbwtRank k Ts c i.val := by
  let prevJ : Finset (Fin (sbwtSize k Ts)) := Finset.univ.filter fun j' ↦ j' < j
  have hcard_prevJ : prevJ.card = j.val := by
    have hbij : prevJ.card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun j' _ ↦ j'.val) ?_ ?_ ?_
      · intro j' hj'
        simp only [prevJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        exact Finset.mem_range.mpr hj'
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_trans hm' j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hj_pos : 0 < j.val := pos_of_sortedKmer_eq_sbwtStep hk hj
  let zeroFin : Fin (sbwtSize k Ts) := ⟨0, sbwtSize_pos k Ts⟩
  have hzero_mem : zeroFin ∈ prevJ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hj_pos⟩
  let posPrevJ := prevJ.erase zeroFin
  have hcard_split : j.val = 1 + posPrevJ.card := by
    have he := Finset.card_erase_add_one hzero_mem
    change posPrevJ.card + 1 = prevJ.card at he
    omega
  let ltEdges : Finset (Fin (sbwtSize k Ts) × α) :=
    (sbwtEdges k Ts).filter fun p ↦ p.2 < c ∨ (p.2 = c ∧ p.1 < i)
  have hbij_edges : posPrevJ.card = ltEdges.card := by
    refine Finset.card_bij
      (fun (j' : Fin (sbwtSize k Ts)) (hj' : j' ∈ posPrevJ) ↦
        (existsUnique_sbwt_pred hk (show 0 < j'.val by
          have hne := (Finset.mem_erase.mp hj').1
          have : j'.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          omega)).choose) ?_ ?_ ?_
    · intro j' hj'
      have hne := (Finset.mem_erase.mp hj').1
      have hj'_pos : 0 < j'.val := by
        have : j'.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      have hj'_lt : j' < j := (Finset.mem_filter.mp (Finset.mem_erase.mp hj').2).2
      set p := (existsUnique_sbwt_pred hk hj'_pos).choose
      have hp : p.2 ∈ sbwtSubset k Ts p.1 ∧ sbwtStep k Ts p.1 p.2 = sortedKmer k Ts j' :=
        (existsUnique_sbwt_pred hk hj'_pos).choose_spec.1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, ?_⟩
      have hcolex : colexLt (sbwtStep k Ts p.1 p.2) (sbwtStep k Ts i c) := by
        rw [hp.2, ← hj]
        exact sortedKmer_strictMono hj'_lt
      exact (sbwtStep_colexLt_iff hp.1 hc).mp hcolex
    · intro a ha b hb hab
      have ha_pos : 0 < a.val := by
        have hne := (Finset.mem_erase.mp ha).1
        have : a.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      have hb_pos : 0 < b.val := by
        have hne := (Finset.mem_erase.mp hb).1
        have : b.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      have hpa := (existsUnique_sbwt_pred hk ha_pos).choose_spec.1.2
      have hpb := (existsUnique_sbwt_pred hk hb_pos).choose_spec.1.2
      rw [hab] at hpa
      exact sortedKmer_injective k Ts (hpa.symm.trans hpb)
    · intro p hp
      simp only [ltEdges, sbwtEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hp_sub, hp_ord⟩ := hp
      obtain ⟨j', hj'⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hp_sub)
      have hj'_pos : 0 < j'.val := pos_of_sortedKmer_eq_sbwtStep hk hj'
      have hj'_lt : j' < j := by
        rw [sortedKmer_lt_iff, hj', hj]
        exact (sbwtStep_colexLt_iff hp_sub hc).mpr hp_ord
      have hj'_mem : j' ∈ posPrevJ := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_lt⟩⟩
        intro h0
        have : j'.val = 0 := congrArg Fin.val h0
        omega
      refine ⟨j', hj'_mem, ?_⟩
      exact ((existsUnique_sbwt_pred hk hj'_pos).choose_spec.2 p ⟨hp_sub, hj'.symm⟩).symm
  let ltC := (sbwtEdges k Ts).filter fun p ↦ p.2 < c
  let eqC := (sbwtEdges k Ts).filter fun p ↦ p.2 = c ∧ p.1 < i
  have hltEdges_union : ltEdges = ltC ∪ eqC := by
    ext p
    simp only [ltEdges, ltC, eqC, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint ltC eqC := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltC, eqC, Finset.mem_filter] at hp1 hp2
    exact ne_of_lt hp1.2 hp2.2.1
  have hcard_ltC : ltC.card = cArray k Ts c := by
    rw [cArray]
    have hcard_sigma :
        ltC.card = (Finset.sigma ((Finset.univ : Finset α).filter (· < c))
          (fun d ↦ (Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
            fun i' ↦ d ∈ sbwtSubset k Ts i')).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [ltC, sbwtEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2, hp.1⟩
      · intro a _ b _ hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Sigma.mk.injEq, heq_eq_eq] at hab
        exact Prod.ext hab.2 hab.1
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(s.2, s.1),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, hs.1⟩, rfl⟩
    rw [hcard_sigma, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro d _
    exact (sbwtCount_eq_card_filter k Ts d).symm
  have hcard_eqC : eqC.card = sbwtRank k Ts c i.val := by
    rw [sbwtRank]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [eqC, sbwtEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp.2.2, hp.2.1 ▸ hp.1⟩⟩
    · intro a ha b hb hab
      simp only [eqC, Finset.mem_filter] at ha hb
      exact Prod.ext hab (ha.2.1.trans hb.2.1.symm)
    · intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      exact ⟨(i', c),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩, rfl, hi'.1⟩,
        rfl⟩
  rw [hcard_split, hbij_edges, hltEdges_union, Finset.card_union_of_disjoint hdisj,
    hcard_ltC, hcard_eqC, Nat.add_assoc]

/-- The total number of symbols across all SBWT subsets equals `n - 1` (for `0 < k`). -/
theorem sum_sbwtSubset_card [Fintype α] {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    ∑ i : Fin (sbwtSize k Ts), (sbwtSubset k Ts i).card = sbwtSize k Ts - 1 := by
  have hcard_edges :
      (sbwtEdges k Ts).card = ∑ i : Fin (sbwtSize k Ts), (sbwtSubset k Ts i).card := by
    have hsigma :
        (sbwtEdges k Ts).card =
          (Finset.sigma (Finset.univ : Finset (Fin (sbwtSize k Ts))) (sbwtSubset k Ts)).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [sbwtEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hp⟩
      · intro a _ b _ hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Sigma.mk.injEq, heq_eq_eq] at hab
        exact Prod.ext hab.1 hab.2
      · intro s hs
        exact ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hs).2⟩,
          rfl⟩
    rw [hsigma, Finset.card_sigma]
  rw [← hcard_edges]
  let posFin : Finset (Fin (sbwtSize k Ts)) := Finset.univ.erase ⟨0, sbwtSize_pos k Ts⟩
  have hcard_pos : posFin.card = sbwtSize k Ts - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [← hcard_pos]
  refine Finset.card_bij
    (fun (p : Fin (sbwtSize k Ts) × α) (hp : p ∈ sbwtEdges k Ts) ↦
      (exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset
        (Finset.mem_filter.mp hp).2)).choose) ?_ ?_ ?_
  · intro p hp
    have hp_sub : p.2 ∈ sbwtSubset k Ts p.1 := (Finset.mem_filter.mp hp).2
    have hj := (exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hp_sub)).choose_spec
    have hj_pos := pos_of_sortedKmer_eq_sbwtStep hk hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hval : ((exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hp_sub)).choose).val = 0 :=
      congrArg Fin.val h0
    omega
  · intro a ha b hb hab
    have ha_sub : a.2 ∈ sbwtSubset k Ts a.1 := (Finset.mem_filter.mp ha).2
    have hb_sub : b.2 ∈ sbwtSubset k Ts b.1 := (Finset.mem_filter.mp hb).2
    have hja := (exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset ha_sub)).choose_spec
    have hjb := (exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hb_sub)).choose_spec
    have hja_pos := pos_of_sortedKmer_eq_sbwtStep hk hja
    rw [← hab] at hjb
    have ha_eq := (existsUnique_sbwt_pred hk hja_pos).choose_spec.2 a ⟨ha_sub, hja.symm⟩
    have hb_eq := (existsUnique_sbwt_pred hk hja_pos).choose_spec.2 b ⟨hb_sub, hjb.symm⟩
    exact ha_eq.trans hb_eq.symm
  · intro j hj
    have hj_pos : 0 < j.val := by
      have hne := (Finset.mem_erase.mp hj).1
      have : j.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    obtain ⟨p, ⟨hp_sub, hp_step⟩, _⟩ := existsUnique_sbwt_pred hk hj_pos
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_sub⟩, ?_⟩
    have hspec := (exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hp_sub)).choose_spec
    exact sortedKmer_injective k Ts (hspec.trans hp_step)

/-- Sum of `sbwtCount k Ts c` over all `c : α` equals `n - 1` (for `0 < k`). -/
theorem sum_sbwtCount [Fintype α] {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    ∑ c : α, sbwtCount k Ts c = sbwtSize k Ts - 1 := by
  have h1 : ∑ c : α, sbwtCount k Ts c =
      ∑ c : α, ∑ i : Fin (sbwtSize k Ts), if c ∈ sbwtSubset k Ts i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro c _
    rw [sbwtCount_eq_card_filter, Finset.card_filter]
  rw [h1, Finset.sum_comm, ← sum_sbwtSubset_card hk Ts]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `cArray k Ts c + sbwtCount k Ts c ≤ n - 1` for every `c : α` (when `0 < k`). -/
theorem cArray_add_sbwtCount_le [Fintype α] {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) (c : α) :
    cArray k Ts c + sbwtCount k Ts c ≤ sbwtSize k Ts - 1 := by
  rw [← sum_sbwtCount hk Ts, cArray]
  have hnot : c ∉ (Finset.univ : Finset α).filter (· < c) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sbwtCount_add_cArray_le_cArray [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {d c : α} (hlt : d < c) :
    sbwtCount k Ts d + cArray k Ts d ≤ cArray k Ts c := by
  have hsub : insert d ((Finset.univ : Finset α).filter (· < d)) ⊆
      (Finset.univ : Finset α).filter (· < c) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hxd
    · exact hlt
    · exact lt_trans hxd hlt
  have hnot : d ∉ (Finset.univ : Finset α).filter (· < d) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  have hsum := Finset.sum_le_sum_of_subset (f := sbwtCount k Ts) hsub
  rw [Finset.sum_insert hnot] at hsum
  exact hsum

/-- Characterization of character blocks by the $C$ array: `sortedKmer k Ts j` ends in `c`
iff `j.val ∈ [1 + cArray c, 1 + cArray c + sbwtCount c)`. -/
theorem getLast_sortedKmer_eq_coe_iff [Fintype α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {j : Fin (sbwtSize k Ts)} {c : α} :
    (sortedKmer k Ts j)[k - 1]'(by rw [length_sortedKmer]; omega) = (c : WithBot α) ↔
      1 + cArray k Ts c ≤ j.val ∧ j.val < 1 + cArray k Ts c + sbwtCount k Ts c := by
  constructor
  · intro hlast
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      simp only [hj0, sortedKmer_zero, List.getElem_replicate] at hlast
      exact WithBot.bot_ne_coe hlast
    obtain ⟨⟨i, d⟩, ⟨hd_sub, hd_step⟩, _⟩ := existsUnique_sbwt_pred hk hj_pos
    dsimp only at hd_sub hd_step
    have hdc : d = c := by
      have hlen_d : ((sortedKmer k Ts i).drop 1).length = k - 1 := by
        simp only [List.length_drop, length_sortedKmer]
      have hget : (sbwtStep k Ts i d)[k - 1]'(by rw [length_sbwtStep hk]; omega) =
          (d : WithBot α) := by
        simp only [sbwtStep]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_d, Nat.sub_self, List.getElem_singleton]
      have h1 : (d : WithBot α) = (c : WithBot α) := by
        rw [← hget]
        simpa only [hd_step] using hlast
      exact WithBot.coe_injective h1
    subst hdc
    have hr := sbwt_rank_target hk hd_sub hd_step.symm
    have hlt_cnt : sbwtRank k Ts d i.val < sbwtCount k Ts d := by
      have hle := sbwtRank_le_sbwtCount k Ts d (i.val + 1)
      rw [sbwtRank_succ k Ts d i.isLt] at hle
      simp only [hd_sub, ↓reduceIte] at hle
      omega
    omega
  · rintro ⟨hlo, hhi⟩
    have hj_pos : 0 < j.val := by omega
    obtain ⟨⟨i, d⟩, ⟨hd_sub, hd_step⟩, _⟩ := existsUnique_sbwt_pred hk hj_pos
    dsimp only at hd_sub hd_step
    have hr := sbwt_rank_target hk hd_sub hd_step.symm
    have hlt_cnt : sbwtRank k Ts d i.val < sbwtCount k Ts d := by
      have hle := sbwtRank_le_sbwtCount k Ts d (i.val + 1)
      rw [sbwtRank_succ k Ts d i.isLt] at hle
      simp only [hd_sub, ↓reduceIte] at hle
      omega
    have hdc : d = c := by
      rcases lt_trichotomy d c with hlt | heq | hgt
      · exfalso
        have hsum := sbwtCount_add_cArray_le_cArray (k := k) (Ts := Ts) hlt
        omega
      · exact heq
      · exfalso
        have hsum := sbwtCount_add_cArray_le_cArray (k := k) (Ts := Ts) hgt
        omega
    subst hdc
    have hlen_d : ((sortedKmer k Ts i).drop 1).length = k - 1 := by
      simp only [List.length_drop, length_sortedKmer]
    have hget : (sbwtStep k Ts i d)[k - 1]'(by rw [length_sbwtStep hk]; omega) = (d : WithBot α) :=
      by
      simp only [sbwtStep]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_d, Nat.sub_self, List.getElem_singleton]
    simpa only [hd_step] using hget

end SBWTBijection

/-! ### Colexicographic intervals, `EnumerateRight`, and `ExtendRight` (`main.tex:381`) -/

section ColexIntervals

variable {α : Type*} [LinearOrder α]

/-- Colexicographic interval $[\ell, r]_s$ (`main.tex:381`, 0-indexed): $\ell \le r < n$ and a
$k$-mer `sortedKmer k Ts j` has suffix `s` iff `ℓ ≤ j.val ≤ r`. -/
def IsColexInterval (k : ℕ) (Ts : Finset (List α)) (ℓ r : ℕ) (s : List (WithBot α)) : Prop :=
  ℓ ≤ r ∧ r < sbwtSize k Ts ∧
    ∀ j : Fin (sbwtSize k Ts), s <:+ sortedKmer k Ts j ↔ ℓ ≤ j.val ∧ j.val ≤ r

theorem isColexInterval_iff {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)} :
    IsColexInterval k Ts ℓ r s ↔
      ℓ ≤ r ∧ r < sbwtSize k Ts ∧
        ∀ j : Fin (sbwtSize k Ts), s <:+ sortedKmer k Ts j ↔ ℓ ≤ j.val ∧ j.val ≤ r := by
  rfl

theorem IsColexInterval.le {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)}
    (h : IsColexInterval k Ts ℓ r s) : ℓ ≤ r := by
  exact h.1

theorem IsColexInterval.rt_lt {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)}
    (h : IsColexInterval k Ts ℓ r s) : r < sbwtSize k Ts := by
  exact h.2.1

theorem IsColexInterval.mem_iff {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)}
    (h : IsColexInterval k Ts ℓ r s) (j : Fin (sbwtSize k Ts)) :
    s <:+ sortedKmer k Ts j ↔ ℓ ≤ j.val ∧ j.val ≤ r := by
  exact h.2.2 j

theorem isColexInterval_unique {k : ℕ} {Ts : Finset (List α)} {ℓ₁ r₁ ℓ₂ r₂ : ℕ}
    {s : List (WithBot α)}
    (h1 : IsColexInterval k Ts ℓ₁ r₁ s) (h2 : IsColexInterval k Ts ℓ₂ r₂ s) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ := by
  rcases h1 with ⟨h1le, h1lt, h1f⟩
  rcases h2 with ⟨h2le, h2lt, h2f⟩
  have h1l := (h2f ⟨ℓ₁, by omega⟩).mp ((h1f ⟨ℓ₁, by omega⟩).mpr ⟨le_rfl, h1le⟩)
  have h1r := (h2f ⟨r₁, h1lt⟩).mp ((h1f ⟨r₁, h1lt⟩).mpr ⟨h1le, le_rfl⟩)
  have h2l := (h1f ⟨ℓ₂, by omega⟩).mp ((h2f ⟨ℓ₂, by omega⟩).mpr ⟨le_rfl, h2le⟩)
  have h2r := (h1f ⟨r₂, h2lt⟩).mp ((h2f ⟨r₂, h2lt⟩).mpr ⟨h2le, le_rfl⟩)
  dsimp only at h1l h1r h2l h2r
  omega

theorem exists_isColexInterval {k : ℕ} {Ts : Finset (List α)} {s : List (WithBot α)}
    (hex : ∃ j : Fin (sbwtSize k Ts), s <:+ sortedKmer k Ts j) :
    ∃ ℓ r, IsColexInterval k Ts ℓ r s := by
  let S : Finset (Fin (sbwtSize k Ts)) :=
    Finset.univ.filter fun j ↦ s <:+ sortedKmer k Ts j
  have hne : S.Nonempty := by
    rcases hex with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let ℓ := S.min' hne
  let r := S.max' hne
  refine ⟨ℓ.val, r.val, Finset.min'_le S r (Finset.max'_mem S hne), r.isLt, fun j ↦ ?_⟩
  constructor
  · intro hj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact ⟨Finset.min'_le S j hjS, Finset.le_max' S j hjS⟩
  · rintro ⟨hlo, hhi⟩
    exact isSuffix_of_colex_le
      (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      (sortedKmer_mono hlo) (sortedKmer_mono hhi)

theorem isColexInterval_nil (k : ℕ) (Ts : Finset (List α)) :
    IsColexInterval k Ts 0 (sbwtSize k Ts - 1) [] := by
  have hpos := sbwtSize_pos k Ts
  refine ⟨Nat.zero_le _, by omega, fun j ↦ ?_⟩
  simp only [List.nil_suffix, Nat.zero_le, true_and, true_iff]
  omega

theorem isColexInterval_singleton_bot {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    IsColexInterval k Ts 0 0 [(⊥ : WithBot α)] := by
  have hpos := sbwtSize_pos k Ts
  refine ⟨le_rfl, hpos, fun j ↦ ?_⟩
  constructor
  · intro hsuf
    rcases hsuf with ⟨p, hp⟩
    have hlen := length_sortedKmer k Ts j
    have hlast : (sortedKmer k Ts j)[k - 1]'(by omega) = ⊥ := by
      have hp_len : p.length = k - 1 := by
        have := congrArg List.length hp
        simp only [List.length_append, List.length_singleton, hlen] at this
        omega
      have hget : (p ++ [(⊥ : WithBot α)])[k - 1]'(by
          simp only [List.length_append, List.length_singleton]; omega) = ⊥ := by
        rw [List.getElem_append_right (by omega)]
        simp only [hp_len, Nat.sub_self, List.getElem_singleton]
      simpa only [hp] using hget
    have heq := eq_replicate_bot_of_getLast_eq_bot hk (sortedKmer_mem k Ts j) hlast
    have hinj := sortedKmer_injective k Ts (heq.trans (sortedKmer_zero k Ts).symm)
    have hj0 : j.val = 0 := congrArg Fin.val hinj
    omega
  · rintro ⟨_, hj0⟩
    have hjeq : j = ⟨0, hpos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
    rw [hjeq, sortedKmer_zero]
    refine ⟨List.replicate (k - 1) ⊥, ?_⟩
    rw [← List.replicate_succ', show k - 1 + 1 = k by omega]

theorem isColexInterval_self (k : ℕ) (Ts : Finset (List α)) (r : Fin (sbwtSize k Ts)) :
    IsColexInterval k Ts r.val r.val (sortedKmer k Ts r) := by
  refine ⟨le_rfl, r.isLt, fun j ↦ ?_⟩
  constructor
  · rintro ⟨p, hp⟩
    have hlen_p : p.length = 0 := by
      have := congrArg List.length hp
      rw [List.length_append, length_sortedKmer, length_sortedKmer] at this
      omega
    rw [List.eq_nil_of_length_eq_zero hlen_p, List.nil_append] at hp
    have hinj := sortedKmer_injective k Ts hp.symm
    have heq : j.val = r.val := congrArg Fin.val hinj
    omega
  · rintro ⟨h1, h2⟩
    have heq : j = r := Fin.ext (by omega)
    rw [heq]

/-- `EnumerateRight(ℓ, r)` (`main.tex:381`): the set of characters occurring in SBWT subsets
`X_ℓ, ..., X_r` (0-indexed). -/
def enumerateRight [Fintype α] (k : ℕ) (Ts : Finset (List α)) (ℓ r : ℕ) : Finset α :=
  ((Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
    fun i ↦ ℓ ≤ i.val ∧ i.val ≤ r).biUnion (sbwtSubset k Ts)

/-- `ExtendRight(ℓ, r, c)` (`main.tex:381`, 0-indexed counterpart of
`[2 + C[c] + rank_c(ℓ-1), 1 + C[c] + rank_c(r)]`): returns
`(1 + C[c] + rank_c(ℓ), C[c] + rank_c(r + 1))`. -/
def extendRight [Fintype α] (k : ℕ) (Ts : Finset (List α)) (ℓ r : ℕ) (c : α) : ℕ × ℕ :=
  (1 + cArray k Ts c + sbwtRank k Ts c ℓ, cArray k Ts c + sbwtRank k Ts c (r + 1))

theorem extendRight_fst [Fintype α] (k : ℕ) (Ts : Finset (List α)) (ℓ r : ℕ) (c : α) :
    (extendRight k Ts ℓ r c).1 = 1 + cArray k Ts c + sbwtRank k Ts c ℓ := by
  rfl

theorem extendRight_snd [Fintype α] (k : ℕ) (Ts : Finset (List α)) (ℓ r : ℕ) (c : α) :
    (extendRight k Ts ℓ r c).2 = cArray k Ts c + sbwtRank k Ts c (r + 1) := by
  rfl

theorem mem_enumerateRight_exists [Fintype α] {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {c : α} :
    c ∈ enumerateRight k Ts ℓ r ↔
      ∃ i : Fin (sbwtSize k Ts), ℓ ≤ i.val ∧ i.val ≤ r ∧ c ∈ sbwtSubset k Ts i := by
  simp only [enumerateRight, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, hc⟩ ↦ ⟨i, h1, h2, hc⟩, fun ⟨i, h1, h2, hc⟩ ↦ ⟨i, ⟨h1, h2⟩, hc⟩⟩

/-- For a colexicographic interval `[ℓ, r]_s` with `|s| < k`, `c ∈ EnumerateRight(ℓ, r)` iff
`s ++ [c]` is a suffix of at least one $k$-mer in $S'_k$ (`main.tex:381`). -/
theorem mem_enumerateRight_iff [Fintype α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {ℓ r : ℕ} {s : List (WithBot α)} (hint : IsColexInterval k Ts ℓ r s) (hslen : s.length < k)
    (c : α) :
    c ∈ enumerateRight k Ts ℓ r ↔
      ∃ j : Fin (sbwtSize k Ts), (s ++ [(c : WithBot α)]) <:+ sortedKmer k Ts j := by
  rw [mem_enumerateRight_exists]
  constructor
  · rintro ⟨i, hi_lo, hi_hi, hc⟩
    obtain ⟨j, hj⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hc)
    refine ⟨j, ?_⟩
    rw [hj, sbwtStep]
    have hs_i : s <:+ sortedKmer k Ts i := (hint.2.2 i).mpr ⟨hi_lo, hi_hi⟩
    have hs_drop : s <:+ (sortedKmer k Ts i).drop 1 := by
      rcases hs_i with ⟨p, hp⟩
      have hp_len : 1 ≤ p.length := by
        have := congrArg List.length hp
        rw [List.length_append, length_sortedKmer] at this
        omega
      refine ⟨p.drop 1, ?_⟩
      rw [← hp, List.drop_append_of_le_length hp_len]
    rcases hs_drop with ⟨q, hq⟩
    exact ⟨q, by rw [← hq, List.append_assoc]⟩
  · rintro ⟨j, hj_suf⟩
    have hj_pos : 0 < j.val := pos_of_append_coe_suffix hk hj_suf
    obtain ⟨⟨i, d⟩, ⟨hd_sub, hd_step⟩, _⟩ := existsUnique_sbwt_pred hk hj_pos
    dsimp only at hd_sub hd_step
    rcases hj_suf with ⟨p, hp⟩
    rw [← hd_step, sbwtStep, ← List.append_assoc] at hp
    have hlast := congrArg List.getLast? hp
    simp only [List.getLast?_concat, Option.some.injEq, WithBot.coe_eq_coe] at hlast
    subst hlast
    have hp_eq : p ++ s = (sortedKmer k Ts i).drop 1 := by
      simpa only [List.append_cancel_right_eq] using hp
    have hs_i : s <:+ sortedKmer k Ts i :=
      List.IsSuffix.trans ⟨p, hp_eq⟩ (List.drop_suffix 1 _)
    have ⟨hi_lo, hi_hi⟩ := (hint.2.2 i).mp hs_i
    exact ⟨i, hi_lo, hi_hi, hd_sub⟩

/-- Strict increase of `sbwtRank` across an interval `[ℓ, r]` iff `c ∈ EnumerateRight(ℓ, r)`. -/
theorem sbwtRank_lt_iff_mem_enumerateRight [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {ℓ r : ℕ} (hℓr : ℓ ≤ r) (c : α) :
    sbwtRank k Ts c ℓ < sbwtRank k Ts c (r + 1) ↔ c ∈ enumerateRight k Ts ℓ r := by
  rw [mem_enumerateRight_exists]
  let A : Finset (Fin (sbwtSize k Ts)) :=
    Finset.univ.filter fun i ↦ i.val < ℓ ∧ c ∈ sbwtSubset k Ts i
  let B : Finset (Fin (sbwtSize k Ts)) :=
    Finset.univ.filter fun i ↦ i.val < r + 1 ∧ c ∈ sbwtSubset k Ts i
  have hsub : A ⊆ B := by
    intro i hi
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by omega, hi.2⟩
  change A.card < B.card ↔ _
  constructor
  · intro hlt
    have hss : A ⊂ B :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    rcases Finset.exists_of_ssubset hss with ⟨i, hi_in, hi_not⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi_in hi_not
    have hge : ¬ i.val < ℓ := fun hlt' ↦ hi_not ⟨hlt', hi_in.2⟩
    exact ⟨i, by omega, by omega, hi_in.2⟩
  · rintro ⟨i, hlo, hhi, hc⟩
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hi_in : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hc⟩
    rw [← heq] at hi_in
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi_in
    omega

/-- Correctness of the SBWT `ExtendRight` formula (`main.tex:381`): for any colexicographic
interval `[ℓ, r]_s` with `|s| < k` and any `c ∈ EnumerateRight(ℓ, r)`, `extendRight k Ts ℓ r c`
is the exact colexicographic interval of `s ++ [c]`. -/
theorem isColexInterval_extendRight [Fintype α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {ℓ r : ℕ} {s : List (WithBot α)} (hint : IsColexInterval k Ts ℓ r s) (hslen : s.length < k)
    {c : α} (hc : c ∈ enumerateRight k Ts ℓ r) :
    IsColexInterval k Ts (extendRight k Ts ℓ r c).1 (extendRight k Ts ℓ r c).2
      (s ++ [(c : WithBot α)]) := by
  have hlt_rank : sbwtRank k Ts c ℓ < sbwtRank k Ts c (r + 1) :=
    (sbwtRank_lt_iff_mem_enumerateRight hint.1 c).mpr hc
  have hcnt_le : sbwtRank k Ts c (r + 1) ≤ sbwtCount k Ts c :=
    sbwtRank_le_sbwtCount k Ts c (r + 1)
  have hbound := cArray_add_sbwtCount_le hk Ts c
  have hpos := sbwtSize_pos k Ts
  refine ⟨by simp only [extendRight]; omega, by simp only [extendRight]; omega, fun j ↦ ?_⟩
  simp only [extendRight]
  constructor
  · intro hj_suf
    have hj_pos : 0 < j.val := pos_of_append_coe_suffix hk hj_suf
    obtain ⟨⟨i, d⟩, ⟨hd_sub, hd_step⟩, _⟩ := existsUnique_sbwt_pred hk hj_pos
    dsimp only at hd_sub hd_step
    rcases hj_suf with ⟨p, hp⟩
    rw [← hd_step, sbwtStep, ← List.append_assoc] at hp
    have hlast := congrArg List.getLast? hp
    simp only [List.getLast?_concat, Option.some.injEq, WithBot.coe_eq_coe] at hlast
    subst hlast
    have hp_eq : p ++ s = (sortedKmer k Ts i).drop 1 := by
      simpa only [List.append_cancel_right_eq] using hp
    have hs_i : s <:+ sortedKmer k Ts i :=
      List.IsSuffix.trans ⟨p, hp_eq⟩ (List.drop_suffix 1 _)
    have ⟨hi_lo, hi_hi⟩ := (hint.2.2 i).mp hs_i
    have htarget := sbwt_rank_target hk hd_sub hd_step.symm
    have hrank_lo : sbwtRank k Ts c ℓ ≤ sbwtRank k Ts c i.val := sbwtRank_mono k Ts c hi_lo
    have hrank_hi : sbwtRank k Ts c i.val + 1 ≤ sbwtRank k Ts c (r + 1) := by
      have h1 := sbwtRank_succ k Ts c i.isLt
      simp only [hd_sub, ↓reduceIte] at h1
      have h2 := sbwtRank_mono k Ts c (show i.val + 1 ≤ r + 1 by omega)
      omega
    omega
  · rintro ⟨hlo, hhi⟩
    have hj_pos : 0 < j.val := by omega
    have hlast_j : (sortedKmer k Ts j)[k - 1]'(by rw [length_sortedKmer]; omega) =
        (c : WithBot α) :=
      (getLast_sortedKmer_eq_coe_iff hk).mpr ⟨by omega, by omega⟩
    obtain ⟨⟨i, d⟩, ⟨hd_sub, hd_step⟩, _⟩ := existsUnique_sbwt_pred hk hj_pos
    dsimp only at hd_sub hd_step
    have hdc : d = c := by
      have hlen_d : ((sortedKmer k Ts i).drop 1).length = k - 1 := by
        simp only [List.length_drop, length_sortedKmer]
      have hget : (sbwtStep k Ts i d)[k - 1]'(by rw [length_sbwtStep hk]; omega) =
          (d : WithBot α) := by
        simp only [sbwtStep]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_d, Nat.sub_self, List.getElem_singleton]
      have h1 : (d : WithBot α) = (c : WithBot α) := by
        rw [← hget]
        simpa only [hd_step] using hlast_j
      exact WithBot.coe_injective h1
    subst hdc
    have htarget := sbwt_rank_target hk hd_sub hd_step.symm
    have hi_lo : ℓ ≤ i.val := by
      by_contra hlt_i
      have hle := sbwtRank_mono k Ts d (show i.val + 1 ≤ ℓ by omega)
      rw [sbwtRank_succ k Ts d i.isLt] at hle
      simp only [hd_sub, ↓reduceIte] at hle
      omega
    have hi_hi : i.val ≤ r := by
      by_contra hgt_i
      have hle := sbwtRank_mono k Ts d (show r + 1 ≤ i.val by omega)
      omega
    have hs_i : s <:+ sortedKmer k Ts i := (hint.2.2 i).mpr ⟨hi_lo, hi_hi⟩
    have hs_drop : s <:+ (sortedKmer k Ts i).drop 1 := by
      rcases hs_i with ⟨p, hp⟩
      have hp_len : 1 ≤ p.length := by
        have := congrArg List.length hp
        rw [List.length_append, length_sortedKmer] at this
        omega
      exact ⟨p.drop 1, by rw [← hp, List.drop_append_of_le_length hp_len]⟩
    rcases hs_drop with ⟨q, hq⟩
    exact ⟨q, by rw [← hd_step, sbwtStep, ← hq, List.append_assoc]⟩

end ColexIntervals

end Papers.arxiv_2306_04850
