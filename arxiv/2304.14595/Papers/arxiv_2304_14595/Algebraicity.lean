module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Abram, Yining Hu, Shuo Li,
   "Block-counting sequences are not purely morphic", arXiv:2304.14595 (v1),
   https://arxiv.org/abs/2304.14595v1, DOI: https://doi.org/10.1016/j.aam.2024.102673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2304_14595.Defs

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Algebraicity and Exact Degree of Block-Counting Power Series

This module formalizes the algebraicity and exact algebraic degree of formal power series
associated with modular block-counting sequences over finite prime fields `ZMod p`, in
`namespace Papers.arxiv_2304_14595`, corresponding to Section 4 of Antoine
Abram, Yining Hu, and Shuo Li, *"Block-counting sequences are not purely morphic"*
(`arXiv:2304.14595v1`):

1. **Generating formal power series**:
   - `blockCountPowerSeries`: the formal power series `∑_{n ≥ 0} a_{p;w}(n) X^n` in
     `PowerSeries (ZMod p)` with definitional and coefficient evaluation API
     (`blockCountPowerSeries_def`, `coeff_blockCountPowerSeries`).
2. **Exact functional equations in `(ZMod p)⟦X⟧` and `(ZMod p)⸨X⸩`**:
   - Characterization of `w <:+ baseExpansion p m` for positive `m` in terms of arithmetic
     progressions modulo `p ^ w.length`, unifying nonzero-head and zero-head words via the
     leading threshold `wordValue w` (when `w.head hw ≠ 0`) and `p ^ w.length + wordValue w`
     (when `w.head hw = 0`).
   - Exact polynomial-coefficient functional equations in `PowerSeries (ZMod p)` and rational
     functional equations in `LaurentSeries (ZMod p)` (`blockCountPowerSeries_functional_eq`,
     `blockCountPowerSeries_laurent_eq`, the general all-nonempty-words forms
     `blockCountPowerSeries_functional_eq_general`, `blockCountPowerSeries_laurent_eq_general`,
     the empty-word Artin–Schreier functional equation, and the `w = [0]` counterexample
     `not_blockCountPowerSeries_functional_eq_two_zero`).
3. **Eisenstein / Artin–Schreier irreducibility and exact degree `p` over `RatFunc (ZMod p)`**:
   - For every nonempty word `w`, rescaling by `(X - 1) ^ (p ^ (w.length - 1) + 1)` produces a
     monic degree-`p` polynomial over `(ZMod p)[X]` satisfying Eisenstein's criterion at the prime
     ideal `Ideal.span {X - 1}`, hence irreducible over `(ZMod p)[X]` and over `RatFunc (ZMod p)`;
     for `w = []`, `(1 - X) f = 1 + ∑_{k ≥ 1} X^{p^k}` satisfies an irreducible degree-`p`
     Artin–Schreier equation.
   - Transferring along the `RatFunc (ZMod p)`-affine change of variable proves that for every
     prime `p` and every finite word `w : List (Fin p)`, `blockCountPowerSeries p w` is algebraic
     of exact degree `p` over `RatFunc (ZMod p)`.
4. **Concrete non-vacuity examples**:
   - Explicit evaluations of the minimal-polynomial degree for `(p = 2, w = [])` (empty word),
     `(p = 2, w = [1])` (Thue–Morse), `(p = 2, w = [0])` (the zero-digit case), and
     `(p = 3, w = [1, 0])`.

## Main declarations

- `Papers.arxiv_2304_14595.blockCountPowerSeries`,
  `Papers.arxiv_2304_14595.blockCountPowerSeries_def`,
  `Papers.arxiv_2304_14595.coeff_blockCountPowerSeries`.
- `Papers.arxiv_2304_14595.blockCountPowerSeries_functional_eq`,
  `Papers.arxiv_2304_14595.not_blockCountPowerSeries_functional_eq_two_zero`,
  `Papers.arxiv_2304_14595.blockCountPowerSeries_laurent_eq`,
  `Papers.arxiv_2304_14595.blockCountPowerSeries_functional_eq_general`,
  `Papers.arxiv_2304_14595.blockCountPowerSeries_laurent_eq_general`.
- `Papers.arxiv_2304_14595.isAlgebraic_blockCountPowerSeries_polynomial`,
  `Papers.arxiv_2304_14595.isAlgebraic_blockCountPowerSeries`,
  `Papers.arxiv_2304_14595.natDegree_minpoly_blockCountPowerSeries`,
  `Papers.arxiv_2304_14595.finrank_adjoin_blockCountPowerSeries`,
  `Papers.arxiv_2304_14595.isAlgebraic_and_degree_blockCountPowerSeries`.

## Source correspondence

- `algebraic.tex` (`arXiv:2304.14595v1`, Section 4): definition of $f = \sum_{n=0}^{\infty}
  a_{p;w}(n) t^n$, the functional
  equation $(1 + t + \cdots + t^{p-1}) f^p - f = t^M / (t^{p^{|w|}} - 1)$, Eisenstein
  irreducibility, and the Proposition establishing algebraicity of degree $p$ over
  $\mathbb{F}_p(t)$ for every prime $p$ and every finite word $w \in [\![p]\!]^*$.

## Formalization Notes

- In `algebraic.tex` (`arXiv:2304.14595v1`, Section 4, lines 11–22), the displayed intermediate
  functional equation writes
  $(1 + t + \cdots + t^{p-1}) f^p - f = t^{p^k + [w]_p} / (t^{p^k} - 1)$ whenever $w_1 = 0$.
  For the single-letter zero word $w = [0]$ under the convention $[0]_p = [0]$ (matching
  `baseExpansion p 0 = [0]`), the constant term is $a_{p;0}(0) = 1$ rather than $0$, so the
  unshifted functional equation fails at degree $1$
  (`not_blockCountPowerSeries_functional_eq_two_zero`). Writing $f_0 = f - 1$ for the
  zero-constant-term series shifts $(1 + t + \cdots + t^{p-1}) f^p - f$ by
  $(1 + t + \cdots + t^{p-1}) \cdot 1^p - 1 = t + t^2 + \cdots + t^{p-1}$, giving the general
  functional equations `blockCountPowerSeries_functional_eq_general` and
  `blockCountPowerSeries_laurent_eq_general`. Since $f$ and $f_0 = f - 1$ generate the same
  simple extension over $\mathbb{F}_p(t)$, the Proposition in `\label{sec:alg}` (lines 27–29)
  establishing algebraicity of degree $p$ holds verbatim for all finite words including
  $w = [0]$.
-/

public section

namespace Papers.arxiv_2304_14595

open Computability InfiniteWord TauCeti
open scoped LaurentSeries Polynomial PowerSeries RatFunc

/-! ### 1. Generating Formal Power Series -/

section GeneratingSeries

/-- Generating formal power series `∑_{n ≥ 0} a_{p;w}(n) X^n` in `PowerSeries (ZMod p)`
associated with the modular block-counting sequence `blockCountMod p w`. -/
noncomputable def blockCountPowerSeries (p : ℕ) [NeZero p] (w : List (Fin p)) :
    PowerSeries (ZMod p) :=
  PowerSeries.mk (blockCountMod p w)

/-- Definitional unfolding of `blockCountPowerSeries`. -/
theorem blockCountPowerSeries_def (p : ℕ) [NeZero p] (w : List (Fin p)) :
    blockCountPowerSeries p w = PowerSeries.mk (blockCountMod p w) := by rfl

/-- The `n`-th coefficient of `blockCountPowerSeries p w` is `blockCountMod p w n`. -/
@[simp, grind =] theorem coeff_blockCountPowerSeries (p : ℕ) [NeZero p] (w : List (Fin p))
    (n : ℕ) : PowerSeries.coeff n (blockCountPowerSeries p w) = blockCountMod p w n := by
  rw [blockCountPowerSeries_def, PowerSeries.coeff_mk]

end GeneratingSeries

/-! ### 2. Exact Functional Equations in `(ZMod p)⟦X⟧` and `(ZMod p)⸨X⸩` -/

section FunctionalEquation

private lemma isSuffix_baseExpansion_iff {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : w ≠ []) {m : ℕ} (hm : 0 < m) :
    w <:+ baseExpansion p m ↔
      (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) ≤ m ∧
        m % p ^ w.length = wordValue w := by
  have hL_pos : 0 < p ^ w.length := pow_pos (NeZero.pos p) w.length
  have hw_lt : wordValue w < p ^ w.length := wordValue_lt_pow p w
  let q : ℕ := m / p ^ w.length
  let r : ℕ := m % p ^ w.length
  have hr_lt : r < p ^ w.length := Nat.mod_lt m hL_pos
  have hm_eq : m = q * p ^ w.length + r := by
    have h := Nat.div_add_mod m (p ^ w.length)
    rw [mul_comm] at h
    exact h.symm
  by_cases hhead : w.head hw ≠ 0
  · simp only [hhead, ne_eq, not_false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨t, ht⟩
      have hm_val : m = wordValue t * p ^ w.length + wordValue w := by
        have hv := congrArg wordValue ht
        rw [wordValue_baseExpansion hp m, wordValue_append] at hv
        exact hv.symm
      refine ⟨by omega, ?_⟩
      rw [hm_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
    · rintro ⟨hle, hmod⟩
      have hr_eq : r = wordValue w := hmod
      rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hq_pos
      · have hm_val : m = wordValue w := by rw [hm_eq, ← hq0, zero_mul, zero_add, hr_eq]
        rw [hm_val, baseExpansion_wordValue hp hw hhead]
      · rw [hm_eq, hr_eq, baseExpansion_mul_pow_add hp hq_pos hw_lt, paddedWord_wordValue hp w]
        exact ⟨baseExpansion p q, rfl⟩
  · push Not at hhead
    simp only [hhead, ne_eq, not_true_eq_false, ↓reduceIte]
    constructor
    · rintro ⟨t, ht⟩
      have ht_ne : t ≠ [] := by
        rintro rfl
        rw [List.nil_append] at ht
        exact head_baseExpansion_ne_zero hp hm ((by simp [ht] :
          (baseExpansion p m).head (baseExpansion_ne_nil p m) = w.head hw).trans hhead)
      have ht_head : t.head ht_ne ≠ 0 := by
        have hhead_eq : (baseExpansion p m).head (baseExpansion_ne_nil p m) = t.head ht_ne := by
          cases t with
          | nil => exact False.elim (ht_ne rfl)
          | cons d u => simp [← ht]
        rw [← hhead_eq]; exact head_baseExpansion_ne_zero hp hm
      have ht_val_pos : 0 < wordValue t := by
        cases t with
        | nil => exact False.elim (ht_ne rfl)
        | cons d u =>
          rw [wordValue_cons]
          exact Nat.add_pos_left (Nat.mul_pos
            (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (by simpa using ht_head)))
            (pow_pos (NeZero.pos p) u.length)) _
      have hm_val : m = wordValue t * p ^ w.length + wordValue w := by
        have hv := congrArg wordValue ht
        rw [wordValue_baseExpansion hp m, wordValue_append] at hv
        exact hv.symm
      refine ⟨?_, ?_⟩
      · have h1 : 1 * p ^ w.length ≤ wordValue t * p ^ w.length :=
          Nat.mul_le_mul_right _ ht_val_pos
        omega
      · rw [hm_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
    · rintro ⟨hle, hmod⟩
      have hr_eq : r = wordValue w := hmod
      have hq_pos : 0 < q := by
        have : p ^ w.length ≤ m := by omega
        exact Nat.div_pos this hL_pos
      rw [hm_eq, hr_eq, baseExpansion_mul_pow_add hp hq_pos hw_lt, paddedWord_wordValue hp w]
      exact ⟨baseExpansion p q, rfl⟩

private def normBlockCountMod (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) : ZMod p :=
  if n = 0 then 0 else blockCountMod p w n

private noncomputable def normBlockPowerSeries (p : ℕ) [NeZero p] (w : List (Fin p)) :
    PowerSeries (ZMod p) :=
  PowerSeries.mk (normBlockCountMod p w)

private lemma coeff_normBlockPowerSeries (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) :
    PowerSeries.coeff n (normBlockPowerSeries p w) = normBlockCountMod p w n := by
  rw [normBlockPowerSeries, PowerSeries.coeff_mk]

private lemma blockCountPowerSeries_eq_normBlockPowerSeries {p : ℕ} [NeZero p]
    {w : List (Fin p)} (hw : w ≠ []) :
    blockCountPowerSeries p w =
      normBlockPowerSeries p w + if w = [0] then 1 else 0 := by
  ext n
  rw [coeff_blockCountPowerSeries, map_add, coeff_normBlockPowerSeries, normBlockCountMod]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, zero_add, blockCountMod_zero hw]
    split_ifs <;> simp
  · simp only [hn, ↓reduceIte]
    split_ifs <;> simp [PowerSeries.coeff_one, hn]

private lemma threshold_pos {p : ℕ} [NeZero p] {w : List (Fin p)} (hw : w ≠ []) :
    0 < if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w := by
  have hp_pos : 0 < p := NeZero.pos p
  have hL_pos : 0 < p ^ w.length := pow_pos hp_pos w.length
  split_ifs with hhead
  · cases w with
    | nil => exact False.elim (hw rfl)
    | cons d u =>
      rw [wordValue_cons]
      exact Nat.add_pos_left (Nat.mul_pos
        (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (by simpa using hhead)))
        (pow_pos hp_pos u.length)) _
  · omega

private lemma eq_of_mod_eq_of_sub_lt {m M L : ℕ} (hMm : M ≤ m) (hsub : m - M < L)
    (hmod : m % L = M % L) : m = M := by
  have hdiv : L ∣ m - M := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 := Nat.div_add_mod m L
    have h2 := Nat.div_add_mod M L
    have hsub_eq : m - M = L * (m / L - M / L) := by
      rw [Nat.mul_sub_left_distrib]; omega
    rw [hsub_eq, Nat.mul_mod_right]
  have hzero : m - M = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hsub
  omega

private lemma normBlockCountMod_diff {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : w ≠ []) (m : ℕ) :
    normBlockCountMod p w (m / p) - normBlockCountMod p w m =
      if (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) ≤ m ∧
          m % p ^ w.length = wordValue w
      then -1 else 0 := by
  have hp_pos : 0 < p := NeZero.pos p
  have hM_pos : 0 < if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w :=
    threshold_pos hw
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · have hnot : ¬ ((if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) ≤ 0 ∧
        0 % p ^ w.length = wordValue w) := fun h ↦ by omega
    simp only [Nat.zero_div, sub_self]
    rw [ite_eq_right hnot]
  · simp only [← isSuffix_baseExpansion_iff hp hw hm_pos]
    by_cases hmp : m < p
    · have hdiv : m / p = 0 := Nat.div_eq_of_lt hmp
      simp only [normBlockCountMod, hdiv, ↓reduceIte, hm_pos.ne', zero_sub]
      let d : Fin p := ⟨m, hmp⟩
      have hbe : baseExpansion p m = [d] := baseExpansion_fin_val hp d
      rw [blockCountMod_def, blockCount_def, hbe]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hw)) with hgt | hlen
      · have hnsuf : ¬ (w <:+ [d]) := fun h ↦ by
          have := h.length_le; simp at this; omega
        rw [wordOccurrenceCount_eq_zero_of_length_lt (by simpa using hgt)]
        simp [hnsuf]
      · have hsuf_iff : w <:+ [d] ↔ [d] = w := by
          refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ h ▸ List.suffix_refl w⟩
          have ht_len : t.length = 0 := by
            have := congrArg List.length ht; simp at this; omega
          obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht_len
          simpa using ht.symm
        rw [wordOccurrenceCount_of_length_eq hw (by simpa using hlen)]
        simp only [hsuf_iff]
        split_ifs <;> simp
    · push Not at hmp
      have hdiv_pos : 0 < m / p := Nat.div_pos hmp hp_pos
      let d : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
      have hm_decomp : p * (m / p) + d.val = m := Nat.div_add_mod m p
      have hbe : baseExpansion p m = baseExpansion p (m / p) ++ [d] := by
        conv_lhs => rw [← hm_decomp]
        exact baseExpansion_mul_add_of_pos hp hdiv_pos d
      have hrec : blockCountMod p w m =
          blockCountMod p w (m / p) + if w <:+ baseExpansion p m then 1 else 0 := by
        conv_lhs => rw [← hm_decomp]
        rw [blockCountMod_mul_add_of_pos hp hw hdiv_pos d, ← hbe]
      simp only [normBlockCountMod, hdiv_pos.ne', hm_pos.ne', ↓reduceIte]
      rw [hrec]
      split_ifs <;> simp

private lemma coeff_geomSum_mul_pow_prime {p : ℕ} [Fact p.Prime] (f : PowerSeries (ZMod p))
    (m : ℕ) :
    PowerSeries.coeff m ((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
      f ^ p) = PowerSeries.coeff (m / p) f := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hexp : f ^ p = PowerSeries.expand p hp_pos.ne' f := by
    have h := FiniteField.PowerSeries.expand_card f
    simp only [hcard] at h
    exact h.symm
  rw [hexp, Finset.sum_mul, map_sum]
  have hrem_mem : m % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt m hp_pos)
  rw [Finset.sum_eq_single (m % p)]
  · rw [PowerSeries.coeff_X_pow_mul']
    have hle : m % p ≤ m := Nat.mod_le m p
    simp only [hle, ↓reduceIte]
    have hsub : m - m % p = p * (m / p) := by
      have := Nat.div_add_mod m p; omega
    rw [hsub, PowerSeries.coeff_expand_mul]
  · intro j hj hne
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_expand_of_not_dvd]
      intro hdvd
      have hj_lt : j < p := Finset.mem_range.mp hj
      obtain ⟨k, hk⟩ := hdvd
      have hm_eq : m = p * k + j := by omega
      have hmod : m % p = j := by
        rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      exact hne hmod.symm
    · rfl
  · intro hnot; exact False.elim (hnot hrem_mem)

private lemma normBlockPowerSeries_functional_eq {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) :
    ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ w.length) - 1) *
      ((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
        (normBlockPowerSeries p w) ^ p - normBlockPowerSeries p w) =
      (PowerSeries.X : PowerSeries (ZMod p)) ^
        (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hw_lt : wordValue w < p ^ w.length := wordValue_lt_pow p w
  let L : ℕ := p ^ w.length
  let M : ℕ := if w.head hw ≠ 0 then wordValue w else L + wordValue w
  let H : PowerSeries (ZMod p) :=
    (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
      (normBlockPowerSeries p w) ^ p - normBlockPowerSeries p w
  have hH_coeff : ∀ m : ℕ, PowerSeries.coeff m H =
      if M ≤ m ∧ m % L = wordValue w then -1 else 0 := fun m ↦ by
    dsimp only [H]
    rw [map_sub, coeff_geomSum_mul_pow_prime, coeff_normBlockPowerSeries,
      coeff_normBlockPowerSeries, normBlockCountMod_diff hp2 hw m]
  have hM_mod : M % L = wordValue w := by
    dsimp only [M, L]
    split_ifs
    · exact Nat.mod_eq_of_lt hw_lt
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hw_lt]
  ext m
  change PowerSeries.coeff m (((PowerSeries.X : PowerSeries (ZMod p)) ^ L - 1) * H) =
    PowerSeries.coeff m ((PowerSeries.X : PowerSeries (ZMod p)) ^ M)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', hH_coeff m, PowerSeries.coeff_X_pow]
  by_cases hLm : L ≤ m
  · simp only [hLm, ↓reduceIte, hH_coeff (m - L)]
    have hmod_sub : (m - L) % L = m % L := by
      conv_rhs => rw [← Nat.sub_add_cancel hLm, Nat.add_mod_right]
    rw [hmod_sub]
    by_cases hmod : m % L = wordValue w
    · simp only [hmod, and_true]
      by_cases hMm : M ≤ m
      · by_cases hMLm : M ≤ m - L
        · have hne : m ≠ M := by omega
          simp [hMm, hMLm, hne]
        · have heq : m = M := eq_of_mod_eq_of_sub_lt hMm (by omega) (hmod.trans hM_mod.symm)
          rw [ite_eq_right hMLm, ite_eq_left hMm, ite_eq_left heq]; ring
      · have hMLm : ¬ M ≤ m - L := by omega
        have hne : m ≠ M := by omega
        rw [ite_eq_right hMLm, ite_eq_right hMm, ite_eq_right hne, sub_self]
    · have hne : m ≠ M := fun heq ↦ hmod (heq ▸ hM_mod)
      simp [hmod, hne]
  · simp only [hLm, ↓reduceIte, zero_sub]
    by_cases hmod : m % L = wordValue w
    · by_cases hMm : M ≤ m
      · have heq : m = M := eq_of_mod_eq_of_sub_lt hMm (by omega) (hmod.trans hM_mod.symm)
        rw [ite_eq_left ⟨hMm, hmod⟩, ite_eq_left heq, neg_neg]
      · have hne : m ≠ M := by omega
        rw [ite_eq_right (fun h ↦ hMm h.1), ite_eq_right hne, neg_zero]
    · have hne : m ≠ M := fun heq ↦ hmod (heq ▸ hM_mod)
      simp [hmod, hne]

/-- **General functional equation in `PowerSeries (ZMod p)`**: for every prime `p` and every
nonempty word `w : List (Fin p)`, letting `f = blockCountPowerSeries p w`, the shifted series
`f - (if w = [0] then 1 else 0)` satisfies
`(X ^ p ^ |w| - 1) * ((∑_{j < p} X^j) * f^p - f - c_w) = X ^ M`, where `c_w = ∑_{j = 1}^{p-1} X^j`
if `w = [0]` and `0` otherwise, and `M = wordValue w` (if `w.head hw ≠ 0`) or
`p ^ |w| + wordValue w` (if `w.head hw = 0`). -/
theorem blockCountPowerSeries_functional_eq_general {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) :
    ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ w.length) - 1) *
      ((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
        (blockCountPowerSeries p w) ^ p - blockCountPowerSeries p w -
        if w = [0] then (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) - 1
        else 0) =
      (PowerSeries.X : PowerSeries (ZMod p)) ^
        (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) := by
  rw [blockCountPowerSeries_eq_normBlockPowerSeries hw]
  by_cases hw0 : w = [0]
  · simp only [hw0, ↓reduceIte]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hexp : ∀ f : PowerSeries (ZMod p), f ^ p = PowerSeries.expand p hp_pos.ne' f := fun f ↦ by
      have h := FiniteField.PowerSeries.expand_card f
      simp only [hcard] at h
      exact h.symm
    have hpow : (normBlockPowerSeries p [0] + (1 : PowerSeries (ZMod p))) ^ p =
        (normBlockPowerSeries p [0]) ^ p + 1 := by
      rw [hexp, map_add, map_one, ← hexp]
    rw [hpow]
    have hsimp :
        (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
          ((normBlockPowerSeries p [0]) ^ p + 1) - (normBlockPowerSeries p [0] + 1) -
          ((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) - 1) =
        (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
          (normBlockPowerSeries p [0]) ^ p - normBlockPowerSeries p [0] := by ring
    rw [hsimp]
    simpa [hw0] using normBlockPowerSeries_functional_eq hw
  · simp only [hw0, ↓reduceIte, add_zero, sub_zero]
    exact normBlockPowerSeries_functional_eq hw

/-- **Functional equation in `PowerSeries (ZMod p)` for `w ≠ [0]`**: for every prime `p` and every
nonempty word `w ≠ [0]`,
`(X ^ p ^ |w| - 1) * ((∑_{j < p} X^j) * f^p - f) = X ^ M`, where `M = wordValue w` if
`w.head hw ≠ 0` and `M = p ^ |w| + wordValue w` if `w.head hw = 0`. -/
theorem blockCountPowerSeries_functional_eq {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) (hw0 : w ≠ [0]) :
    ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ w.length) - 1) *
      ((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
        (blockCountPowerSeries p w) ^ p - blockCountPowerSeries p w) =
      (PowerSeries.X : PowerSeries (ZMod p)) ^
        (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) := by
  simpa [hw0] using blockCountPowerSeries_functional_eq_general hw

/-- Concrete counterexample showing that for `p = 2` and `w = [0]`, the unshifted functional
equation without the constant-term correction fails at degree `1`. -/
theorem not_blockCountPowerSeries_functional_eq_two_zero :
    ((PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 ^ ([0] : List (Fin 2)).length) - 1) *
      ((∑ j ∈ Finset.range 2, (PowerSeries.X : PowerSeries (ZMod 2)) ^ j) *
        (blockCountPowerSeries 2 [0]) ^ 2 - blockCountPowerSeries 2 [0]) ≠
      (PowerSeries.X : PowerSeries (ZMod 2)) ^
        (2 ^ ([0] : List (Fin 2)).length + wordValue ([0] : List (Fin 2))) := by
  intro h
  let X : PowerSeries (ZMod 2) := PowerSeries.X
  let f : PowerSeries (ZMod 2) := blockCountPowerSeries 2 [0]
  have hgen := blockCountPowerSeries_functional_eq_general (p := 2) (w := ([0] : List (Fin 2)))
    (by simp)
  have hsum : (∑ j ∈ Finset.range 2, X ^ j) = 1 + X := by
    simp [X, Finset.sum_range_succ]
  have hlen : ([0] : List (Fin 2)).length = 1 := rfl
  have hval : wordValue ([0] : List (Fin 2)) = 0 := by simp
  change (X ^ (2 ^ ([0] : List (Fin 2)).length) - 1) *
      ((∑ j ∈ Finset.range 2, X ^ j) * f ^ 2 - f) =
    X ^ (2 ^ ([0] : List (Fin 2)).length + wordValue ([0] : List (Fin 2))) at h
  change (X ^ (2 ^ ([0] : List (Fin 2)).length) - 1) *
      ((∑ j ∈ Finset.range 2, X ^ j) * f ^ 2 - f -
        if ([0] : List (Fin 2)) = [0] then (∑ j ∈ Finset.range 2, X ^ j) - 1 else 0) =
      X ^ (if ([0] : List (Fin 2)).head _ ≠ 0 then wordValue ([0] : List (Fin 2))
        else 2 ^ ([0] : List (Fin 2)).length + wordValue ([0] : List (Fin 2))) at hgen
  simp only [hlen, pow_one, hval, add_zero, ↓reduceIte, List.head_cons, ne_eq, not_true_eq_false,
    hsum, add_sub_cancel_left] at h hgen
  have hdeg1 : PowerSeries.coeff 1 ((X ^ 2 - 1) * ((1 + X) * f ^ 2 - f)) = -1 := by
    have hsplit : (X ^ 2 - 1) * ((1 + X) * f ^ 2 - f) =
        (X ^ 2 - 1) * ((1 + X) * f ^ 2 - f - X) + (X ^ 3 - X) := by ring
    rw [hsplit, hgen, map_add, map_sub]
    simp [X, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  have hcoeff := congrArg (PowerSeries.coeff 1) h
  rw [hdeg1] at hcoeff
  simp [X, PowerSeries.coeff_X_pow] at hcoeff

private lemma coe_ratFunc_X_pow_sub_one_ne_zero {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    ((RatFunc.X : RatFunc (ZMod p)) ^ k - 1 : RatFunc (ZMod p)) ≠ 0 := by
  intro h
  have hpoly : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.X ^ k - 1) = 0 := by
    simpa [map_sub, map_pow, map_one, RatFunc.algebraMap_X] using h
  have hz : (Polynomial.X : (ZMod p)[X]) ^ k - Polynomial.C 1 = 0 := by
    rw [map_one]
    exact (FaithfulSMul.algebraMap_injective (ZMod p)[X] (RatFunc (ZMod p))) (by simpa using hpoly)
  have hdeg := congrArg Polynomial.natDegree hz
  rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
  omega

private lemma coe_powerSeries_X_eq_ratFunc_X {p : ℕ} [Fact p.Prime] :
    ((PowerSeries.X : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) =
      ((RatFunc.X : RatFunc (ZMod p)) : LaurentSeries (ZMod p)) := by
  rw [PowerSeries.coe_X, RatFunc.coe_X]

private lemma coe_powerSeries_geomSum_eq_ratFunc {p : ℕ} [Fact p.Prime] :
    (((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j :
        PowerSeries (ZMod p)) : LaurentSeries (ZMod p))) =
      ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) := by
  have h1 : (((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j :
      PowerSeries (ZMod p)) : LaurentSeries (ZMod p))) =
      ∑ j ∈ Finset.range p,
        ((PowerSeries.X : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) ^ j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_pow]
  have h2 : ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j : RatFunc (ZMod p)) :
      LaurentSeries (ZMod p)) =
      ∑ j ∈ Finset.range p, ((RatFunc.X : RatFunc (ZMod p)) : LaurentSeries (ZMod p)) ^ j := by
    change algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
      (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_pow]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [coe_powerSeries_X_eq_ratFunc_X]

/-- **General functional equation in `LaurentSeries (ZMod p)`**: for every prime `p` and every
nonempty word `w : List (Fin p)`, in `LaurentSeries (ZMod p)` the series
`f = (blockCountPowerSeries p w : LaurentSeries (ZMod p))` satisfies
`(∑_{j < p} t^j) * f^p - f = (if w = [0] then ∑_{j < p} t^j - 1 else 0) + t^M / (t^(p^|w|) - 1)`.
-/
theorem blockCountPowerSeries_laurent_eq_general {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) :
    ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) * (blockCountPowerSeries p w : LaurentSeries (ZMod p)) ^ p -
      (blockCountPowerSeries p w : LaurentSeries (ZMod p)) =
      (((if w = [0] then (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1 else 0) +
        (RatFunc.X : RatFunc (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) /
        ((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1) : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) := by
  have hL_pos : 0 < p ^ w.length := pow_pos (Fact.out : p.Prime).pos w.length
  have hden_ne : ((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1 : RatFunc (ZMod p)) ≠ 0 :=
    coe_ratFunc_X_pow_sub_one_ne_zero hL_pos
  have hden_laur_ne :
      (((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1 : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) ≠ 0 := by
    change algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) _ ≠ 0
    exact map_ne_zero_of_mem_nonZeroDivisors _
      (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).injective
      (mem_nonZeroDivisors_of_ne_zero hden_ne)
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p))
    (blockCountPowerSeries_functional_eq_general hw)
  have hfactor :
      (HahnSeries.ofPowerSeries ℤ (ZMod p))
        ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ w.length) - 1) =
      (((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1 : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) := by
    rw [map_sub, map_pow, map_one]
    change ((PowerSeries.X : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) ^ (p ^ w.length) - 1 =
      algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
        ((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1)
    rw [map_sub, map_pow, map_one, coe_powerSeries_X_eq_ratFunc_X]
  have hrhs :
      (HahnSeries.ofPowerSeries ℤ (ZMod p))
        ((PowerSeries.X : PowerSeries (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w)) =
      (((RatFunc.X : RatFunc (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) :
        RatFunc (ZMod p)) : LaurentSeries (ZMod p)) := by
    rw [map_pow]
    change ((PowerSeries.X : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) ^ _ =
      algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
        ((RatFunc.X : RatFunc (ZMod p)) ^ _)
    rw [map_pow, coe_powerSeries_X_eq_ratFunc_X]
  have hshift :
      (HahnSeries.ofPowerSeries ℤ (ZMod p))
        (if w = [0] then (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) - 1
          else 0) =
      ((if w = [0] then (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1 else 0 :
        RatFunc (ZMod p)) : LaurentSeries (ZMod p)) := by
    split_ifs with hw0
    · rw [map_sub, map_one]
      change (((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j :
        PowerSeries (ZMod p)) : LaurentSeries (ZMod p))) - 1 =
        algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
          ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1)
      rw [map_sub, map_one, coe_powerSeries_geomSum_eq_ratFunc]
    · rw [map_zero]; exact (map_zero (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)))).symm
  rw [map_mul, hfactor, hrhs] at hps
  have hmid :
      HahnSeries.ofPowerSeries ℤ (ZMod p)
        ((∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) *
          (blockCountPowerSeries p w) ^ p - blockCountPowerSeries p w -
          if w = [0] then (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) - 1
          else 0) =
      ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j : RatFunc (ZMod p)) :
          LaurentSeries (ZMod p)) * (blockCountPowerSeries p w : LaurentSeries (ZMod p)) ^ p -
        (blockCountPowerSeries p w : LaurentSeries (ZMod p)) -
        ((if w = [0] then (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1 else 0 :
          RatFunc (ZMod p)) : LaurentSeries (ZMod p)) := by
    rw [map_sub, map_sub, map_mul, map_pow, hshift, coe_powerSeries_geomSum_eq_ratFunc]
  rw [hmid] at hps
  have hdiv :
      ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j : RatFunc (ZMod p)) :
          LaurentSeries (ZMod p)) * (blockCountPowerSeries p w : LaurentSeries (ZMod p)) ^ p -
        (blockCountPowerSeries p w : LaurentSeries (ZMod p)) -
        ((if w = [0] then (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1 else 0 :
          RatFunc (ZMod p)) : LaurentSeries (ZMod p)) =
      (((RatFunc.X : RatFunc (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) :
        RatFunc (ZMod p)) : LaurentSeries (ZMod p)) /
        (((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1 : RatFunc (ZMod p)) :
          LaurentSeries (ZMod p)) := by
    exact eq_div_of_mul_eq hden_laur_ne (by rw [mul_comm]; exact hps)
  have hcoe_add_div :
      (((if w = [0] then (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1 else 0) +
        (RatFunc.X : RatFunc (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) /
        ((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1) : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) =
      ((if w = [0] then (∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j) - 1 else 0 :
          RatFunc (ZMod p)) : LaurentSeries (ZMod p)) +
      (((RatFunc.X : RatFunc (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) :
        RatFunc (ZMod p)) : LaurentSeries (ZMod p)) /
        (((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1 : RatFunc (ZMod p)) :
          LaurentSeries (ZMod p)) := by
    change algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) _ = _
    rw [map_add, map_div₀]
  rw [hcoe_add_div, ← hdiv]; ring

/-- **Functional equation in `LaurentSeries (ZMod p)` for `w ≠ [0]`**: for every prime `p` and
every nonempty word `w ≠ [0]`,
`(∑_{j < p} t^j) * f^p - f = t^M / (t^(p^|w|) - 1)` in `LaurentSeries (ZMod p)`, where
`M = wordValue w` if `w.head hw ≠ 0` and `M = p ^ |w| + wordValue w` if `w.head hw = 0`. -/
theorem blockCountPowerSeries_laurent_eq {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) (hw0 : w ≠ [0]) :
    ((∑ j ∈ Finset.range p, (RatFunc.X : RatFunc (ZMod p)) ^ j : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) * (blockCountPowerSeries p w : LaurentSeries (ZMod p)) ^ p -
      (blockCountPowerSeries p w : LaurentSeries (ZMod p)) =
      (((RatFunc.X : RatFunc (ZMod p)) ^
          (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w) /
        ((RatFunc.X : RatFunc (ZMod p)) ^ (p ^ w.length) - 1) : RatFunc (ZMod p)) :
        LaurentSeries (ZMod p)) := by
  simpa [hw0] using blockCountPowerSeries_laurent_eq_general hw

end FunctionalEquation

/-! ### 3. Eisenstein and Artin–Schreier Irreducibility and Exact Degree `p` -/

section EisensteinAndDegree

private lemma X_sub_one_pow_prime_sub_one {p : ℕ} [Fact p.Prime] :
    ((Polynomial.X - 1 : (ZMod p)[X]) ^ (p - 1)) =
      ∑ j ∈ Finset.range p, (Polynomial.X : (ZMod p)[X]) ^ j := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hu_ne : (Polynomial.X - 1 : (ZMod p)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  apply mul_left_cancel₀ hu_ne
  rw [← pow_succ', Nat.sub_add_cancel hp_pos, sub_pow_char, one_pow, mul_comm, geom_sum_mul]

private lemma X_sub_one_pow_prime_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((Polynomial.X - 1 : (ZMod p)[X]) ^ (p ^ k)) =
      (Polynomial.X : (ZMod p)[X]) ^ (p ^ k) - 1 := by
  rw [sub_pow_char_pow, one_pow]

private noncomputable def rescaledEisensteinPoly (p : ℕ) [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) : Polynomial ((ZMod p)[X]) :=
  let u : (ZMod p)[X] := Polynomial.X - 1
  let M : ℕ := if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w
  Polynomial.X ^ p - Polynomial.C (u ^ ((p - 1) * p ^ (w.length - 1))) * Polynomial.X -
    Polynomial.C (u * (Polynomial.X : (ZMod p)[X]) ^ M)

private lemma rescaledEisensteinPoly_monic_and_degree {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) :
    (rescaledEisensteinPoly p hw).Monic ∧ (rescaledEisensteinPoly p hw).natDegree = p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let a : (ZMod p)[X] := (Polynomial.X - 1 : (ZMod p)[X]) ^ ((p - 1) * p ^ (w.length - 1))
  let b : (ZMod p)[X] := (Polynomial.X - 1 : (ZMod p)[X]) *
    (Polynomial.X : (ZMod p)[X]) ^
      (if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w)
  have hlt₁ : (Polynomial.C a * Polynomial.X).degree <
      ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p).degree := by
    rw [Polynomial.degree_X_pow]
    calc (Polynomial.C a * Polynomial.X).degree
        ≤ (Polynomial.C a).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ < (p : WithBot ℕ) := by norm_cast
  have hmon₁ : ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p -
      Polynomial.C a * Polynomial.X).Monic :=
    (Polynomial.monic_X_pow p).sub_of_left hlt₁
  have hdeg₁ : ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p -
      Polynomial.C a * Polynomial.X).degree = (p : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt₁, Polynomial.degree_X_pow]
  have hlt₂ : (Polynomial.C b).degree <
      ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p - Polynomial.C a * Polynomial.X).degree := by
    rw [hdeg₁]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast; omega)
  have hdeg : (rescaledEisensteinPoly p hw).degree = (p : WithBot ℕ) := by
    change ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p -
      Polynomial.C a * Polynomial.X - Polynomial.C b).degree = (p : WithBot ℕ)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt₂, hdeg₁]
  exact ⟨hmon₁.sub_of_left hlt₂, Polynomial.natDegree_eq_of_degree_eq_some hdeg⟩

private lemma rescaledEisensteinPoly_monic {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) : (rescaledEisensteinPoly p hw).Monic :=
  (rescaledEisensteinPoly_monic_and_degree hw).1

private lemma rescaledEisensteinPoly_natDegree {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) : (rescaledEisensteinPoly p hw).natDegree = p :=
  (rescaledEisensteinPoly_monic_and_degree hw).2

private lemma rescaledEisensteinPoly_irreducible {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) : Irreducible (rescaledEisensteinPoly p hw) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let u : (ZMod p)[X] := Polynomial.X - 1
  let M : ℕ := if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w
  let 𝓟 : Ideal (ZMod p)[X] := Ideal.span {u}
  have hu_prime : Prime u := by
    simpa [u] using Polynomial.prime_X_sub_C (1 : ZMod p)
  have h𝓟_prime : 𝓟.IsPrime := Ideal.isPrime_span_singleton_of_prime hu_prime
  have hmon : (rescaledEisensteinPoly p hw).Monic := rescaledEisensteinPoly_monic hw
  have hdeg : (rescaledEisensteinPoly p hw).natDegree = p := rescaledEisensteinPoly_natDegree hw
  have hEis : (rescaledEisensteinPoly p hw).IsEisensteinAt 𝓟 := by
    refine hmon.isEisensteinAt_of_mem_of_notMem h𝓟_prime.ne_top ?_ ?_
    · intro n hn
      rw [hdeg] at hn
      dsimp only [rescaledEisensteinPoly]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right hn.ne, zero_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [↓reduceIte, zero_ne_one, neg_zero, zero_sub, neg_mem_iff]
        exact Ideal.mul_mem_right _ 𝓟 (Ideal.subset_span (Set.mem_singleton u))
      · simp only [hn0, ↓reduceIte, sub_zero, neg_mem_iff]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp only [↓reduceIte]
          have hexp_pos : 0 < (p - 1) * p ^ (w.length - 1) :=
            Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _)
          exact Ideal.pow_mem_of_mem 𝓟 (Ideal.subset_span (Set.mem_singleton u)) _ hexp_pos
        · simp only [hn1, ↓reduceIte]
          exact Ideal.zero_mem 𝓟
    · dsimp only [rescaledEisensteinPoly]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (by omega : 0 ≠ p), zero_sub, Polynomial.coeff_C_mul_X,
        ite_eq_right (by decide : 0 ≠ 1), neg_zero, zero_sub, Polynomial.coeff_C_zero, neg_mem_iff]
      intro hmem
      have hsq : 𝓟 ^ 2 = Ideal.span {u ^ 2} := by
        simp [𝓟, Ideal.span_singleton_pow]
      rw [hsq, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : u * (Polynomial.X : (ZMod p)[X]) ^ M = u * (u * q) := by
        rw [sq, mul_assoc] at hq
        exact hq
      have hdvd : u ∣ (Polynomial.X : (ZMod p)[X]) ^ M :=
        ⟨q, mul_left_cancel₀ hu_prime.ne_zero hq'⟩
      obtain ⟨r, hr⟩ := hdvd
      have hev := congrArg (Polynomial.eval (1 : ZMod p)) hr
      simp only [u, Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, sub_self, zero_mul] at hev
      exact one_ne_zero hev
  exact hEis.irreducible h𝓟_prime hmon.isPrimitive (by omega)

private lemma aeval_rescaled_normBlockPowerSeries {p : ℕ} [Fact p.Prime] {w : List (Fin p)}
    (hw : w ≠ []) :
    let u : (ZMod p)[X] := Polynomial.X - 1
    let g : PowerSeries (ZMod p) :=
      algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) (u ^ (p ^ (w.length - 1) + 1)) *
        normBlockPowerSeries p w
    Polynomial.aeval g (rescaledEisensteinPoly p hw) = 0 := by
  intro u g
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hk_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
  let M : ℕ := if w.head hw ≠ 0 then wordValue w else p ^ w.length + wordValue w
  let φ : (ZMod p)[X] →+* PowerSeries (ZMod p) := algebraMap (ZMod p)[X] (PowerSeries (ZMod p))
  have hφ_X : φ Polynomial.X = PowerSeries.X := by
    change Polynomial.coeToPowerSeries.algHom (ZMod p) Polynomial.X = PowerSeries.X
    simp [Polynomial.coeToPowerSeries.algHom_apply]
  have hφ_geom : φ (u ^ (p - 1)) =
      ∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j := by
    rw [X_sub_one_pow_prime_sub_one, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, hφ_X]
  have hφ_pow : φ (u ^ (p ^ w.length)) =
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ w.length) - 1 := by
    rw [X_sub_one_pow_prime_pow, map_sub, map_pow, map_one, hφ_X]
  have hpow_k : p * p ^ (w.length - 1) = p ^ w.length := by
    rw [← pow_succ', Nat.sub_add_cancel hk_pos]
  have hexp₁ : (p ^ (w.length - 1) + 1) * p = p ^ w.length + 1 + (p - 1) := by
    have : (p ^ (w.length - 1) + 1) * p = p * p ^ (w.length - 1) + p := by ring
    rw [this, hpow_k]; omega
  have hexp₂ : (p - 1) * p ^ (w.length - 1) + (p ^ (w.length - 1) + 1) = p ^ w.length + 1 := by
    have : (p - 1) * p ^ (w.length - 1) + p ^ (w.length - 1) = p * p ^ (w.length - 1) := by
      have h1 : 1 ≤ p := hp_pos
      calc (p - 1) * p ^ (w.length - 1) + p ^ (w.length - 1)
          = (p - 1 + 1) * p ^ (w.length - 1) := by ring
        _ = p * p ^ (w.length - 1) := by rw [Nat.sub_add_cancel h1]
    rw [← add_assoc, this, hpow_k]
  have hcalc : g ^ p - φ (u ^ ((p - 1) * p ^ (w.length - 1))) * g =
      φ (u * (Polynomial.X : (ZMod p)[X]) ^ M) := by
    dsimp only [g]
    rw [mul_pow, ← map_pow, ← pow_mul, hexp₁, ← mul_assoc, ← map_mul, ← pow_add, hexp₂]
    have hfact : φ (u ^ (p ^ w.length + 1 + (p - 1))) * (normBlockPowerSeries p w) ^ p -
        φ (u ^ (p ^ w.length + 1)) * normBlockPowerSeries p w =
        φ u * (φ (u ^ (p ^ w.length)) *
          (φ (u ^ (p - 1)) * (normBlockPowerSeries p w) ^ p - normBlockPowerSeries p w)) := by
      simp only [pow_add, pow_one, map_mul]; ring
    rw [hfact, hφ_pow, hφ_geom, normBlockPowerSeries_functional_eq hw, map_mul, map_pow, hφ_X]
  dsimp only [rescaledEisensteinPoly]
  rw [map_sub, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C]
  exact sub_eq_zero.mpr hcalc

private def isPosPrimePowBool (p m : ℕ) : Bool :=
  (List.range (m + 1)).any fun k ↦ decide (1 ≤ k ∧ m = p ^ k)

private lemma isPosPrimePowBool_eq_true_iff {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    isPosPrimePowBool p m = true ↔ ∃ k : ℕ, 1 ≤ k ∧ m = p ^ k := by
  simp only [isPosPrimePowBool, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk, hm⟩ ↦ ?_⟩
  have hle : ∀ j : ℕ, j ≤ p ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc j + 1 ≤ p ^ j + p ^ j := Nat.add_le_add ih (pow_pos (Nat.zero_lt_of_lt hp) j)
        _ = 2 * p ^ j := (two_mul (p ^ j)).symm
        _ ≤ p * p ^ j := Nat.mul_le_mul_right (p ^ j) hp
        _ = p ^ (j + 1) := (pow_succ' p j).symm
  have := hle k
  exact ⟨k, by omega, hk, hm⟩

private lemma blockCount_nil_succ {p : ℕ} [NeZero p] (hp : 2 ≤ p) (n : ℕ) :
    blockCount p [] (n + 1) =
      blockCount p [] n + if isPosPrimePowBool p (n + 1) then 1 else 0 := by
  classical
  rw [if_congr (isPosPrimePowBool_eq_true_iff hp (n + 1)) rfl rfl]
  have hp1 : 1 < p := hp
  simp only [blockCount_def, InfiniteWord.wordOccurrenceCount_nil]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · have hno : ¬ ∃ k : ℕ, 1 ≤ k ∧ 1 = p ^ k := fun ⟨k, hk, heq⟩ ↦ by
      have hp_le : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
      rw [pow_one] at hp_le; omega
    rw [zero_add, baseExpansion_fin_val hp ⟨1, hp1⟩, baseExpansion_zero, ite_eq_right hno]
    rfl
  · rw [length_baseExpansion_of_pos (Nat.succ_pos n), length_baseExpansion_of_pos hn_pos]
    let k : ℕ := (Nat.digits p n).length
    have hk : 1 ≤ k := List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hn_pos.ne')
    have hn_lt : n < p ^ k := (Nat.digits_length_le_iff hp n).mp le_rfl
    have : p ^ (k - 1) ≤ n := Nat.le_of_not_lt fun h ↦ by
      have := (Nat.digits_length_le_iff hp n).mpr h; omega
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn_lt) with hlt | heq
    · have : (Nat.digits p (n + 1)).length ≤ k := (Nat.digits_length_le_iff hp _).mpr hlt
      have : ¬ (Nat.digits p (n + 1)).length ≤ k - 1 := fun h ↦ by
        have := (Nat.digits_length_le_iff hp _).mp h; omega
      have hno : ¬ ∃ j : ℕ, 1 ≤ j ∧ n + 1 = p ^ j := fun ⟨j, _, hj⟩ ↦ by
        have := (Nat.pow_lt_pow_iff_right hp1).mp (by omega : p ^ (k - 1) < p ^ j)
        have := (Nat.pow_lt_pow_iff_right hp1).mp (by omega : p ^ j < p ^ k)
        omega
      rw [ite_eq_right hno]; change (Nat.digits p (n + 1)).length = k + 0; omega
    · have hn1 : n + 1 = p ^ k := heq
      have hyes : ∃ j : ℕ, 1 ≤ j ∧ n + 1 = p ^ j := ⟨k, hk, hn1⟩
      have hlt2 : p ^ k < p ^ (k + 1) := (Nat.pow_lt_pow_iff_right hp1).mpr (Nat.lt_succ_self k)
      have : (Nat.digits p (n + 1)).length ≤ k + 1 :=
        (Nat.digits_length_le_iff hp _).mpr (hn1.symm ▸ hlt2)
      have : ¬ (Nat.digits p (n + 1)).length ≤ k := fun h ↦ by
        have := (Nat.digits_length_le_iff hp _).mp h; omega
      rw [ite_eq_left hyes]; change (Nat.digits p (n + 1)).length = k + 1; omega

private noncomputable def lacunaryPowSeries (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n ↦ if isPosPrimePowBool p n then 1 else 0

private lemma coeff_lacunaryPowSeries (p m : ℕ) :
    PowerSeries.coeff m (lacunaryPowSeries p) =
      if isPosPrimePowBool p m then 1 else 0 := by
  rw [lacunaryPowSeries, PowerSeries.coeff_mk]

private lemma one_sub_X_mul_blockCountPowerSeries_nil {p : ℕ} [Fact p.Prime] :
    (1 - (PowerSeries.X : PowerSeries (ZMod p))) * blockCountPowerSeries p [] =
      1 + lacunaryPowSeries p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  ext m
  rw [sub_mul, one_mul, ← pow_one (PowerSeries.X : PowerSeries (ZMod p)), map_sub, map_add,
    PowerSeries.coeff_X_pow_mul', coeff_blockCountPowerSeries, coeff_lacunaryPowSeries,
    PowerSeries.coeff_one]
  rcases m with _ | n
  · simp [isPosPrimePowBool, blockCountMod_def, blockCount_def]
  · simp only [Nat.le_add_left 1 n, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, zero_add,
      coeff_blockCountPowerSeries, blockCountMod_def, blockCount_nil_succ hp2 n, Nat.cast_add]
    split_ifs <;> simp

private lemma lacunaryPowSeries_pow_prime {p : ℕ} [Fact p.Prime] :
    (lacunaryPowSeries p) ^ p =
      lacunaryPowSeries p - (PowerSeries.X : PowerSeries (ZMod p)) ^ p := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hexp : (lacunaryPowSeries p) ^ p =
      PowerSeries.expand p hp_pos.ne' (lacunaryPowSeries p) := by
    simpa only [ZMod.card p] using (FiniteField.PowerSeries.expand_card (lacunaryPowSeries p)).symm
  ext m
  rw [hexp, map_sub, coeff_lacunaryPowSeries,
    if_congr (isPosPrimePowBool_eq_true_iff hp2 m) rfl rfl, PowerSeries.coeff_X_pow]
  by_cases hdvd : p ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul, coeff_lacunaryPowSeries,
      if_congr (isPosPrimePowBool_eq_true_iff hp2 q) rfl rfl]
    have hiff : (∃ k : ℕ, 1 ≤ k ∧ q = p ^ k) ↔
        (∃ j : ℕ, 1 ≤ j ∧ p * q = p ^ j) ∧ p * q ≠ p := by
      refine ⟨fun ⟨k, hk, hq⟩ ↦ ?_, fun ⟨⟨j, hj, hj_eq⟩, hne⟩ ↦ ?_⟩
      · subst hq
        have hpow : p * p ^ k = p ^ (k + 1) := (pow_succ' p k).symm
        have hlt : p ^ 1 < p ^ (k + 1) := (Nat.pow_lt_pow_iff_right hp1).mpr (by omega)
        exact ⟨⟨k + 1, by omega, hpow⟩, by rw [pow_one] at hlt; omega⟩
      · rcases eq_or_lt_of_le hj with rfl | _
        · rw [pow_one] at hj_eq; exact False.elim (hne hj_eq)
        · refine ⟨j - 1, by omega, Nat.mul_left_cancel hp_pos ?_⟩
          rw [hj_eq]; conv_rhs => rw [← pow_succ', Nat.sub_add_cancel hj]
    by_cases hpq : p * q = p
    · have hyes : ∃ j : ℕ, 1 ≤ j ∧ p = p ^ j := ⟨1, le_rfl, (pow_one p).symm⟩
      simp [hiff, hpq, hyes]
    · by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ p * q = p ^ j <;> simp [hiff, hpq, hex]
  · rw [PowerSeries.coeff_expand_of_not_dvd]
    · have hne : m ≠ p := fun h ↦ hdvd (h ▸ dvd_rfl)
      have hno : ¬ ∃ j : ℕ, 1 ≤ j ∧ m = p ^ j := fun ⟨j, hj, hm⟩ ↦
        hdvd (hm ▸ dvd_pow_self p (by omega))
      simp [hne, hno]
    · exact hdvd

private noncomputable def artinSchreierNilPoly (p : ℕ) : Polynomial ((ZMod p)[X]) :=
  Polynomial.X ^ p - Polynomial.X + Polynomial.C Polynomial.X

private noncomputable def nilRescaledPowerSeries (p : ℕ) [NeZero p] : PowerSeries (ZMod p) :=
  algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) (1 - Polynomial.X) *
    (blockCountPowerSeries p [] - 1)

private lemma aeval_nilRescaledPowerSeries {p : ℕ} [Fact p.Prime] :
    Polynomial.aeval (nilRescaledPowerSeries p) (artinSchreierNilPoly p) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let φ : (ZMod p)[X] →+* PowerSeries (ZMod p) := algebraMap (ZMod p)[X] (PowerSeries (ZMod p))
  have hφ_X : φ Polynomial.X = PowerSeries.X := by
    change Polynomial.coeToPowerSeries.algHom (ZMod p) Polynomial.X = PowerSeries.X
    simp [Polynomial.coeToPowerSeries.algHom_apply]
  have hz : nilRescaledPowerSeries p = lacunaryPowSeries p + PowerSeries.X := by
    dsimp only [nilRescaledPowerSeries]
    change φ (1 - Polynomial.X) * (blockCountPowerSeries p [] - 1) = _
    rw [map_sub, map_one, hφ_X, mul_sub, mul_one, one_sub_X_mul_blockCountPowerSeries_nil]
    ring
  have hexp : ∀ g : PowerSeries (ZMod p), g ^ p = PowerSeries.expand p hp_pos.ne' g := fun g ↦ by
    simpa only [ZMod.card p] using (FiniteField.PowerSeries.expand_card g).symm
  have hz_pow : (lacunaryPowSeries p + (PowerSeries.X : PowerSeries (ZMod p))) ^ p =
      (lacunaryPowSeries p) ^ p + (PowerSeries.X : PowerSeries (ZMod p)) ^ p := by
    rw [hexp, map_add, ← hexp, ← hexp]
  dsimp only [artinSchreierNilPoly]
  rw [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change (nilRescaledPowerSeries p) ^ p - nilRescaledPowerSeries p + φ Polynomial.X = 0
  rw [hz, hφ_X, hz_pow, lacunaryPowSeries_pow_prime]
  ring

private lemma artinSchreierNilPoly_monic_and_degree {p : ℕ} [Fact p.Prime] :
    (artinSchreierNilPoly p).Monic ∧ (artinSchreierNilPoly p).natDegree = p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt₁ : (Polynomial.X : Polynomial ((ZMod p)[X])).degree <
      ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]; norm_cast
  have hmon₁ : ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p - Polynomial.X).Monic :=
    (Polynomial.monic_X_pow p).sub_of_left hlt₁
  have hdeg₁ : ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p - Polynomial.X).degree =
      (p : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt₁, Polynomial.degree_X_pow]
  have hlt₂ : (Polynomial.C (Polynomial.X : (ZMod p)[X])).degree <
      ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p - Polynomial.X).degree := by
    rw [hdeg₁]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast; omega)
  have hdeg : (artinSchreierNilPoly p).degree = (p : WithBot ℕ) := by
    change ((Polynomial.X : Polynomial ((ZMod p)[X])) ^ p - Polynomial.X +
      Polynomial.C Polynomial.X).degree = (p : WithBot ℕ)
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt₂, hdeg₁]
  exact ⟨hmon₁.add_of_left hlt₂, Polynomial.natDegree_eq_of_degree_eq_some hdeg⟩

private lemma artinSchreierNilPoly_irreducible {p : ℕ} [Fact p.Prime] :
    Irreducible (artinSchreierNilPoly p) := by
  have hswap : Polynomial.Bivariate.swap (R := ZMod p) (artinSchreierNilPoly p) =
      Polynomial.X - Polynomial.C ((Polynomial.X : (ZMod p)[X]) - Polynomial.X ^ p) := by
    dsimp only [artinSchreierNilPoly]
    rw [map_add, map_sub, map_pow, Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_X]
    simp only [map_sub, map_pow]
    ring
  have hirr : Irreducible (Polynomial.Bivariate.swap (R := ZMod p) (artinSchreierNilPoly p)) := by
    rw [hswap]
    exact (Polynomial.prime_X_sub_C
      ((Polynomial.X : (ZMod p)[X]) - Polynomial.X ^ p)).irreducible
  exact (MulEquiv.irreducible_iff (Polynomial.Bivariate.swap (R := ZMod p))).mp hirr

private lemma one_sub_X_ne_zero (p : ℕ) [Fact p.Prime] :
    (1 - Polynomial.X : (ZMod p)[X]) ≠ 0 := by
  have h : (1 - Polynomial.X : (ZMod p)[X]) = -(Polynomial.X - 1) := by ring
  rw [h, neg_ne_zero]
  exact Polynomial.X_sub_C_ne_zero 1

private lemma exists_irreducible_rescaled_poly {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    ∃ (P : Polynomial ((ZMod p)[X])) (s c : (ZMod p)[X]),
      P.Monic ∧ P.natDegree = p ∧ Irreducible P ∧ s ≠ 0 ∧
        Polynomial.aeval
          (algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) s *
            (blockCountPowerSeries p w - algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) c)) P =
          0 := by
  rcases eq_or_ne w [] with rfl | hw
  · refine ⟨artinSchreierNilPoly p, 1 - Polynomial.X, 1, artinSchreierNilPoly_monic_and_degree.1,
      artinSchreierNilPoly_monic_and_degree.2, artinSchreierNilPoly_irreducible,
      one_sub_X_ne_zero p, ?_⟩
    rw [map_one]
    exact aeval_nilRescaledPowerSeries
  · let u : (ZMod p)[X] := Polynomial.X - 1
    let k : ℕ := p ^ (w.length - 1) + 1
    refine ⟨rescaledEisensteinPoly p hw, u ^ k, if w = [0] then 1 else 0,
      rescaledEisensteinPoly_monic hw, rescaledEisensteinPoly_natDegree hw,
      rescaledEisensteinPoly_irreducible hw, pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1), ?_⟩
    have hsub : blockCountPowerSeries p w -
        algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) (if w = [0] then 1 else 0) =
        normBlockPowerSeries p w := by
      rw [blockCountPowerSeries_eq_normBlockPowerSeries hw]
      split_ifs <;> simp
    rw [hsub]
    exact aeval_rescaled_normBlockPowerSeries hw

private lemma exists_irreducible_laurent_poly {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    ∃ (Prat : Polynomial (RatFunc (ZMod p))) (gL : LaurentSeries (ZMod p)),
      Prat.Monic ∧ Prat.natDegree = p ∧ Irreducible Prat ∧
        Polynomial.aeval gL Prat = 0 ∧
        IntermediateField.adjoin (RatFunc (ZMod p))
          {(blockCountPowerSeries p w : LaurentSeries (ZMod p))} =
          IntermediateField.adjoin (RatFunc (ZMod p)) {gL} ∧
        IsIntegral (RatFunc (ZMod p))
          (blockCountPowerSeries p w : LaurentSeries (ZMod p)) := by
  obtain ⟨P, s, c, hP_mon, hP_deg, hP_irr, hs_ne, haeval⟩ := exists_irreducible_rescaled_poly w
  let sRat : RatFunc (ZMod p) := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) s
  let cRat : RatFunc (ZMod p) := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) c
  have hsRat_ne : sRat ≠ 0 := by
    intro h
    dsimp only [sRat] at h
    exact hs_ne
      ((FaithfulSMul.algebraMap_injective (ZMod p)[X] (RatFunc (ZMod p))) (by simpa using h))
  let g : PowerSeries (ZMod p) :=
    algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) s *
      (blockCountPowerSeries p w - algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) c)
  let gL : LaurentSeries (ZMod p) :=
    algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) sRat *
      ((blockCountPowerSeries p w : LaurentSeries (ZMod p)) -
        algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) cRat)
  let ψ : PowerSeries (ZMod p) →ₐ[(ZMod p)[X]] LaurentSeries (ZMod p) :=
    { HahnSeries.ofPowerSeries ℤ (ZMod p) with commutes' := fun _ ↦ rfl }
  have hgL_eq : gL = ψ g := by
    dsimp only [gL, sRat, cRat, g]
    rw [← IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
      ← IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
      map_mul, map_sub, ψ.commutes, ψ.commutes]
    rfl
  let Prat : Polynomial (RatFunc (ZMod p)) := P.map (algebraMap (ZMod p)[X] (RatFunc (ZMod p)))
  have hPrat_mon : Prat.Monic := hP_mon.map _
  have hPrat_deg : Prat.natDegree = p := by rw [hP_mon.natDegree_map, hP_deg]
  have hPrat_irr : Irreducible Prat :=
    (hP_mon.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hP_irr
  have haeval_gL : Polynomial.aeval gL Prat = 0 := by
    dsimp only [Prat]
    rw [Polynomial.aeval_map_algebraMap, hgL_eq, Polynomial.aeval_algHom_apply ψ g P, haeval,
      map_zero]
  have hgL_int : IsIntegral (RatFunc (ZMod p)) gL := ⟨Prat, hPrat_mon, haeval_gL⟩
  have hcoe : (blockCountPowerSeries p w : LaurentSeries (ZMod p)) =
      algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) sRat⁻¹ * gL +
        algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) cRat := by
    dsimp only [gL]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsRat_ne, map_one, one_mul, sub_add_cancel]
  have hint : IsIntegral (RatFunc (ZMod p))
      (blockCountPowerSeries p w : LaurentSeries (ZMod p)) := by
    rw [hcoe]
    exact (isIntegral_algebraMap.mul hgL_int).add isIntegral_algebraMap
  have hadj : IntermediateField.adjoin (RatFunc (ZMod p))
      {(blockCountPowerSeries p w : LaurentSeries (ZMod p))} =
      IntermediateField.adjoin (RatFunc (ZMod p)) {gL} := by
    have hshift : (blockCountPowerSeries p w : LaurentSeries (ZMod p)) =
        ((blockCountPowerSeries p w : LaurentSeries (ZMod p)) -
          algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) cRat) +
          algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) cRat :=
      (sub_add_cancel _ _).symm
    rw [hshift, IntermediateField.adjoin_simple_add_algebraMap]
    have hgL_comm : gL =
        ((blockCountPowerSeries p w : LaurentSeries (ZMod p)) -
          algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) cRat) *
          algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) sRat :=
      mul_comm _ _
    rw [hgL_comm, IntermediateField.adjoin_simple_mul_algebraMap _ _ hsRat_ne]
  exact ⟨Prat, gL, hPrat_mon, hPrat_deg, hPrat_irr, haeval_gL, hadj, hint⟩

/-- **Polynomial algebraicity**: for every prime `p` and every finite word `w : List (Fin p)`,
the formal power series `blockCountPowerSeries p w` is algebraic over `(ZMod p)[X]`. -/
theorem isAlgebraic_blockCountPowerSeries_polynomial {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsAlgebraic (ZMod p)[X] (blockCountPowerSeries p w) := by
  obtain ⟨P, s, c, _, hP_deg, _, hs_ne, haeval⟩ := exists_irreducible_rescaled_poly w
  let Q : Polynomial ((ZMod p)[X]) :=
    P.comp (Polynomial.C s * (Polynomial.X - Polynomial.C c))
  refine ⟨Q, ?_, ?_⟩
  · have hlin_deg : (Polynomial.C s * (Polynomial.X - Polynomial.C c)).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hs_ne, Polynomial.natDegree_X_sub_C]
    have hQ_deg : Q.natDegree = p := by
      dsimp only [Q]
      rw [Polynomial.natDegree_comp, hP_deg, hlin_deg, mul_one]
    intro hQ0
    rw [hQ0, Polynomial.natDegree_zero] at hQ_deg
    exact (Fact.out : p.Prime).ne_zero hQ_deg.symm
  · dsimp only [Q]
    rw [Polynomial.aeval_comp]
    have hval : Polynomial.aeval (blockCountPowerSeries p w)
        (Polynomial.C s * (Polynomial.X - Polynomial.C c)) =
        algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) s *
          (blockCountPowerSeries p w - algebraMap (ZMod p)[X] (PowerSeries (ZMod p)) c) := by
      simp [map_mul, map_sub]
    rw [hval]
    exact haeval

/-- **Rational-function algebraicity**: for every prime `p` and every finite word
`w : List (Fin p)`, `blockCountPowerSeries p w` (viewed in `LaurentSeries (ZMod p)`) is
algebraic over `RatFunc (ZMod p)`. -/
theorem isAlgebraic_blockCountPowerSeries {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsAlgebraic (RatFunc (ZMod p)) (blockCountPowerSeries p w : LaurentSeries (ZMod p)) :=
  (exists_irreducible_laurent_poly w).choose_spec.choose_spec.2.2.2.2.2.isAlgebraic

/-- **Exact simple-extension degree**: for every prime `p` and every finite word
`w : List (Fin p)`, adjoining `blockCountPowerSeries p w` to `RatFunc (ZMod p)` inside
`LaurentSeries (ZMod p)` produces a field extension of degree `p`. -/
theorem finrank_adjoin_blockCountPowerSeries {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    Module.finrank (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p))
        {(blockCountPowerSeries p w : LaurentSeries (ZMod p))}) = p := by
  obtain ⟨Prat, gL, hPrat_mon, hPrat_deg, hPrat_irr, haeval_gL, hadj, _⟩ :=
    exists_irreducible_laurent_poly w
  have hmin : Prat = minpoly (RatFunc (ZMod p)) gL :=
    minpoly.eq_of_irreducible_of_monic hPrat_irr haeval_gL hPrat_mon
  have hgL_int : IsIntegral (RatFunc (ZMod p)) gL := ⟨Prat, hPrat_mon, haeval_gL⟩
  rw [hadj, IntermediateField.adjoin.finrank hgL_int, ← hmin, hPrat_deg]

/-- **Exact minimal-polynomial degree**: for every prime `p` and every finite word
`w : List (Fin p)`, the minimal polynomial of `blockCountPowerSeries p w` over
`RatFunc (ZMod p)` has degree `p`. -/
theorem natDegree_minpoly_blockCountPowerSeries {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    (minpoly (RatFunc (ZMod p))
      (blockCountPowerSeries p w : LaurentSeries (ZMod p))).natDegree = p := by
  have hint : IsIntegral (RatFunc (ZMod p))
      (blockCountPowerSeries p w : LaurentSeries (ZMod p)) :=
    (isAlgebraic_blockCountPowerSeries w).isIntegral
  rw [← IntermediateField.adjoin.finrank hint, finrank_adjoin_blockCountPowerSeries w]

/-- **Main algebraicity theorem**: for every prime `p` and every finite word
`w : List (Fin p)`, the generating formal power series
`blockCountPowerSeries p w = ∑_{n ≥ 0} a_{p;w}(n) t^n` (viewed in `LaurentSeries (ZMod p)`) is
algebraic over `RatFunc (ZMod p)` of exact degree `p`. -/
theorem isAlgebraic_and_degree_blockCountPowerSeries {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsAlgebraic (RatFunc (ZMod p)) (blockCountPowerSeries p w : LaurentSeries (ZMod p)) ∧
      (minpoly (RatFunc (ZMod p))
        (blockCountPowerSeries p w : LaurentSeries (ZMod p))).natDegree = p :=
  ⟨isAlgebraic_blockCountPowerSeries w, natDegree_minpoly_blockCountPowerSeries w⟩

end EisensteinAndDegree

/-! ### 4. Concrete Non-Vacuity Examples -/

section Examples

/-- The binary empty-word length-counting series `blockCountPowerSeries 2 []` is algebraic of
degree `2` over `RatFunc (ZMod 2)`. -/
theorem natDegree_minpoly_blockCountPowerSeries_two_nil :
    (minpoly (RatFunc (ZMod 2))
      (blockCountPowerSeries 2 [] : LaurentSeries (ZMod 2))).natDegree = 2 :=
  natDegree_minpoly_blockCountPowerSeries (p := 2) []

/-- The Thue–Morse generating series `blockCountPowerSeries 2 [1]` is algebraic of degree `2`
over `RatFunc (ZMod 2)`. -/
theorem natDegree_minpoly_blockCountPowerSeries_two_one :
    (minpoly (RatFunc (ZMod 2))
      (blockCountPowerSeries 2 [1] : LaurentSeries (ZMod 2))).natDegree = 2 :=
  natDegree_minpoly_blockCountPowerSeries (p := 2) [1]

/-- The binary zero-digit counting series `blockCountPowerSeries 2 [0]` is algebraic of degree
`2` over `RatFunc (ZMod 2)`. -/
theorem natDegree_minpoly_blockCountPowerSeries_two_zero :
    (minpoly (RatFunc (ZMod 2))
      (blockCountPowerSeries 2 [0] : LaurentSeries (ZMod 2))).natDegree = 2 :=
  natDegree_minpoly_blockCountPowerSeries (p := 2) [0]

/-- The ternary `10`-block-counting series `blockCountPowerSeries 3 [1, 0]` is algebraic of
degree `3` over `RatFunc (ZMod 3)`. -/
theorem natDegree_minpoly_blockCountPowerSeries_three_oneZero :
    (minpoly (RatFunc (ZMod 3))
      (blockCountPowerSeries 3 [1, 0] : LaurentSeries (ZMod 3))).natDegree = 3 :=
  natDegree_minpoly_blockCountPowerSeries (p := 3) [1, 0]

end Examples

end Papers.arxiv_2304_14595
