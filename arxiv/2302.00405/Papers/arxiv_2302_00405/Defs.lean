module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v1),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits

/-!
# Core Definitions, Base-`b` Notation, and Binary/Base-`4` Recurrences for Rudin–Shapiro Sums

This module formalizes the foundational definitions, base-$b$ word/representation conventions, and
coupled binary and base-$4$ recurrences of Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums
Via Automata Theory and Logic* (`arXiv:2302.00405v1`), under standard Lean axioms:

1. **Most-significant-digit base-$b$ notation** (`rssums3.tex`, Section 2): `[x]_b` (`msdValue`) and
   canonical leading-zero-free representation `(n)_b` (`msdDigits`) over the canonical alphabet
   `Fin b`, bridged to `Nat.ofDigits` and `Nat.digits`.
2. **Binary `11`-block count and inclusive Rudin–Shapiro sums** (`rssums3.tex`, Section 1):
`count11` with
   `TauCeti.rudinShapiroSign n = (-1) ^ count11 n`, and the inclusive sums `rudinShapiroS` ($s(n)$)
   and `rudinShapiroT` ($t(n)$) bridged to `TauCeti.rudinShapiroSum (n + 1)` and
   `TauCeti.rudinShapiroAltSum (n + 1)`.
3. **Coupled binary and base-$4$ recurrences** (`rssums3.tex`, Section 4, Theorem 5
   `\label{eq6}`–`\label{eq9}`, Lemma 6 `\label{lemma2}`, Lemma 8 `\label{satz4}`, and Remark 7):
   even/odd identities for $s$ and $t$, mod-$4$ identities for $s(4n + r)$ and $t(4n + r)$, and
   strict positivity $s(n) \ge 1$ together with nonnegativity $t(n) \ge 0$.
4. **Pseudo-square map and extremal index** (`rssums3.tex`, Sections 4, 7, 9, Lemma 19
   `\label{pseudosquare}`): `pseudoSquare` ($m(n) = [(n)_2]_4$) with quadratic bounds
   $(n^2 + 2n)/3 \le m(n) \le n^2$, plus shared definitions `rudinShapiroMaxArg` ($M_k$),
   `rudinShapiroOmega` ($\omega$), `rudinShapiroAlpha` ($\alpha$), and `rudinShapiroAlphaPrime`
   ($\alpha'$).

## Main declarations

- `Papers.arxiv_2302_00405.msdValue`, `Papers.arxiv_2302_00405.msdDigits`: `[x]_b` and `(n)_b`.
- `Papers.arxiv_2302_00405.count11`,
  `Papers.arxiv_2302_00405.rudinShapiroSign_eq_neg_one_pow_count11`: overlapping `11` count in
  binary expansion and sign formula $a(n) = (-1)^{r_n}$.
- `Papers.arxiv_2302_00405.rudinShapiroS`, `Papers.arxiv_2302_00405.rudinShapiroT`,
  `Papers.arxiv_2302_00405.rudinShapiro_table1_values`: inclusive Rudin–Shapiro sums $s(n)$ and
  $t(n)$ and initial values for $0 \le n \le 20$.
- `Papers.arxiv_2302_00405.rudinShapiroS_two_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroS_two_mul_add_one`,
  `Papers.arxiv_2302_00405.rudinShapiroT_two_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroT_two_mul_add_one`: coupled binary recurrences.
- `Papers.arxiv_2302_00405.rudinShapiroS_four_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroS_four_mul_add_one`,
  `Papers.arxiv_2302_00405.rudinShapiroS_four_mul_add_two`,
  `Papers.arxiv_2302_00405.rudinShapiroS_four_mul_add_three`: base-$4$ recurrences for $s$.
- `Papers.arxiv_2302_00405.rudinShapiroT_four_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroT_four_mul_add_one`,
  `Papers.arxiv_2302_00405.rudinShapiroT_four_mul_add_two`,
  `Papers.arxiv_2302_00405.rudinShapiroT_four_mul_add_three`: base-$4$ recurrences for $t$.
- `Papers.arxiv_2302_00405.pseudoSquare`,
  `Papers.arxiv_2302_00405.pseudoSquare_bounds`,
  `Papers.arxiv_2302_00405.pseudoSquare_bounds_rat`: pseudo-square $m(n)$ and quadratic bounds.
- `Papers.arxiv_2302_00405.rudinShapiroMaxArg`, `Papers.arxiv_2302_00405.rudinShapiroOmega`,
  `Papers.arxiv_2302_00405.rudinShapiroAlpha`,
  `Papers.arxiv_2302_00405.rudinShapiroAlphaPrime`: extremal-argument and inverse-occurrence
  functions $M_k$, $\omega$, $\alpha$, and $\alpha'$.

## Source correspondence

- `rssums3.tex:121-169`: `count11`,
  `rudinShapiroSign_eq_neg_one_pow_count11`, `rudinShapiroS`, `rudinShapiroT`,
  `rudinShapiro_table1_values`.
- `rssums3.tex:191-206`: `msdValue`, `msdDigits`, `msdValue_sum_eq`,
  `msdValue_msdDigits`, `msdDigits_zero`, `msdValue_example_43`.
- `rssums3.tex:332-349` (Remark 7 / Remark 3, nonnegativity of $t$ and positivity of $s$):
  `rudinShapiroT_nonneg`, `one_le_rudinShapiroS`.
- `rssums3.tex:376-384` (Theorem 5):
  `rudinShapiroS_two_mul`, `rudinShapiroS_two_mul_add_one`, `rudinShapiroT_two_mul`,
  `rudinShapiroT_two_mul_add_one`.
- `rssums3.tex:413-421` (Lemma 6): `rudinShapiroS_four_mul`,
  `rudinShapiroS_four_mul_add_one`, `rudinShapiroS_four_mul_add_three`,
  `rudinShapiroS_four_mul_add_two`, `rudinShapiroS_four_mul_add_one_eq_add_three`.
- `rssums3.tex:470-479` (Lemma 8): `rudinShapiroT_four_mul`,
  `rudinShapiroT_four_mul_add_one`, `rudinShapiroT_four_mul_add_two`,
  `rudinShapiroT_four_mul_add_three`.
- `rssums3.tex:505` (Theorem 9, $M_k$): `rudinShapiroMaxArg`, `three_mul_rudinShapiroMaxArg`.
- `rssums3.tex:548-551` ($\omega(k)$): `rudinShapiroOmega`.
- `rssums3.tex:907-916` (Lemma 19): `pseudoSquare`, `pseudoSquare_bounds`,
  `pseudoSquare_bounds_rat`.
- `rssums3.tex:1224-1265` ($\alpha(k)$, $\alpha'(k)$): `rudinShapiroAlpha`,
  `rudinShapiroAlphaPrime`.
-/

public section

namespace Papers.arxiv_2302_00405

open scoped BigOperators

/-! ### Section 2: Most-Significant-Digit Base-`b` Notation `[x]_b` and `(n)_b` -/

/-- Most-significant-digit base-$b$ numerical evaluation $[x]_b$ of a word $x \in \Sigma_b^*$ over
the digit alphabet `Fin b`. -/
def msdValue (b : ℕ) (x : List (Fin b)) : ℕ :=
  x.foldl (fun acc d ↦ acc * b + d.val) 0

/-- Unfolded fold formula for `msdValue`. -/
theorem msdValue_def (b : ℕ) (x : List (Fin b)) :
    msdValue b x = x.foldl (fun acc d ↦ acc * b + d.val) 0 := by
  rfl

@[simp]
theorem msdValue_nil (b : ℕ) : msdValue b [] = 0 := by
  rfl

/-- Evaluating a single digit $[d]_b$ yields its numerical value. -/
theorem msdValue_singleton (b : ℕ) (d : Fin b) : msdValue b [d] = d.val := by
  simp [msdValue]

private lemma foldl_msd_shift (b init : ℕ) (x : List (Fin b)) :
    x.foldl (fun acc (d : Fin b) ↦ acc * b + d.val) init =
      init * b ^ x.length + x.foldl (fun acc (d : Fin b) ↦ acc * b + d.val) 0 := by
  induction x generalizing init with
  | nil => simp
  | cons d xs ih =>
    simp only [List.foldl_cons, zero_mul, zero_add, List.length_cons]
    rw [ih (init * b + d.val), ih d.val]
    ring

@[simp]
theorem msdValue_cons (b : ℕ) (d : Fin b) (x : List (Fin b)) :
    msdValue b (d :: x) = d.val * b ^ x.length + msdValue b x := by
  simpa [msdValue] using foldl_msd_shift b d.val x

@[simp]
theorem msdValue_append (b : ℕ) (x y : List (Fin b)) :
    msdValue b (x ++ y) = msdValue b x * b ^ y.length + msdValue b y := by
  simp only [msdValue, List.foldl_append]
  exact foldl_msd_shift b _ y

/-- Appending a least-significant digit $d$ multiplies the value by $b$ and adds $d$. -/
theorem msdValue_snoc (b : ℕ) (x : List (Fin b)) (d : Fin b) :
    msdValue b (x ++ [d]) = msdValue b x * b + d.val := by
  simp

/-- Prepending a leading zero does not alter the base-$b$ value $[0x]_b = [x]_b$. -/
theorem msdValue_zero_cons (b : ℕ) [NeZero b] (x : List (Fin b)) :
    msdValue b ((0 : Fin b) :: x) = msdValue b x := by
  simp

/-- Positional sum formula $[c_0 \cdots c_{k-1}]_b = \sum_{j : \mathrm{Fin}\, k} c_j b^{k - 1 - j}$
for most-significant-digit base-$b$ words. -/
theorem msdValue_sum_eq (b : ℕ) (x : List (Fin b)) :
    msdValue b x = ∑ j : Fin x.length, (x[j.val]'j.isLt).val * b ^ (x.length - 1 - j.val) := by
  induction x with
  | nil => simp
  | cons d xs ih =>
    rw [msdValue_cons, ih]
    symm
    refine (Fin.sum_univ_succ fun j : Fin (xs.length + 1) ↦
      ((d :: xs)[j.val]'j.isLt).val * b ^ (xs.length - j.val)).trans ?_
    simp only [Fin.val_zero, List.getElem_cons_zero, tsub_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : xs.length - (j.val + 1) = xs.length - 1 - j.val := by omega
    rw [hexp]

/-- Bridge from `msdValue` to Mathlib's least-significant-digit `Nat.ofDigits`. -/
theorem msdValue_eq_ofDigits_reverse (b : ℕ) (x : List (Fin b)) :
    msdValue b x = Nat.ofDigits b (x.map Fin.val).reverse := by
  induction x with
  | nil => simp
  | cons d xs ih =>
    rw [msdValue_cons, ih, List.map_cons, List.reverse_cons, Nat.ofDigits_append,
      List.length_reverse, List.length_map]
    simp [Nat.ofDigits, add_comm, mul_comm]

/-- Canonical base-$b$ representation $(n)_b \in \Sigma_b^*$, starting with the most significant
digit and having no leading zeros (`(0)_b = []`). -/
def msdDigits (b : ℕ) [NeZero b] (n : ℕ) : List (Fin b) :=
  ((Nat.digits b n).map (Fin.ofNat b)).reverse

/-- Unfolded formula for `msdDigits` in terms of `Nat.digits`. -/
theorem msdDigits_def (b : ℕ) [NeZero b] (n : ℕ) :
    msdDigits b n = ((Nat.digits b n).map (Fin.ofNat b)).reverse := by
  rfl

@[simp]
theorem msdDigits_zero (b : ℕ) [NeZero b] : msdDigits b 0 = [] := by
  simp [msdDigits]

theorem msdDigits_eq_nil_iff {b : ℕ} [NeZero b] {n : ℕ} :
    msdDigits b n = [] ↔ n = 0 := by
  simp [msdDigits, Nat.digits_eq_nil_iff_eq_zero (b := b)]

/-- Step equation `(b * q + r)_b = (q)_b ++ [r]` when `q > 0` or `r > 0` for `b ≥ 2`. -/
theorem msdDigits_mul_add {b : ℕ} [NeZero b] (hb : 2 ≤ b) {q r : ℕ} (hr : r < b)
    (hqr : q ≠ 0 ∨ r ≠ 0) :
    msdDigits b (b * q + r) = msdDigits b q ++ [⟨r, hr⟩] := by
  have hpos : 0 < b * q + r := by
    rcases hqr with hq | hr0
    · exact Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hq)) r
    · exact Nat.add_pos_right (b * q) (Nat.pos_of_ne_zero hr0)
  rw [msdDigits, Nat.digits_def' hb hpos]
  have hmod : (b * q + r) % b = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hdiv : (b * q + r) / b = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  rw [hmod, hdiv, List.map_cons, List.reverse_cons, ← msdDigits]
  have hfin : Fin.ofNat b r = ⟨r, hr⟩ := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt hr]
  rw [hfin]

/-- Evaluating the canonical MSD base-$b$ representation `(n)_b` recovers $n$. -/
@[simp]
theorem msdValue_msdDigits {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    msdValue b (msdDigits b n) = n := by
  rw [msdValue_eq_ofDigits_reverse, msdDigits, List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits hb, Nat.ofDigits_digits]

/-- Every non-empty canonical representation `(n)_b` starts with a nonzero most-significant
digit. -/
theorem head_msdDigits_ne_zero {b : ℕ} [NeZero b] (hb : 2 ≤ b) {n : ℕ} (hn : n ≠ 0)
    (h : msdDigits b n ≠ []) :
    (msdDigits b n).head h ≠ 0 := by
  have hlast : (Nat.digits b n) ≠ [] := by
    simpa [Nat.digits_eq_nil_iff_eq_zero] using hn
  have hnz : (Nat.digits b n).getLast hlast ≠ 0 := Nat.getLast_digit_ne_zero b hn
  have hlt : (Nat.digits b n).getLast hlast < b :=
    Nat.digits_lt_base hb (List.getLast_mem hlast)
  have hhead : (msdDigits b n).head h = Fin.ofNat b ((Nat.digits b n).getLast hlast) := by
    simp [msdDigits, List.head_reverse]
  rw [hhead]
  intro h0
  have hval : ((Fin.ofNat b ((Nat.digits b n).getLast hlast)).val) = 0 :=
    congrArg Fin.val h0
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at hval
  exact hnz hval

/-- Upper bound $[x]_b < b^{|x|}$ for every word $x \in \Sigma_b^*$. -/
theorem msdValue_lt_pow {b : ℕ} (x : List (Fin b)) :
    msdValue b x < b ^ x.length := by
  induction x with
  | nil => simp
  | cons d xs ih =>
    rw [msdValue_cons, List.length_cons, pow_succ']
    have hb : 1 ≤ b := Nat.one_le_of_lt d.isLt
    have hd : d.val + 1 ≤ b := d.isLt
    have hmul : d.val * b ^ xs.length + b ^ xs.length ≤ b * b ^ xs.length := by
      nlinarith [Nat.one_le_pow xs.length b hb]
    omega

/-- Uniqueness of canonical leading-zero-free MSD base-$b$ representations. -/
theorem eq_msdDigits_of_msdValue_eq {b : ℕ} [NeZero b] (hb : 2 ≤ b) {x : List (Fin b)} {n : ℕ}
    (hval : msdValue b x = n) (hlead : ∀ h : x ≠ [], x.head h ≠ 0) :
    x = msdDigits b n := by
  induction x using List.reverseRecOn generalizing n with
  | nil =>
    subst hval
    simp
  | append_singleton xs d ih =>
    have hne : xs ++ [d] ≠ [] := by simp
    have hnz : msdValue b (xs ++ [d]) ≠ 0 := by
      cases xs with
      | nil =>
        have hd0 : d ≠ 0 := hlead hne
        simpa using Fin.val_ne_zero_iff.mpr hd0
      | cons c rest =>
        have hc0 : c ≠ 0 := hlead hne
        have hcpos : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hc0)
        rw [List.cons_append, msdValue_cons]
        have hpow : 1 ≤ b ^ (rest ++ [d]).length := Nat.one_le_pow _ b (by omega)
        nlinarith
    subst hval
    rw [msdValue_snoc]
    have hqr : msdValue b xs ≠ 0 ∨ d.val ≠ 0 := by
      by_contra h
      push Not at h
      apply hnz
      rw [msdValue_snoc, h.1, h.2]
      simp
    rw [mul_comm (msdValue b xs) b, msdDigits_mul_add hb d.isLt hqr]
    congr 1
    apply ih rfl
    intro hxs
    have hhead_eq : (xs ++ [d]).head hne = xs.head hxs := by
      cases xs with
      | nil => contradiction
      | cons _ _ => rfl
    rw [← hhead_eq]
    exact hlead hne

/-- Concrete base-$2$ and base-$4$ sanity check: $[00101011]_2 = [223]_4 = 43$ and
$(43)_2 = 101011$. -/
theorem msdValue_example_43 :
    msdValue 2 [0, 0, 1, 0, 1, 0, 1, 1] = 43 ∧
      msdValue 4 [2, 2, 3] = 43 ∧
      msdDigits 2 43 = [1, 0, 1, 0, 1, 1] := by
  refine ⟨by decide, by decide, ?_⟩
  symm
  apply eq_msdDigits_of_msdValue_eq (by decide) (by decide)
  decide +revert

/-! ### Section 1: Overlapping `11`-Count Characterization and Inclusive Sums `s(n)`, `t(n)` -/

/-- Number of (possibly overlapping) occurrences of adjacent ones `11` in a binary word. -/
def wordCount11 : List (Fin 2) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a.val = 1 ∧ b.val = 1 then 1 else 0) + wordCount11 (b :: rest)

@[simp]
theorem wordCount11_nil : wordCount11 [] = 0 := by rfl

@[simp]
theorem wordCount11_singleton (a : Fin 2) : wordCount11 [a] = 0 := by rfl

@[simp]
theorem wordCount11_cons_cons (a b : Fin 2) (rest : List (Fin 2)) :
    wordCount11 (a :: b :: rest) =
      (if a.val = 1 ∧ b.val = 1 then 1 else 0) + wordCount11 (b :: rest) := by
  rfl

private lemma wordCount11_snoc (xs : List (Fin 2)) (c d : Fin 2) :
    wordCount11 (xs ++ [c, d]) =
      wordCount11 (xs ++ [c]) + (if c.val = 1 ∧ d.val = 1 then 1 else 0) := by
  induction xs with
  | nil => simp [add_comm]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, wordCount11_cons_cons, wordCount11_singleton,
        add_zero]
    | cons b tail =>
      simp only [List.cons_append, wordCount11_cons_cons] at ih ⊢
      rw [ih, add_assoc]

/-- Number $r_n$ of (possibly overlapping) occurrences of `11` in the canonical binary
representation $(n)_2$. -/
def count11 (n : ℕ) : ℕ :=
  wordCount11 (msdDigits 2 n)

/-- Unfolded definition of `count11`. -/
theorem count11_def (n : ℕ) : count11 n = wordCount11 (msdDigits 2 n) := by
  rfl

@[simp]
theorem count11_zero : count11 0 = 0 := by
  simp [count11]

@[simp]
theorem count11_two_mul (n : ℕ) : count11 (2 * n) = count11 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hdig : msdDigits 2 (2 * n) = msdDigits 2 n ++ [0] := by
      simpa using msdDigits_mul_add (b := 2) (by decide) (q := n) (r := 0) (by decide) (Or.inl hn)
    rw [count11, count11, hdig]
    cases h : msdDigits 2 n using List.reverseRecOn with
    | nil => simp
    | append_singleton xs c =>
      have := wordCount11_snoc xs c 0
      simpa using this

@[simp]
theorem count11_two_mul_add_one (n : ℕ) : count11 (2 * n + 1) = count11 n + n % 2 := by
  have hdig : msdDigits 2 (2 * n + 1) = msdDigits 2 n ++ [1] :=
    msdDigits_mul_add (b := 2) (by decide) (q := n) (r := 1) (by decide) (Or.inr (by decide))
  rw [count11, count11, hdig]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hq : n / 2 ≠ 0 := by omega
      have hn_eq : n = 2 * (n / 2) + 0 := by omega
      have hsub : msdDigits 2 n = msdDigits 2 (n / 2) ++ [0] := by
        conv_lhs => rw [hn_eq]
        exact msdDigits_mul_add (b := 2) (by decide) (by decide) (Or.inl hq)
      rw [hsub, hpar]
      simpa [List.append_assoc] using wordCount11_snoc (msdDigits 2 (n / 2)) 0 1
    · have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hsub : msdDigits 2 n = msdDigits 2 (n / 2) ++ [1] := by
        conv_lhs => rw [hn_eq]
        exact msdDigits_mul_add (b := 2) (by decide) (by decide) (Or.inr (by decide))
      rw [hsub, hpar]
      simpa [List.append_assoc] using wordCount11_snoc (msdDigits 2 (n / 2)) 1 1

/-- Overlapping-block parity formula $a(n) = (-1)^{r_n}$ where $r_n$ counts occurrences of `11` in
$(n)_2$. -/
theorem rudinShapiroSign_eq_neg_one_pow_count11 (n : ℕ) :
    TauCeti.rudinShapiroSign n = (-1 : ℤ) ^ count11 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [TauCeti.rudinShapiroSign_two_mul, count11_two_mul, ih k (by omega)]
      · rw [TauCeti.rudinShapiroSign_two_mul_add_one, count11_two_mul_add_one, ih k (by omega),
          pow_add, mul_comm ((-1 : ℤ) ^ count11 k)]
        congr 1
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · simp [(even_two_mul m).neg_one_pow]
        · have hmod : (2 * m + 1) % 2 = 1 := by omega
          rw [hmod, pow_one, (odd_two_mul_add_one m).neg_one_pow]

/-- Inclusive Rudin–Shapiro sum $s(n) = \sum_{0 \le i \le n} a(i)$. -/
def rudinShapiroS (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.Iic n, TauCeti.rudinShapiroSign i

/-- Inclusive alternating Rudin–Shapiro sum $t(n) = \sum_{0 \le i \le n} (-1)^i a(i)$. -/
def rudinShapiroT (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.Iic n, (-1 : ℤ) ^ i * TauCeti.rudinShapiroSign i

/-- Unfolded finite-sum formula for `rudinShapiroS`. -/
theorem rudinShapiroS_def (n : ℕ) :
    rudinShapiroS n = ∑ i ∈ Finset.Iic n, TauCeti.rudinShapiroSign i := by
  rfl

/-- Unfolded finite-sum formula for `rudinShapiroT`. -/
theorem rudinShapiroT_def (n : ℕ) :
    rudinShapiroT n = ∑ i ∈ Finset.Iic n, (-1 : ℤ) ^ i * TauCeti.rudinShapiroSign i := by
  rfl

/-- Bridge from inclusive `rudinShapiroS n` to `TauCeti.rudinShapiroSum (n + 1)`. -/
theorem rudinShapiroS_eq_rudinShapiroSum_succ (n : ℕ) :
    rudinShapiroS n = TauCeti.rudinShapiroSum (n + 1) := by
  rw [rudinShapiroS_def, TauCeti.rudinShapiroSum_def, Nat.range_succ_eq_Iic]

/-- Bridge from inclusive `rudinShapiroT n` to `TauCeti.rudinShapiroAltSum (n + 1)`. -/
theorem rudinShapiroT_eq_rudinShapiroAltSum_succ (n : ℕ) :
    rudinShapiroT n = TauCeti.rudinShapiroAltSum (n + 1) := by
  rw [rudinShapiroT_def, TauCeti.rudinShapiroAltSum_def, Nat.range_succ_eq_Iic]

@[simp]
theorem rudinShapiroS_zero : rudinShapiroS 0 = 1 := by
  simp [rudinShapiroS_eq_rudinShapiroSum_succ]

@[simp]
theorem rudinShapiroT_zero : rudinShapiroT 0 = 1 := by
  simp [rudinShapiroT_eq_rudinShapiroAltSum_succ, TauCeti.rudinShapiroAltSum_succ]

@[simp]
theorem rudinShapiroS_one : rudinShapiroS 1 = 2 := by
  simp [rudinShapiroS_eq_rudinShapiroSum_succ, TauCeti.rudinShapiroSum_succ]

@[simp]
theorem rudinShapiroT_one : rudinShapiroT 1 = 0 := by
  simp [rudinShapiroT_eq_rudinShapiroAltSum_succ, TauCeti.rudinShapiroAltSum_succ]

/-- One-step recurrence $s(n + 1) = s(n) + a(n + 1)$. -/
theorem rudinShapiroS_succ (n : ℕ) :
    rudinShapiroS (n + 1) = rudinShapiroS n + TauCeti.rudinShapiroSign (n + 1) := by
  simp only [rudinShapiroS_eq_rudinShapiroSum_succ, TauCeti.rudinShapiroSum_succ]

/-- One-step recurrence $t(n + 1) = t(n) + (-1)^{n + 1} a(n + 1)$. -/
theorem rudinShapiroT_succ (n : ℕ) :
    rudinShapiroT (n + 1) =
      rudinShapiroT n + (-1 : ℤ) ^ (n + 1) * TauCeti.rudinShapiroSign (n + 1) := by
  simp only [rudinShapiroT_eq_rudinShapiroAltSum_succ, TauCeti.rudinShapiroAltSum_succ]

private def rsSignFuel : ℕ → ℕ → ℤ
  | _, 0 | 0, _ + 1 => 1
  | fuel + 1, m + 1 =>
    if (m + 1) % 2 = 0 then rsSignFuel fuel ((m + 1) / 2)
    else (-1 : ℤ) ^ ((m + 1) / 2) * rsSignFuel fuel ((m + 1) / 2)

private def sFast : ℕ → ℤ
  | 0 => 1
  | n + 1 => sFast n + rsSignFuel (n + 1) (n + 1)

private def tFast : ℕ → ℤ
  | 0 => 1
  | n + 1 => tFast n + (-1 : ℤ) ^ (n + 1) * rsSignFuel (n + 1) (n + 1)

private lemma rsSign_eq_fuel (fuel : ℕ) :
    ∀ n ≤ fuel, TauCeti.rudinShapiroSign n = rsSignFuel fuel n := by
  induction fuel with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp [rsSignFuel]
  | succ fuel ih =>
    rintro (_ | m) hn
    · simp [rsSignFuel]
    · rw [rsSignFuel]
      rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
      · rw [hk, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega,
          TauCeti.rudinShapiroSign_two_mul, ih k (by omega)]
        rfl
      · rw [hk, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
          TauCeti.rudinShapiroSign_two_mul_add_one, ih k (by omega)]
        rfl

private lemma rudinShapiroS_eq_sFast (n : ℕ) : rudinShapiroS n = sFast n := by
  induction n with
  | zero => simp [sFast]
  | succ m ih => rw [rudinShapiroS_succ, sFast, ih, rsSign_eq_fuel (m + 1) (m + 1) le_rfl]

private lemma rudinShapiroT_eq_tFast (n : ℕ) : rudinShapiroT n = tFast n := by
  induction n with
  | zero => simp [tFast]
  | succ m ih => rw [rudinShapiroT_succ, tFast, ih, rsSign_eq_fuel (m + 1) (m + 1) le_rfl]

/-- Initial values of $s(n)$ and $t(n)$ for $0 \le n \le 20$. -/
theorem rudinShapiro_table1_values :
    (List.range 21).map rudinShapiroS =
        [1, 2, 3, 2, 3, 4, 3, 4, 5, 6, 7, 6, 5, 4, 5, 4, 5, 6, 7, 6, 7] ∧
      (List.range 21).map rudinShapiroT =
        [1, 0, 1, 2, 3, 2, 1, 0, 1, 0, 1, 2, 1, 2, 3, 4, 5, 4, 5, 6, 7] := by
  rw [show rudinShapiroS = sFast from funext rudinShapiroS_eq_sFast,
    show rudinShapiroT = tFast from funext rudinShapiroT_eq_tFast]
  decide

/-! ### Section 4: Coupled Binary and Base-`4` Recurrences -/

/-- Even-index identity $s(2n) = s(n) + t(n - 1)$ for $n \ge 1$. -/
theorem rudinShapiroS_two_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroS (2 * n) = rudinShapiroS n + rudinShapiroT (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [rudinShapiroS_eq_rudinShapiroSum_succ, rudinShapiroT_eq_rudinShapiroAltSum_succ,
    Nat.add_sub_cancel]
  simpa [Nat.mul_add] using TauCeti.rudinShapiroSum_two_mul_add_one (m + 1)

/-- Odd-index identity $s(2n + 1) = s(n) + t(n)$ for $n \ge 0$. -/
theorem rudinShapiroS_two_mul_add_one (n : ℕ) :
    rudinShapiroS (2 * n + 1) = rudinShapiroS n + rudinShapiroT n := by
  simp only [rudinShapiroS_eq_rudinShapiroSum_succ, rudinShapiroT_eq_rudinShapiroAltSum_succ]
  simpa [show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using TauCeti.rudinShapiroSum_two_mul (n + 1)

/-- Even-index identity $t(2n) = s(n) - t(n - 1)$ for $n \ge 1$. -/
theorem rudinShapiroT_two_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroT (2 * n) = rudinShapiroS n - rudinShapiroT (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [rudinShapiroS_eq_rudinShapiroSum_succ, rudinShapiroT_eq_rudinShapiroAltSum_succ,
    Nat.add_sub_cancel]
  simpa [Nat.mul_add] using TauCeti.rudinShapiroAltSum_two_mul_add_one (m + 1)

/-- Odd-index identity $t(2n + 1) = s(n) - t(n)$ for $n \ge 0$. -/
theorem rudinShapiroT_two_mul_add_one (n : ℕ) :
    rudinShapiroT (2 * n + 1) = rudinShapiroS n - rudinShapiroT n := by
  simp only [rudinShapiroS_eq_rudinShapiroSum_succ, rudinShapiroT_eq_rudinShapiroAltSum_succ]
  simpa [show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using
    TauCeti.rudinShapiroAltSum_two_mul (n + 1)

/-- Base-$4$ recurrence $s(4n) = 2 s(n) - a(n)$ for $n \ge 0$. -/
theorem rudinShapiroS_four_mul (n : ℕ) :
    rudinShapiroS (4 * n) = 2 * rudinShapiroS n - TauCeti.rudinShapiroSign n := by
  rw [rudinShapiroS_eq_rudinShapiroSum_succ, TauCeti.rudinShapiroSum_four_mul_add_one,
    rudinShapiroS_eq_rudinShapiroSum_succ, TauCeti.rudinShapiroSum_succ]
  ring

/-- Base-$4$ recurrence $s(4n + 1) = 2 s(n)$ for $n \ge 0$. -/
theorem rudinShapiroS_four_mul_add_one (n : ℕ) :
    rudinShapiroS (4 * n + 1) = 2 * rudinShapiroS n := by
  rw [rudinShapiroS_eq_rudinShapiroSum_succ, show 4 * n + 1 + 1 = 4 * n + 2 by omega,
    TauCeti.rudinShapiroSum_four_mul_add_two, rudinShapiroS_eq_rudinShapiroSum_succ]

/-- Base-$4$ recurrence $s(4n + 2) = 2 s(n) + (-1)^n a(n)$ for $n \ge 0$. -/
theorem rudinShapiroS_four_mul_add_two (n : ℕ) :
    rudinShapiroS (4 * n + 2) =
      2 * rudinShapiroS n + (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n := by
  rw [rudinShapiroS_eq_rudinShapiroSum_succ, show 4 * n + 2 + 1 = 4 * n + 3 by omega,
    TauCeti.rudinShapiroSum_four_mul_add_three, rudinShapiroS_eq_rudinShapiroSum_succ]

/-- Base-$4$ recurrence $s(4n + 3) = 2 s(n)$ for $n \ge 0$. -/
theorem rudinShapiroS_four_mul_add_three (n : ℕ) :
    rudinShapiroS (4 * n + 3) = 2 * rudinShapiroS n := by
  rw [rudinShapiroS_eq_rudinShapiroSum_succ, show 4 * n + 3 + 1 = 4 * (n + 1) by omega,
    TauCeti.rudinShapiroSum_four_mul, rudinShapiroS_eq_rudinShapiroSum_succ]

/-- Combined equality $s(4n + 1) = s(4n + 3) = 2 s(n)$ for $n \ge 0$. -/
theorem rudinShapiroS_four_mul_add_one_eq_add_three (n : ℕ) :
    rudinShapiroS (4 * n + 1) = rudinShapiroS (4 * n + 3) ∧
      rudinShapiroS (4 * n + 3) = 2 * rudinShapiroS n :=
  ⟨by rw [rudinShapiroS_four_mul_add_one, rudinShapiroS_four_mul_add_three],
    rudinShapiroS_four_mul_add_three n⟩

/-- Base-$4$ recurrence $t(4n) = 2 t(n - 1) + a(n)$ for $n \ge 1$. -/
theorem rudinShapiroT_four_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroT (4 * n) = 2 * rudinShapiroT (n - 1) + TauCeti.rudinShapiroSign n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rudinShapiroT_eq_rudinShapiroAltSum_succ, TauCeti.rudinShapiroAltSum_four_mul_add_one,
    Nat.add_sub_cancel, rudinShapiroT_eq_rudinShapiroAltSum_succ]

/-- Base-$4$ recurrence $t(4n + 1) = 2 t(n - 1)$ for $n \ge 1$. -/
theorem rudinShapiroT_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroT (4 * n + 1) = 2 * rudinShapiroT (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rudinShapiroT_eq_rudinShapiroAltSum_succ,
    show 4 * (m + 1) + 1 + 1 = 4 * (m + 1) + 2 by omega,
    TauCeti.rudinShapiroAltSum_four_mul_add_two, Nat.add_sub_cancel,
    rudinShapiroT_eq_rudinShapiroAltSum_succ]

/-- Base-$4$ recurrence $t(4n + 2) = t(n) + t(n - 1)$ for $n \ge 1$. -/
theorem rudinShapiroT_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroT (4 * n + 2) = rudinShapiroT n + rudinShapiroT (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rudinShapiroT_eq_rudinShapiroAltSum_succ,
    show 4 * (m + 1) + 2 + 1 = 4 * (m + 1) + 3 by omega,
    TauCeti.rudinShapiroAltSum_four_mul_add_three, Nat.add_sub_cancel,
    rudinShapiroT_eq_rudinShapiroAltSum_succ, rudinShapiroT_eq_rudinShapiroAltSum_succ]
  ring

/-- Base-$4$ recurrence $t(4n + 3) = 2 t(n)$ for $n \ge 0$. -/
theorem rudinShapiroT_four_mul_add_three (n : ℕ) :
    rudinShapiroT (4 * n + 3) = 2 * rudinShapiroT n := by
  rw [rudinShapiroT_eq_rudinShapiroAltSum_succ, show 4 * n + 3 + 1 = 4 * (n + 1) by omega,
    TauCeti.rudinShapiroAltSum_four_mul, rudinShapiroT_eq_rudinShapiroAltSum_succ]

/-- Uniform base-$4$ identities expressing $t(4n + r)$ solely in terms of $t(n)$, $a(n)$, and
$(-1)^n a(n)$ for all $n \ge 0$ (including $n = 0$). -/
theorem rudinShapiroT_four_mul_uniform (n : ℕ) :
    rudinShapiroT (4 * n) =
        2 * rudinShapiroT n + TauCeti.rudinShapiroSign n -
          2 * ((-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n) ∧
      rudinShapiroT (4 * n + 1) =
        2 * rudinShapiroT n - 2 * ((-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n) ∧
      rudinShapiroT (4 * n + 2) =
        2 * rudinShapiroT n - (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨by simp, by simp, ?_⟩
    have ha2 : TauCeti.rudinShapiroSign 2 = 1 := by
      simpa using TauCeti.rudinShapiroSign_two_pow 1
    have h2 : rudinShapiroT 2 = 1 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, rudinShapiroT_succ, rudinShapiroT_one, ha2]
      norm_num
    simp [h2]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
    have hstep := rudinShapiroT_succ m
    refine ⟨?_, ?_, ?_⟩
    · rw [rudinShapiroT_four_mul (by omega), Nat.add_sub_cancel]
      linarith
    · rw [rudinShapiroT_four_mul_add_one (by omega), Nat.add_sub_cancel]
      linarith
    · rw [rudinShapiroT_four_mul_add_two (by omega), Nat.add_sub_cancel]
      linarith

/-- Sign bound $|a(n)| = 1$ in the inclusive-sum namespace: $a(n) = 1 \vee a(n) = -1$. -/
theorem rudinShapiroSign_eq_one_or_neg_one (n : ℕ) :
    TauCeti.rudinShapiroSign n = 1 ∨ TauCeti.rudinShapiroSign n = -1 := by
  rw [TauCeti.rudinShapiroSign_def]
  cases TauCeti.rudinShapiro n <;> simp

/-- Strict positivity $s(n) \ge 1$ for every $n \in \mathbb{N}$. -/
theorem one_le_rudinShapiroS (n : ℕ) : 1 ≤ rudinShapiroS n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq : 1 ≤ rudinShapiroS q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp
        · exact ih q (by omega)
      have ha : -1 ≤ TauCeti.rudinShapiroSign q ∧ TauCeti.rudinShapiroSign q ≤ 1 := by
        rcases rudinShapiroSign_eq_one_or_neg_one q with h | h <;> omega
      have hpar : -1 ≤ (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q ∧
          (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q ≤ 1 := by
        rcases neg_one_pow_eq_or ℤ q with hp | hp <;> rw [hp] <;> omega
      interval_cases r
      · rw [Nat.add_zero, rudinShapiroS_four_mul]
        omega
      · rw [rudinShapiroS_four_mul_add_one]
        omega
      · rw [rudinShapiroS_four_mul_add_two]
        omega
      · rw [rudinShapiroS_four_mul_add_three]
        omega

/-- Nonnegativity $t(n) \ge 0$ of the alternating Rudin–Shapiro sum for all $n \in \mathbb{N}$. -/
theorem rudinShapiroT_nonneg (n : ℕ) : 0 ≤ rudinShapiroT n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n
      · simp
      · simp
      · have ha2 : TauCeti.rudinShapiroSign 2 = 1 := by
          simpa using TauCeti.rudinShapiroSign_two_pow 1
        rw [show (2 : ℕ) = 1 + 1 by rfl, rudinShapiroT_succ, rudinShapiroT_one, ha2]
        norm_num
      · rw [show (3 : ℕ) = 4 * 0 + 3 by omega, rudinShapiroT_four_mul_add_three]
        simp
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      have hqm1 : 0 ≤ rudinShapiroT (q - 1) := ih (q - 1) (by omega)
      have hq : 0 ≤ rudinShapiroT q := ih q (by omega)
      interval_cases r
      · rw [Nat.add_zero, rudinShapiroT_four_mul hq1]
        rcases rudinShapiroSign_eq_one_or_neg_one q with ha | ha
        · omega
        · rcases eq_or_lt_of_le hqm1 with h0 | hpos
          · exfalso
            have hpar_all : ∀ m : ℕ, (rudinShapiroT m + m + 1) % 2 = 0 := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [rudinShapiroT_succ]
                push_cast
                rcases neg_one_pow_eq_or ℤ (m + 1) with hp | hp <;>
                  rcases rudinShapiroSign_eq_one_or_neg_one (m + 1) with hs | hs <;>
                  rw [hp, hs] <;> omega
            have hzero_next :
                ∀ m : ℕ, rudinShapiroT m = 0 → TauCeti.rudinShapiroSign (m + 1) = 1 := by
              intro m
              induction m using Nat.strong_induction_on with
              | ind m ihm =>
                intro hm0
                have hmodd : m % 2 = 1 := by
                  have := hpar_all m
                  omega
                rcases eq_or_ne (m / 4) 0 with hdiv0 | hdiv0
                · rcases (show m = 1 ∨ m = 3 by omega) with rfl | rfl
                  · simpa using TauCeti.rudinShapiroSign_two_pow 1
                  · rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, rudinShapiroT_four_mul_add_three,
                      rudinShapiroT_zero] at hm0
                    norm_num at hm0
                · rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with hm4 | hm4
                  · have hmeq : m = 4 * (m / 4) + 1 := by omega
                    rw [hmeq, rudinShapiroT_four_mul_add_one (by omega)] at hm0
                    have hrec := ihm (m / 4 - 1) (by omega) (by omega)
                    have hqeven : (m / 4) % 2 = 0 := by
                      have := hpar_all (m / 4 - 1)
                      omega
                    have hpow1 : (-1 : ℤ) ^ (m / 4) = 1 := by
                      obtain ⟨w, hw⟩ : ∃ w, m / 4 = 2 * w := ⟨(m / 4) / 2, by omega⟩
                      rw [hw, (even_two_mul w).neg_one_pow]
                    rw [show m + 1 = 2 * (2 * (m / 4) + 1) by omega,
                      TauCeti.rudinShapiroSign_two_mul, TauCeti.rudinShapiroSign_two_mul_add_one,
                      hpow1, one_mul, show m / 4 = m / 4 - 1 + 1 by omega, hrec]
                  · have hmeq : m = 4 * (m / 4) + 3 := by omega
                    rw [hmeq, rudinShapiroT_four_mul_add_three] at hm0
                    have hrec := ihm (m / 4) (by omega) (by omega)
                    rw [show m + 1 = 2 * (2 * (m / 4 + 1)) by omega,
                      TauCeti.rudinShapiroSign_two_mul, TauCeti.rudinShapiroSign_two_mul, hrec]
            have ha1 := hzero_next (q - 1) h0.symm
            rw [show q - 1 + 1 = q by omega] at ha1
            omega
          · omega
      · rw [rudinShapiroT_four_mul_add_one hq1]
        omega
      · rw [rudinShapiroT_four_mul_add_two hq1]
        omega
      · rw [rudinShapiroT_four_mul_add_three]
        omega

/-- Parity invariant $s(n) \equiv n + 1 \pmod 2$ and $t(n) \equiv n + 1 \pmod 2$, so in particular
$s(n) \equiv t(n) \pmod 2$ for every $n \in \mathbb{N}$. -/
theorem rudinShapiroS_and_T_parity (n : ℕ) :
    (rudinShapiroS n + n + 1) % 2 = 0 ∧
      (rudinShapiroT n + n + 1) % 2 = 0 ∧
      (rudinShapiroS n - rudinShapiroT n) % 2 = 0 := by
  have hst : (rudinShapiroS n + n + 1) % 2 = 0 ∧ (rudinShapiroT n + n + 1) % 2 = 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [rudinShapiroS_succ]
        rcases rudinShapiroSign_eq_one_or_neg_one (m + 1) with h | h <;>
          rw [h] <;> push_cast <;> omega
      · rw [rudinShapiroT_succ]
        rcases neg_one_pow_eq_or ℤ (m + 1) with hp | hp <;>
          rcases rudinShapiroSign_eq_one_or_neg_one (m + 1) with hs' | hs' <;>
          rw [hp, hs'] <;> push_cast <;> omega
  exact ⟨hst.1, hst.2, by omega⟩

/-! ### Section 7 & Shared Definitions: Pseudo-Square `m(n)` and Extremal Functions -/

/-- The pseudo-square function $m(n) = [(n)_2]_4$, sending $n \in \mathbb{N}$ to the integer
obtained by interpreting its canonical base-$2$ representation $(n)_2$ in base $4$. -/
def pseudoSquare (n : ℕ) : ℕ :=
  msdValue 4 ((msdDigits 2 n).map fun d ↦ ⟨d.val, by omega⟩)

/-- Unfolded MSD formula for `pseudoSquare`. -/
theorem pseudoSquare_def (n : ℕ) :
    pseudoSquare n = msdValue 4 ((msdDigits 2 n).map fun d ↦ ⟨d.val, by omega⟩) := by
  rfl

/-- Equivalent `Nat.ofDigits 4 (Nat.digits 2 n)` characterization of `pseudoSquare`. -/
theorem pseudoSquare_eq_ofDigits (n : ℕ) :
    pseudoSquare n = Nat.ofDigits 4 (Nat.digits 2 n) := by
  rw [pseudoSquare_def, msdValue_eq_ofDigits_reverse, msdDigits_def, List.map_reverse,
    List.map_reverse, List.reverse_reverse, List.map_map, List.map_map]
  have hmap : List.map ((Fin.val ∘ fun d : Fin 2 ↦ (⟨d.val, by omega⟩ : Fin 4)) ∘ Fin.ofNat 2)
      (Nat.digits 2 n) = Nat.digits 2 n := by
    simpa [Function.comp_def] using Nat.map_val_map_ofNat_digits (b := 2) (by decide) n
  rw [hmap]

@[simp]
theorem pseudoSquare_zero : pseudoSquare 0 = 0 := by
  simp [pseudoSquare_eq_ofDigits]

@[simp]
theorem pseudoSquare_one : pseudoSquare 1 = 1 := by
  simp [pseudoSquare_eq_ofDigits]

@[simp]
theorem pseudoSquare_two_mul (k : ℕ) : pseudoSquare (2 * k) = 4 * pseudoSquare k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [pseudoSquare_eq_ofDigits, pseudoSquare_eq_ofDigits,
      Nat.digits_def' (by decide) (by omega)]
    simp [Nat.ofDigits]

@[simp]
theorem pseudoSquare_two_mul_add_one (k : ℕ) :
    pseudoSquare (2 * k + 1) = 4 * pseudoSquare k + 1 := by
  rw [pseudoSquare_eq_ofDigits, pseudoSquare_eq_ofDigits,
    Nat.digits_def' (by decide) (by omega)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]
  simp [Nat.ofDigits, add_comm]

@[simp]
theorem pseudoSquare_two_pow (k : ℕ) : pseudoSquare (2 ^ k) = 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pseudoSquare_two_mul, ih, pow_succ']

/-- Exact quadratic bounds $n^2 + 2n \le 3 m(n)$ and $m(n) \le n^2$ for the pseudo-square
function, proved by even/odd strong induction on $n$. -/
theorem pseudoSquare_bounds (n : ℕ) :
    n ^ 2 + 2 * n ≤ 3 * pseudoSquare n ∧ pseudoSquare n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · obtain ⟨hlo, hhi⟩ := ih k (by omega)
        rw [pseudoSquare_two_mul]
        exact ⟨by nlinarith, by nlinarith⟩
      · obtain ⟨hlo, hhi⟩ := ih k (by omega)
        rw [pseudoSquare_two_mul_add_one]
        exact ⟨by nlinarith, by nlinarith⟩

/-- Rational division form $(n^2 + 2n) / 3 \le m(n) \le n^2$ of the quadratic bounds on the
pseudo-square function. -/
theorem pseudoSquare_bounds_rat (n : ℕ) :
    ((n : ℚ) ^ 2 + 2 * (n : ℚ)) / 3 ≤ (pseudoSquare n : ℚ) ∧
      (pseudoSquare n : ℚ) ≤ (n : ℚ) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := pseudoSquare_bounds n
  have hlo' : (n : ℚ) ^ 2 + 2 * (n : ℚ) ≤ 3 * (pseudoSquare n : ℚ) := by exact_mod_cast hlo
  have hhi' : (pseudoSquare n : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast hhi
  exact ⟨by linarith, hhi'⟩

/-- Extremal index $M_k = \frac{2}{3}(2^{2k + 2} - 1)$ maximizing $s(n)$ on
$[4^k, 4^{k + 1} - 1]$. -/
def rudinShapiroMaxArg (k : ℕ) : ℕ :=
  2 * (2 ^ (2 * k + 2) - 1) / 3

/-- Unfolded formula for `rudinShapiroMaxArg`. -/
theorem rudinShapiroMaxArg_def (k : ℕ) :
    rudinShapiroMaxArg k = 2 * (2 ^ (2 * k + 2) - 1) / 3 := by
  rfl

/-- Exact divisibility identity $3 M_k = 2(2^{2k + 2} - 1)$ (equivalently
$3 M_k + 2 = 2^{2k + 3}$). -/
theorem three_mul_rudinShapiroMaxArg (k : ℕ) :
    3 * rudinShapiroMaxArg k = 2 * (2 ^ (2 * k + 2) - 1) := by
  have hdvd : 3 ∣ 2 ^ (2 * k + 2) - 1 := by
    induction k with
    | zero => decide
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨4 * c + 1, ?_⟩
      have hpos : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_pow _ 2 (by decide)
      have hpow : 2 ^ (2 * (m + 1) + 2) = 4 * 2 ^ (2 * m + 2) := by ring
      omega
  rw [rudinShapiroMaxArg_def]
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, show 2 * (3 * c) = 3 * (2 * c) by ring, Nat.mul_div_cancel_left _ (by decide)]

/-- Last-occurrence function $\omega(k)$: the supremum (largest $n \in \mathbb{N}$ for $k \ge 1$)
of $\{n \in \mathbb{N} \mid s(n) = k\}$. -/
noncomputable def rudinShapiroOmega (k : ℕ) : ℕ :=
  sSup {n : ℕ | rudinShapiroS n = (k : ℤ)}

/-- Unfolded `sSup` formula for `rudinShapiroOmega`. -/
theorem rudinShapiroOmega_def (k : ℕ) :
    rudinShapiroOmega k = sSup {n : ℕ | rudinShapiroS n = (k : ℤ)} := by
  rfl

/-- First-occurrence function $\alpha(k) = \inf \{n \in \mathbb{N} \mid s(n) = k\}$ for the
Rudin–Shapiro sum $s$. -/
noncomputable def rudinShapiroAlpha (k : ℕ) : ℕ :=
  sInf {n : ℕ | rudinShapiroS n = (k : ℤ)}

/-- Unfolded `sInf` formula for `rudinShapiroAlpha`. -/
theorem rudinShapiroAlpha_def (k : ℕ) :
    rudinShapiroAlpha k = sInf {n : ℕ | rudinShapiroS n = (k : ℤ)} := by
  rfl

/-- First-occurrence function $\alpha'(k) = \inf \{n \in \mathbb{N} \mid t(n) = k\}$ for the
alternating Rudin–Shapiro sum $t$. -/
noncomputable def rudinShapiroAlphaPrime (k : ℕ) : ℕ :=
  sInf {n : ℕ | rudinShapiroT n = (k : ℤ)}

/-- Unfolded `sInf` formula for `rudinShapiroAlphaPrime`. -/
theorem rudinShapiroAlphaPrime_def (k : ℕ) :
    rudinShapiroAlphaPrime k = sInf {n : ℕ | rudinShapiroT n = (k : ℤ)} := by
  rfl

end Papers.arxiv_2302_00405
