module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Aicardi, "Fuss-Catalan
   Triangles", arXiv:2310.07317 (v2), https://arxiv.org/abs/2310.07317v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot

import PaperLib.Combinatorics.Riordan.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Fuss–Catalan Triangles (`arXiv:2310.07317v2`, Sections 1–2)

Formalization of the Catalan triangle and Fuss–Catalan triangles $T^p(n, k)$ via equations
(`E0`), (`E2`), and Proposition `the2` (`E1`), (`E3`), (`E4`) from Sections 1–2 of
Francesca Aicardi, *"Fuss-Catalan Triangles"* (`arXiv:2310.07317v2`).

## Main declarations

- `fussCatalanTriangle`: the triangle $T^p(n, k)$ defined by initial conditions (`E0`) and the
  recurrence (`E2`) (using `Nat.multichoose (p - 1) (k - j)`, agreeing with
  $\binom{k - j + p - 2}{p - 2}$ for $p \ge 2$ and extending cleanly to $p = 1$).
- `fussCatalanTriangle_one_choose_ne`: counterexample showing literal (`E2`) fails at $p = 1$.
- `binom_finite_diff_eq`, `binom_finite_diff_zero_ne`: binomial identity (`E4`) for $m \ge 1$
  used in Proposition `the2`, together with a counterexample at $m = 0$ for all $h \in \mathbb{N}$.
- `fussCatalanTriangle_succ_eq_add_sub`, `fussCatalanTriangleRecZ`, `fussCatalanTriangleRecZ_eq`:
  Proposition `the2`, showing equations (`E0`), (`E1`), and (`E3`) define $T^p(n, k)$ on
  $n \ge 0$, $1 - p \le k \le n$.
- `fussCatalanTriangle_two_eq_catalanTriangle`: equivalence of $T^2(n, k)$ with the shifted
  Catalan triangle `Nat.catalanTriangle (n - 1) k` and recurrences (`tr1`)–(`tr3`).
- `fussCatalanTriangle_one_zero`, `fussCatalanTriangle_one_of_pos`: $p = 1$ evaluations.

## Source correspondence

- `fusscatalantrianglesK.tex`:
  - Eq. `\ref{tr1}`–`\ref{tr3}`: `fussCatalanTriangle_two_zero_right`,
    `fussCatalanTriangle_two_succ_eq_add`, `fussCatalanTriangle_two_succ_eq_sum`,
    `fussCatalanTriangle_two_eq_catalanTriangle`.
  - Eq. `\ref{E0}`–`\ref{E2}` (Definition): `fussCatalanTriangle`,
    `fussCatalanTriangle_zero_zero`, `fussCatalanTriangle_self_of_pos`,
    `fussCatalanTriangle_succ_eq_sum_choose`, `fussCatalanTriangle_one_choose_ne`.
  - Proposition `\ref{the2}` (`\ref{E1}`, `\ref{E3}`, `\ref{E4}`): `binom_finite_diff_eq`,
    `binom_finite_diff_zero_ne`, `fussCatalanTriangle_succ_eq_add_sub`,
    `fussCatalanTriangleRecZ`, `fussCatalanTriangleRecZ_eq`.

## Formalization Notes

- For $p = 1$, equation (`E2`) has lower binomial index $p - 2 = -1$ and (`E4`) sets
  $h = p - 2 = -1$ (`fussCatalanTriangle_one_choose_ne`); using `Nat.multichoose (p - 1) (k - j)`
  matches (`E2`) for all $p \ge 2$ and matches (`E3`) and the $p = 1$ remark at $p = 1$.
- Identity (`E4`) fails at $m = 0$ under the nonnegative-upper-index convention
  (`binom_finite_diff_zero_ne`, where $r = h + 1$ has upper index $h - r = -1 < 0$); the $j = k$
  term separates directly as $T^p(n - 1, k)$ and (`E4`) applies for $j < k$ ($m \ge 1$).
-/

public section

namespace Papers.arxiv_2310_07317

open Finset PowerSeries PaperLib

/-! ### Definition and Boundary Properties (`E0`, `E2`) -/

/-- Entry $T^p(n, k)$ of the order-$p$ Fuss–Catalan triangle, defined by $T^p(0, 0) = 1$,
$T^p(n, n) = 0$ for $n > 0$, and the weighted row recurrence with `Nat.multichoose (p - 1) (k - j)`
(equal to $\binom{k - j + p - 2}{p - 2}$ for $p \ge 2$ and $\delta_{k, j}$ for $p = 1$). -/
def fussCatalanTriangle (p : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    if k < n + 1 then
      ∑ j ∈ range (k + 1),
        Nat.multichoose (p - 1) (k - j) * fussCatalanTriangle p n j
    else 0

/-- Row-`0` characterization for `fussCatalanTriangle`. -/
theorem fussCatalanTriangle_zero_def (p k : ℕ) :
    fussCatalanTriangle p 0 k = if k = 0 then 1 else 0 := by
  cases k <;> rfl

/-- Inductive step characterization for `fussCatalanTriangle`. -/
theorem fussCatalanTriangle_succ_def (p n k : ℕ) :
    fussCatalanTriangle p (n + 1) k =
      if k < n + 1 then
        ∑ j ∈ range (k + 1),
          Nat.multichoose (p - 1) (k - j) * fussCatalanTriangle p n j
      else 0 := by
  rfl

/-- Base condition $T^p(0, 0) = 1$. -/
theorem fussCatalanTriangle_zero_zero (p : ℕ) : fussCatalanTriangle p 0 0 = 1 := by
  rfl

/-- Row `0` vanishes for positive `k`. -/
theorem fussCatalanTriangle_zero_of_pos (p : ℕ) {k : ℕ} (hk : 0 < k) :
    fussCatalanTriangle p 0 k = 0 := by
  rw [fussCatalanTriangle_zero_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hk.ne'

/-- Diagonal condition $T^p(n, n) = 0$ for $n > 0$. -/
@[simp, grind =]
theorem fussCatalanTriangle_self_of_pos (p : ℕ) {n : ℕ} (hn : 0 < n) :
    fussCatalanTriangle p n n = 0 := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n =>
    rw [fussCatalanTriangle_succ_def, ite_eq_right (lt_irrefl _)]

/-- Vanishing above the diagonal: $T^p(n, k) = 0$ for $n < k$. -/
@[simp, grind =]
theorem fussCatalanTriangle_eq_zero_of_lt (p : ℕ) {n k : ℕ} (h : n < k) :
    fussCatalanTriangle p n k = 0 := by
  cases n with
  | zero => exact fussCatalanTriangle_zero_of_pos p h
  | succ n =>
    rw [fussCatalanTriangle_succ_def, ite_eq_right h.not_gt]

/-- Vanishing for $k \ge n$ when $n > 0$. -/
theorem fussCatalanTriangle_eq_zero_of_pos_of_le (p : ℕ) {n k : ℕ} (hn : 0 < n)
    (h : n ≤ k) : fussCatalanTriangle p n k = 0 := by
  rcases h.eq_or_lt with rfl | hlt
  · exact fussCatalanTriangle_self_of_pos p hn
  · exact fussCatalanTriangle_eq_zero_of_lt p hlt

/-- Row recurrence in `Nat.multichoose` form for $0 \le k < n + 1$. -/
theorem fussCatalanTriangle_succ_eq_sum_multichoose (p n : ℕ) {k : ℕ} (hk : k < n + 1) :
    fussCatalanTriangle p (n + 1) k =
      ∑ j ∈ range (k + 1),
        Nat.multichoose (p - 1) (k - j) * fussCatalanTriangle p n j := by
  rw [fussCatalanTriangle_succ_def, ite_eq_left hk]

/-- Binomial row recurrence with coefficients $\binom{k - j + p - 2}{p - 2}$ for $p \ge 2$ and
$0 \le k < n + 1$. -/
theorem fussCatalanTriangle_succ_eq_sum_choose {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {k : ℕ}
    (hk : k < n + 1) :
    fussCatalanTriangle p (n + 1) k =
      ∑ j ∈ range (k + 1),
        (k - j + p - 2).choose (p - 2) * fussCatalanTriangle p n j := by
  rw [fussCatalanTriangle_succ_eq_sum_multichoose p n hk]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub : p - 1 + (k - j) - 1 = k - j + p - 2 := by omega
  have hsym : (k - j + p - 2).choose (k - j) = (k - j + p - 2).choose (p - 2) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [Nat.multichoose_eq, hsub, hsym]

/-- Counterexample showing the literal binomial recurrence fails at $p = 1$: under
$\binom{m}{-1} = 0$ the sum at $(n, k) = (1, 0)$ yields `0 ≠ 1`, while under truncated
natural-number subtraction at $(n, k) = (2, 1)$ it yields `1 ≠ 0`. -/
theorem fussCatalanTriangle_one_choose_ne :
    (∑ j ∈ range (0 + 1), (0 : ℕ) * fussCatalanTriangle 1 0 j ≠ fussCatalanTriangle 1 1 0) ∧
    (∑ j ∈ range (1 + 1),
        (1 - j + 1 - 2).choose (1 - 2) * fussCatalanTriangle 1 1 j ≠
          fussCatalanTriangle 1 2 1) := by
  constructor
  · simp [fussCatalanTriangle_succ_def, fussCatalanTriangle_zero_def]
  · rw [sum_range_succ, sum_range_one,
      fussCatalanTriangle_succ_eq_sum_multichoose 1 1 (by decide), sum_range_succ, sum_range_one]
    simp [fussCatalanTriangle_succ_def, fussCatalanTriangle_zero_def]

/-- Every row begins with $T^p(n, 0) = 1$ for all $p, n \in \mathbb{N}$. -/
@[simp, grind =]
theorem fussCatalanTriangle_zero_right (p n : ℕ) : fussCatalanTriangle p n 0 = 1 := by
  induction n with
  | zero => exact fussCatalanTriangle_zero_zero p
  | succ n ih =>
    rw [fussCatalanTriangle_succ_eq_sum_multichoose p n (Nat.succ_pos n)]
    simp [ih]

/-! ### Binomial Identity (`E4`) and Alternating Horizontal Recurrence (`E3`) -/

private lemma coeff_one_sub_X_pow (h r : ℕ) :
    coeff r ((1 - X : ℤ⟦X⟧) ^ (h + 1)) = (-1 : ℤ) ^ r * ((h + 1).choose r : ℤ) := by
  have hexp : (1 - X : ℤ⟦X⟧) ^ (h + 1) =
      ∑ i ∈ range (h + 2), C ((-1 : ℤ) ^ i * ((h + 1).choose i : ℤ)) * X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun i _ ↦ ?_
    have hneg : (-X : ℤ⟦X⟧) ^ i = C ((-1 : ℤ) ^ i) * X ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow]
      congr 1
      simp
    rw [one_pow, mul_one, hneg, map_mul]
    simp only [map_natCast]
    ring
  rw [hexp, map_sum]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_eq_single r]
  · simp
  · intro b _ hbr
    simp [hbr.symm]
  · intro hr
    have hgt : h + 1 < r := by rw [mem_range] at hr; omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-- Binomial finite-difference identity: for every $h \in \mathbb{N}$ and $m \ge 1$,
$\binom{m + h}{h} = \sum_{r=1}^{h+1} (-1)^{r-1} \binom{h+1}{r} \binom{m + h - r}{h}$. -/
theorem binom_finite_diff_eq (h : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((m + h).choose h : ℤ) =
      ∑ r ∈ Icc 1 (h + 1),
        (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) * ((m + h - r).choose h : ℤ) := by
  let S : ℤ⟦X⟧ := PowerSeries.mk fun s ↦ (s.choose h : ℤ)
  have hS : S = X ^ h * Combinatorics.invOneSubX ℤ ^ (h + 1) := by
    rw [Combinatorics.invOneSubX_pow_succ ℤ h]
    ext s
    rw [coeff_mk, coeff_X_pow_mul']
    split_ifs with hs
    · rw [coeff_mk, Nat.sub_add_cancel hs]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs)]
  have hprod : (1 - X : ℤ⟦X⟧) ^ (h + 1) * S = X ^ h := by
    calc
      (1 - X : ℤ⟦X⟧) ^ (h + 1) * S
        = X ^ h * ((1 - X : ℤ⟦X⟧) * Combinatorics.invOneSubX ℤ) ^ (h + 1) := by
          rw [hS, mul_pow]; ring
      _ = X ^ h := by rw [Combinatorics.one_sub_X_mul_invOneSubX, one_pow, mul_one]
  have hzero : coeff (m + h) ((1 - X : ℤ⟦X⟧) ^ (h + 1) * S) = 0 := by
    rw [hprod, coeff_X_pow, ite_eq_right_iff]
    intro heq
    omega
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
    coeff x ((1 - X : ℤ⟦X⟧) ^ (h + 1)) * coeff y S)] at hzero
  have htrunc :
      ∑ r ∈ range (m + h + 1),
        coeff r ((1 - X : ℤ⟦X⟧) ^ (h + 1)) * coeff (m + h - r) S =
      ∑ r ∈ range (h + 2),
        (-1 : ℤ) ^ r * ((h + 1).choose r : ℤ) * ((m + h - r).choose h : ℤ) := by
    have hsub : range (h + 2) ⊆ range (m + h + 1) := fun r hr ↦ by
      rw [mem_range] at hr ⊢; omega
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun r _ ↦ ?_
      rw [coeff_one_sub_X_pow, coeff_mk]
    · intro r hr hnr
      rw [mem_range] at hr hnr
      rw [coeff_one_sub_X_pow, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [htrunc] at hzero
  have hsplit : range (h + 2) = insert 0 (Icc 1 (h + 1)) := by
    ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp)] at hzero
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero] at hzero
  have hneg :
      ∑ r ∈ Icc 1 (h + 1),
        (-1 : ℤ) ^ r * ((h + 1).choose r : ℤ) * ((m + h - r).choose h : ℤ) =
      - ∑ r ∈ Icc 1 (h + 1),
          (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) * ((m + h - r).choose h : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hp : (-1 : ℤ) ^ r = -((-1 : ℤ) ^ (r - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
      ring
    rw [hp]; ring
  rw [hneg] at hzero
  linarith

/-- Counterexample showing the finite-difference binomial identity fails at $m = 0$ for every
$h \in \mathbb{N}$ under the nonnegative-upper-index convention $\binom{n}{h} = 0$ for $n < 0$:
the left-hand side equals `1` while every right-hand summand vanishes. -/
theorem binom_finite_diff_zero_ne (h : ℕ) :
    ((0 + h).choose h : ℤ) ≠
      ∑ r ∈ Icc 1 (h + 1),
        (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
          (if r ≤ h then ((0 + h - r).choose h : ℤ) else 0) := by
  have hsum :
      ∑ r ∈ Icc 1 (h + 1),
        (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
          (if r ≤ h then ((0 + h - r).choose h : ℤ) else 0) = 0 := by
    refine sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    split_ifs with hrh
    · have hlt : h - r < h := by omega
      rw [Nat.zero_add, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · simp
  rw [hsum, Nat.zero_add, Nat.choose_self]
  norm_num

/-- Alternating signed horizontal recurrence: for $p \ge 1$, $n \ge 0$, and $0 \le k < n + 1$,
$$T^p(n+1, k) = T^p(n, k) + \sum_{j=1}^{p-1} (-1)^{j-1} \binom{p-1}{j} T^p(n+1, k-j),$$
with terms having $k < j$ vanishing. -/
theorem fussCatalanTriangle_succ_eq_add_sub {p : ℕ} (hp : 1 ≤ p) (n : ℕ) {k : ℕ}
    (hk : k < n + 1) :
    (fussCatalanTriangle p (n + 1) k : ℤ) =
      (fussCatalanTriangle p n k : ℤ) +
        ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
            (if j ≤ k then (fussCatalanTriangle p (n + 1) (k - j) : ℤ) else 0) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [fussCatalanTriangle_succ_eq_sum_multichoose 1 n hk]
    simp only [Nat.sub_self, Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, add_zero]
    rw [sum_eq_single k]
    · simp
    · intro j hj hjk
      have hj_lt : j < k := by rw [mem_range] at hj; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj_lt)
      rw [hd, Nat.multichoose_zero_succ, zero_mul]
    · simp
  · set h : ℕ := p - 2
    have hh : h = p - 2 := rfl
    have hp_eq : p - 1 = h + 1 := by omega
    rw [hp_eq]
    have hinner :
        ∑ r ∈ Icc 1 (h + 1),
          (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
            (if r ≤ k then (fussCatalanTriangle p (n + 1) (k - r) : ℤ) else 0) =
        ∑ r ∈ Icc 1 (h + 1),
          ∑ j ∈ range k,
            (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
              (((k - j + h - r).choose h : ℤ) * (fussCatalanTriangle p n j : ℤ)) := by
      refine sum_congr rfl fun r hr ↦ ?_
      have ⟨hr1, hr2⟩ := mem_Icc.mp hr
      split_ifs with hrk
      · rw [fussCatalanTriangle_succ_eq_sum_choose hp2 n (by omega)]
        push_cast
        rw [mul_sum]
        have hsub : range (k - r + 1) ⊆ range k := fun j hj ↦ by
          rw [mem_range] at hj ⊢; omega
        rw [← sum_subset hsub]
        · refine sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ k - r := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have heq : k - r - j + p - 2 = k - j + h - r := by omega
          rw [heq, ← hh]
        · intro j hj hnj
          rw [mem_range] at hj hnj
          have hkr_add : k - r + r = k := Nat.sub_add_cancel hrk
          have hkj : k - j < r := by omega
          have hpos : 0 < h := by omega
          have hlt : k - j + h - r < h := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
      · rw [mul_zero]
        symm
        refine sum_eq_zero fun j hj ↦ ?_
        rw [mem_range] at hj
        have hkj : k - j < r := by omega
        have hpos : 0 < h := by omega
        have hlt : k - j + h - r < h := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hinner, sum_comm]
    have hswap :
        ∑ j ∈ range k,
          ∑ r ∈ Icc 1 (h + 1),
            (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
              (((k - j + h - r).choose h : ℤ) * (fussCatalanTriangle p n j : ℤ)) =
        ∑ j ∈ range k,
          ((k - j + h).choose h : ℤ) * (fussCatalanTriangle p n j : ℤ) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hm : 1 ≤ k - j := by rw [mem_range] at hj; omega
      have hpull :
          ∑ r ∈ Icc 1 (h + 1),
            (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
              (((k - j + h - r).choose h : ℤ) * (fussCatalanTriangle p n j : ℤ)) =
          (∑ r ∈ Icc 1 (h + 1),
            (-1 : ℤ) ^ (r - 1) * ((h + 1).choose r : ℤ) *
              ((k - j + h - r).choose h : ℤ)) * (fussCatalanTriangle p n j : ℤ) := by
        rw [sum_mul]; refine sum_congr rfl fun r _ ↦ by ring
      rw [hpull, ← binom_finite_diff_eq h hm]
    rw [hswap, fussCatalanTriangle_succ_eq_sum_choose hp2 n hk]
    push_cast
    rw [sum_range_succ]
    simp only [Nat.sub_self, zero_add, ← hh, Nat.choose_self, Nat.cast_one, one_mul]
    have hmatch :
        ∑ j ∈ range k, ((k - j + p - 2).choose h : ℤ) * (fussCatalanTriangle p n j : ℤ) =
        ∑ j ∈ range k, ((k - j + h).choose h : ℤ) * (fussCatalanTriangle p n j : ℤ) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := mem_range.mp hj
      rw [show k - j + p - 2 = k - j + h by omega]
    rw [hmatch]
    ring

private def rowRecZAux (p : ℕ) (prev : ℕ → ℤ) : ℕ → ℤ
  | 0 => prev 0
  | k + 1 =>
    prev (k + 1) +
      ∑ j ∈ (Icc 1 (p - 1)).attach,
        (-1 : ℤ) ^ (j.1 - 1) * ((p - 1).choose j.1 : ℤ) *
          (if j.1 ≤ k + 1 then rowRecZAux p prev (k + 1 - j.1) else 0)
termination_by k => k
decreasing_by
  have hj1 : 1 ≤ j.1 := (mem_Icc.mp j.2).1
  omega

private lemma rowRecZAux_succ (p : ℕ) (prev : ℕ → ℤ) (k : ℕ) :
    rowRecZAux p prev (k + 1) =
      prev (k + 1) +
        ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
            (if j ≤ k + 1 then rowRecZAux p prev (k + 1 - j) else 0) := by
  rw [rowRecZAux]
  congr 1
  exact sum_attach (Icc 1 (p - 1)) fun j ↦
    (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
      (if j ≤ k + 1 then rowRecZAux p prev (k + 1 - j) else 0)

/-- Direct integer-column definition of $T^p(n, k)$ for $n \ge 0$ and $k \in \mathbb{Z}$ from
initial boundary values and the alternating signed horizontal recurrence. -/
def fussCatalanTriangleRecZ (p : ℕ) : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    if 0 ≤ k ∧ k < (n + 1 : ℤ) then
      rowRecZAux p (fun j ↦ fussCatalanTriangleRecZ p n (j : ℤ)) k.toNat
    else 0

/-- Definitional unfolding for `fussCatalanTriangleRecZ` at `n = 0`. -/
theorem fussCatalanTriangleRecZ_zero (p : ℕ) (k : ℤ) :
    fussCatalanTriangleRecZ p 0 k = if k = 0 then 1 else 0 := by
  rfl

/-- Vanishing on negative columns: `fussCatalanTriangleRecZ p n k = 0` for $k < 0$ (in
particular $k = -j$ for $j = 1, \dots, p - 1$). -/
@[simp, grind =]
theorem fussCatalanTriangleRecZ_of_neg (p n : ℕ) {k : ℤ} (hk : k < 0) :
    fussCatalanTriangleRecZ p n k = 0 := by
  cases n with
  | zero => simp [fussCatalanTriangleRecZ_zero, hk.ne]
  | succ n => rw [fussCatalanTriangleRecZ, ite_eq_right_iff]; intro h; omega

/-- Diagonal vanishing for `fussCatalanTriangleRecZ`: `T^p(n, n) = 0` for `n > 0`. -/
@[simp, grind =]
theorem fussCatalanTriangleRecZ_self_of_pos (p : ℕ) {n : ℕ} (hn : 0 < n) :
    fussCatalanTriangleRecZ p n (n : ℤ) = 0 := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n => rw [fussCatalanTriangleRecZ, ite_eq_right_iff]; intro h; omega

/-- Alternating signed horizontal recurrence for `fussCatalanTriangleRecZ` when $n \ge 0$ and
$0 \le k < n + 1$. -/
theorem fussCatalanTriangleRecZ_succ_eq (p n : ℕ) {k : ℕ} (hk : k < n + 1) :
    fussCatalanTriangleRecZ p (n + 1) (k : ℤ) =
      fussCatalanTriangleRecZ p n (k : ℤ) +
        ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
            fussCatalanTriangleRecZ p (n + 1) ((k : ℤ) - (j : ℤ)) := by
  have hk_cond : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) < (n + 1 : ℤ) := by omega
  rw [fussCatalanTriangleRecZ, ite_eq_left hk_cond, Int.toNat_natCast]
  cases k with
  | zero =>
    rw [rowRecZAux]
    have hsum :
        ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
            fussCatalanTriangleRecZ p (n + 1) ((0 : ℤ) - (j : ℤ)) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      rw [fussCatalanTriangleRecZ_of_neg _ _ (by omega), mul_zero]
    rw [Nat.cast_zero]
    rw [hsum, add_zero]
  | succ k =>
    rw [rowRecZAux_succ]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjk
    · have hksub : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - (j : ℤ) ∧
          ((k + 1 : ℕ) : ℤ) - (j : ℤ) < (n + 1 : ℤ) := by omega
      have heq : (((k + 1 : ℕ) : ℤ) - (j : ℤ)).toNat = k + 1 - j := by omega
      rw [fussCatalanTriangleRecZ, ite_eq_left hksub, heq]
    · rw [fussCatalanTriangleRecZ_of_neg _ _ (by omega), mul_zero]

/-- Uniqueness of the alternating signed horizontal recurrence: any `f : ℕ → ℕ → ℤ` satisfying
`f 0 0 = 1`, `f (n + 1) (n + 1) = 0`, and the signed horizontal recurrence coincides with
`fussCatalanTriangle` for `p ≥ 1` and `k ≤ n`. -/
theorem eq_fussCatalanTriangle_of_rec_E3 {p : ℕ} (hp : 1 ≤ p) (f : ℕ → ℕ → ℤ)
    (hf0 : f 0 0 = 1) (hfdiag : ∀ n, f (n + 1) (n + 1) = 0)
    (hfrec : ∀ n k, k < n + 1 →
      f (n + 1) k = f n k + ∑ j ∈ Icc 1 (p - 1),
        (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
          (if j ≤ k then f (n + 1) (k - j) else 0)) :
    ∀ n k, k ≤ n → f n k = (fussCatalanTriangle p n k : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa using hf0
  | succ n ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [hfdiag n]
    · induction k using Nat.strong_induction_on with
      | _ k ihk =>
        rw [hfrec n k hlt, fussCatalanTriangle_succ_eq_add_sub hp n hlt,
          ih k (Nat.lt_succ_iff.mp hlt)]
        congr 1
        refine sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        split_ifs with hjk
        · rw [ihk (k - j) (by omega) (by omega) (by omega)]
        · rfl

/-- Equivalence between `fussCatalanTriangleRecZ p n k` and `(fussCatalanTriangle p n k.toNat : ℤ)`
for $k \ge 0$ (and `0` for $k < 0$), for every $p \ge 1$. -/
theorem fussCatalanTriangleRecZ_eq {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (k : ℤ) :
    fussCatalanTriangleRecZ p n k =
      if 0 ≤ k then (fussCatalanTriangle p n k.toNat : ℤ) else 0 := by
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.toNat_natCast]
    by_cases hm : m ≤ n
    · refine eq_fussCatalanTriangle_of_rec_E3 hp (fun a b ↦ fussCatalanTriangleRecZ p a b)
        rfl (fun a ↦ fussCatalanTriangleRecZ_self_of_pos p (Nat.succ_pos a))
        (fun a b hb ↦ ?_) n m hm
      rw [fussCatalanTriangleRecZ_succ_eq p a hb]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjb
      · rw [show (b : ℤ) - (j : ℤ) = ((b - j : ℕ) : ℤ) by omega]
      · rw [fussCatalanTriangleRecZ_of_neg _ _ (by omega)]
    · have hgt : n < m := Nat.lt_of_not_ge hm
      rw [fussCatalanTriangle_eq_zero_of_lt p hgt]
      cases n with
      | zero => simp [fussCatalanTriangleRecZ_zero, hgt.ne']
      | succ n =>
        rw [Nat.cast_zero, fussCatalanTriangleRecZ, ite_eq_right (by omega)]
  · exact fussCatalanTriangleRecZ_of_neg p n (lt_of_not_ge hk)

/-! ### Catalan Triangle (`p = 2`, Eqs. `tr1`–`tr3`) and `p = 1` -/

/-- Catalan triangle left-boundary condition $T^2(n, 0) = 1$. -/
theorem fussCatalanTriangle_two_zero_right (n : ℕ) : fussCatalanTriangle 2 n 0 = 1 :=
  fussCatalanTriangle_zero_right 2 n

/-- Catalan triangle recurrence $T^2(n + 1, k) = T^2(n + 1, k - 1) + T^2(n, k)$ for
$1 \le k < n + 1$. -/
theorem fussCatalanTriangle_two_succ_eq_add (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n + 1) :
    fussCatalanTriangle 2 (n + 1) k =
      fussCatalanTriangle 2 (n + 1) (k - 1) + fussCatalanTriangle 2 n k := by
  have h := fussCatalanTriangle_succ_eq_add_sub (p := 2) (by decide) n hk2
  simp only [Nat.sub_self, Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one, mul_one,
    one_mul, pow_zero, ite_eq_left hk1] at h
  omega

/-- Catalan triangle sum recurrence $T^2(n + 1, k) = \sum_{j=0}^k T^2(n, j)$ for
$0 \le k < n + 1$. -/
theorem fussCatalanTriangle_two_succ_eq_sum (n : ℕ) {k : ℕ} (hk : k < n + 1) :
    fussCatalanTriangle 2 (n + 1) k =
      ∑ j ∈ range (k + 1), fussCatalanTriangle 2 n j := by
  simpa using fussCatalanTriangle_succ_eq_sum_choose (p := 2) (by decide) n hk

/-- Identity $T^2(n, k) = \mathrm{catalanTriangle}(n - 1, k)$ for all $n > 0$ and
$k \in \mathbb{N}$. -/
theorem fussCatalanTriangle_two_eq_catalanTriangle {n : ℕ} (hn : 0 < n) (k : ℕ) :
    fussCatalanTriangle 2 n k = Nat.catalanTriangle (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  rw [Nat.succ_sub_one]
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [fussCatalanTriangle_eq_zero_of_pos_of_le 2 Nat.one_pos (Nat.succ_le_succ (Nat.zero_le k)),
        Nat.catalanTriangle_eq_zero_of_lt (Nat.succ_pos k)]
  | succ m ih =>
    by_cases hk : k ≤ m + 1
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [fussCatalanTriangle_two_succ_eq_sum (m + 1) (lt_add_one (m + 1)),
          Nat.catalanTriangle_self, ← Nat.sum_catalanTriangle_eq_catalan_succ m, sum_range_succ,
          fussCatalanTriangle_self_of_pos 2 (Nat.succ_pos m), add_zero]
        exact sum_congr rfl fun j _ ↦ ih j
      · induction k with
        | zero => simp
        | succ k ihk =>
          have hrec := Nat.catalanTriangle_succ_recurrence (n := m) (k := k + 1)
            (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hrec
          rw [fussCatalanTriangle_two_succ_eq_add (m + 1) (Nat.succ_pos k) (by omega),
            show k.succ - 1 = k by omega, show k.succ = k + 1 by rfl,
            ihk (by omega) (by omega), ih (k + 1), ← hrec]
    · rw [fussCatalanTriangle_eq_zero_of_pos_of_le 2 (Nat.succ_pos _) (by omega),
        Nat.catalanTriangle_eq_zero_of_lt (by omega)]

/-- Left-column evaluation at $p = 1$: $T^1(n, 0) = 1$ for every $n \in \mathbb{N}$. -/
theorem fussCatalanTriangle_one_zero (n : ℕ) : fussCatalanTriangle 1 n 0 = 1 :=
  fussCatalanTriangle_zero_right 1 n

/-- Off-column vanishing at $p = 1$: $T^1(n, k) = 0$ for every $k > 0$. -/
theorem fussCatalanTriangle_one_of_pos (n : ℕ) {k : ℕ} (hk : 0 < k) :
    fussCatalanTriangle 1 n k = 0 := by
  induction n with
  | zero => exact fussCatalanTriangle_zero_of_pos 1 hk
  | succ n ih =>
    by_cases hlt : k < n + 1
    · rw [fussCatalanTriangle_succ_eq_sum_multichoose 1 n hlt, Nat.sub_self]
      have hsum :
          ∑ j ∈ range (k + 1), Nat.multichoose 0 (k - j) * fussCatalanTriangle 1 n j =
            fussCatalanTriangle 1 n k := by
        rw [sum_eq_single k]
        · simp
        · intro j hj hjk
          have hj_lt : j < k := by rw [mem_range] at hj; omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj_lt)
          rw [hd, Nat.multichoose_zero_succ, zero_mul]
        · simp
      rw [hsum, ih]
    · exact fussCatalanTriangle_eq_zero_of_pos_of_le 1 (Nat.succ_pos n) (by omega)

end Papers.arxiv_2310_07317
