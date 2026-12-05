module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Product and Exponential-Series Estimates

Formalizes the three combinatorial and series estimates of Section 4 (`Lemmas 4.1, 4.2, and 4.3`)
of *Implementations of Derivations on the Quantum Annulus* (`arXiv:2301.08655`):

* `qProd n l` (`q_n(l)`): the ratio of squared half-integer products
  `((1/2)^2 ... (n - 1/2)^2) / ((l - 1/2)^2 ... (l - n + 1/2)^2)` for `0 ≤ l ≤ n`, its odd
  double-factorial identity, lower bound `1 ≤ q_n(l)`, upper bound `q_n(l) ≤ 2l * choose (2n) (2l)`
  for `1 ≤ l ≤ n` (and `q_n(0) = 1`), and ratio bound `q_n(j) / q_n(l) ≤ q_l(j)`.
* `iSum γ m j` (`I_m(j)`): the binomial exponential series `∑' k, choose (k + 2j + m) m * e^(-γk/2)`
  and its bound `I_m(j) ≤ choose (2j + m) m / (1 - e^(-γ/2))^(m + 1)`.
* `jSum γ n j` (`J_n(j)`): the shifted half-integer product series and its uniform bound
  `J_n(j) ≤ (2n + 1) / (1 - e^(-γ/2))^(2n + 1)`.

## Main declarations

* `Papers.«arxiv-2301.08655».qProd`
* `Papers.«arxiv-2301.08655».qProd_eq_odd_prod`
* `Papers.«arxiv-2301.08655».one_le_qProd`
* `Papers.«arxiv-2301.08655».qProd_le_two_mul_choose`
* `Papers.«arxiv-2301.08655».qProd_le_max_one_two_mul_choose`
* `Papers.«arxiv-2301.08655».qProd_div_qProd_le_qProd`
* `Papers.«arxiv-2301.08655».qProd_div_qProd_le`
* `Papers.«arxiv-2301.08655».iSum`
* `Papers.«arxiv-2301.08655».iSum_le`
* `Papers.«arxiv-2301.08655».jSum`
* `Papers.«arxiv-2301.08655».jSum_le`

## Source correspondence

* `Implem_Der_Annulus.tex` (Section 4.1–4.2):
  * `\label{lem1}` (lines 470–492, proof lines 684–734): `qProd`, `qProd_eq_odd_prod`,
    `one_le_qProd`, `qProd_le_two_mul_choose`, `qProd_div_qProd_le_qProd`, `qProd_div_qProd_le`.
  * `\label{lem2}` (lines 738–789): `iSum`, `iSum_le`.
  * `\label{lem3}` (lines 494–503, proof lines 791–814): `jSum`, `jSum_le`.

## Formalization notes

* In Lemma 4.1 (`\label{lem1}`), item (2) `q_n(l) ≤ 2l * choose (2n) (2l)` holds for `1 ≤ l ≤ n`,
  while at `l = 0` one has `q_n(0) = 1 > 0 = 2 * 0 * choose (2n) 0`;
  `qProd_le_max_one_two_mul_choose` covers all `0 ≤ l ≤ n`.
* In Lemma 4.1 (`\label{lem1}`), item (3) states `q_n(j) / q_n(l) ≤ choose (2n) (2l)` (and the
  proof writes `choose (2l) (2j)`), whereas for `n = l = 2, j = 1` we have `q_2(1) / q_2(2) = 9`,
  exceeding both `choose 4 4 = 1` and `choose 4 2 = 6`; `qProd_div_qProd_le_qProd` and
  `qProd_div_qProd_le` prove `q_n(j) / q_n(l) ≤ q_l(j) ≤ max 1 (2j) * choose (2l) (2j)`.
-/

public section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2301_08655

section QProd

private theorem prod_range_two_mul_split (f : ℕ → ℝ) (l : ℕ) :
    ∏ k ∈ range (2 * l), f k = (∏ k ∈ range l, f (2 * k)) * (∏ k ∈ range l, f (2 * k + 1)) := by
  induction l with
  | zero => simp
  | succ m ihm =>
    have hstep : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hstep, prod_range_succ, prod_range_succ, ihm, prod_range_succ, prod_range_succ]
    ring

/-- The combinatorial ratio `q_n(l) = ∏_{k < n} ((k + 1/2)^2 / (l - k - 1/2)^2)` for `l, n : ℕ`. -/
noncomputable def qProd (n l : ℕ) : ℝ :=
  ∏ k ∈ range n, ((k : ℝ) + 1 / 2) ^ 2 / ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2

/-- Definitional formula for `qProd`. -/
theorem qProd_def (n l : ℕ) :
    qProd n l = ∏ k ∈ range n, ((k : ℝ) + 1 / 2) ^ 2 / ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2 := by
  rfl

/-- At `l = 0`, `q_n(0) = 1`. -/
@[simp]
theorem qProd_zero_right (n : ℕ) : qProd n 0 = 1 := by
  rw [qProd_def]
  refine prod_eq_one fun k _ ↦ ?_
  have hne : (-(k : ℝ) - 1 / 2) ^ 2 ≠ 0 := by
    have : (k : ℝ) + 1 / 2 > 0 := by positivity
    nlinarith
  have heq : ((k : ℝ) + 1 / 2) ^ 2 = (-(k : ℝ) - 1 / 2) ^ 2 := by ring
  simp only [Nat.cast_zero, zero_sub]
  rw [heq, div_self hne]

/-- At `l = n`, `q_n(n) = 1`. -/
@[simp]
theorem qProd_self (n : ℕ) : qProd n n = 1 := by
  rw [qProd_def, prod_div_distrib, div_eq_one_iff_eq]
  · rw [← prod_range_reflect (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) ^ 2) n]
    refine prod_congr rfl fun k hk ↦ ?_
    have hk' : k < n := mem_range.mp hk
    have hcast : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    ring
  · refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
    by_cases hlt : k < n
    · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      have : 0 < (n : ℝ) - (k : ℝ) - 1 / 2 := by linarith
      positivity
    · have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hlt
      have : (n : ℝ) - (k : ℝ) - 1 / 2 < 0 := by linarith
      exact pow_ne_zero 2 (by linarith)

/-- Inductive recurrence `q_n(l + 1) = q_n(l) * ((2n - 2l - 1) / (2l + 1))^2` for `l < n`. -/
theorem qProd_succ_right {n l : ℕ} (hl : l < n) :
    qProd n (l + 1) = qProd n l * ((2 * (n : ℝ) - 2 * (l : ℝ) - 1) / (2 * (l : ℝ) + 1)) ^ 2 := by
  rw [qProd_def, qProd_def, prod_div_distrib, prod_div_distrib]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hden1 : ∏ k ∈ range (m + 1), (((l + 1 : ℕ) : ℝ) - (k : ℝ) - 1 / 2) ^ 2 =
      ((l : ℝ) + 1 / 2) ^ 2 * ∏ k ∈ range m, ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2 := by
    rw [prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ, add_sub_add_right_eq_sub]
    ring
  have hden0 : ∏ k ∈ range (m + 1), ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2 =
      (∏ k ∈ range m, ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2) *
        ((l : ℝ) - (m : ℝ) - 1 / 2) ^ 2 := by
    rw [prod_range_succ]
  have hp_ne : ∏ k ∈ range m, ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2 ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
    by_cases hlt : k ≤ l
    · by_cases hkl : k = l
      · subst hkl; norm_num
      · have : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ l)
        have : 0 < (l : ℝ) - (k : ℝ) - 1 / 2 := by linarith
        positivity
    · have : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : l + 1 ≤ k)
      have : (l : ℝ) - (k : ℝ) - 1 / 2 < 0 := by linarith
      exact pow_ne_zero 2 (by linarith)
  have hl_ne : ((l : ℝ) + 1 / 2) ^ 2 ≠ 0 := by positivity
  have d_ne : ((l : ℝ) - (m : ℝ) - 1 / 2) ^ 2 ≠ 0 := by
    by_cases hlm : l ≤ m
    · by_cases heq : l = m
      · subst heq; norm_num
      · have : (l : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : l + 1 ≤ m)
        have : (l : ℝ) - (m : ℝ) - 1 / 2 < 0 := by linarith
        exact pow_ne_zero 2 (by linarith)
    · have : (m : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ l)
      have : 0 < (l : ℝ) - (m : ℝ) - 1 / 2 := by linarith
      positivity
  rw [hden1, hden0]
  have hsq1 : (2 * (l : ℝ) + 1) ^ 2 = 4 * ((l : ℝ) + 1 / 2) ^ 2 := by ring
  have hsq2 : (2 * ((m + 1 : ℕ) : ℝ) - 2 * (l : ℝ) - 1) ^ 2 =
      4 * ((l : ℝ) - (m : ℝ) - 1 / 2) ^ 2 := by push_cast; ring
  rw [div_pow, hsq1, hsq2, div_mul_div_comm]
  set A := ∏ k ∈ range (m + 1), ((k : ℝ) + 1 / 2) ^ 2
  set B := ∏ k ∈ range m, ((l : ℝ) - (k : ℝ) - 1 / 2) ^ 2
  set c := ((l : ℝ) + 1 / 2) ^ 2
  set d := ((l : ℝ) - (m : ℝ) - 1 / 2) ^ 2
  have hc4 : 4 * c ≠ 0 := mul_ne_zero four_ne_zero hl_ne
  rw [div_eq_div_iff (mul_ne_zero hl_ne hp_ne) (mul_ne_zero (mul_ne_zero hp_ne d_ne) hc4)]
  ring

/-- **Odd double-factorial product identity** (`Lemma 4.1`, eq. 477): for `0 ≤ l ≤ n`,
`q_n(l) = (∏_{k < l} (2(n - l + k) + 1))^2 / (∏_{k < l} (2k + 1))^2`. -/
theorem qProd_eq_odd_prod {n l : ℕ} (hl : l ≤ n) :
    qProd n l = (∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 /
      (∏ k ∈ range l, (2 * k + 1 : ℝ)) ^ 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [qProd_succ_right (by omega), ih (by omega)]
    have hnum_step : ∏ k ∈ range (l + 1), (2 * (n - (l + 1) + k : ℕ) + 1 : ℝ) =
        (2 * (n - (l + 1) : ℕ) + 1 : ℝ) *
          ∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ) := by
      rw [prod_range_succ']
      simp only [add_zero, mul_comm]
      congr 1
      refine prod_congr rfl fun k _ ↦ ?_
      have hidx : n - (l + 1) + (k + 1) = n - l + k := by omega
      rw [hidx]
    have hden_step : ∏ k ∈ range (l + 1), (2 * k + 1 : ℝ) =
        (∏ k ∈ range l, (2 * k + 1 : ℝ)) * (2 * l + 1 : ℝ) := by
      rw [prod_range_succ]
    have hden_ne : (∏ k ∈ range l, (2 * k + 1 : ℝ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ ↦ by positivity)
    have hl_ne : (2 * (l : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hcast : ((n - (l + 1) : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    rw [hnum_step, hden_step, hcast, mul_pow, mul_pow, div_pow, div_mul_div_comm]
    simp only [Nat.cast_add]
    set P := ∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ)
    set Q := ∏ k ∈ range l, (2 * (k : ℝ) + 1)
    rw [div_eq_div_iff (mul_ne_zero hden_ne hl_ne) (mul_ne_zero hden_ne hl_ne)]
    ring

/-- **Lower bound** (`Lemma 4.1(1)`): `1 ≤ q_n(l)` for all `0 ≤ l ≤ n`. -/
theorem one_le_qProd {n l : ℕ} (hl : l ≤ n) : 1 ≤ qProd n l := by
  rw [qProd_eq_odd_prod hl, one_le_div (pow_pos (prod_pos fun k _ ↦ by positivity) 2)]
  gcongr with k _
  exact_mod_cast (by omega : k ≤ n - l + k)

/-- **Binomial upper bound** (`Lemma 4.1(2)`): for `1 ≤ l ≤ n`,
`q_n(l) ≤ 2 * l * Nat.choose (2 * n) (2 * l)`. -/
theorem qProd_le_two_mul_choose {n l : ℕ} (hl0 : 1 ≤ l) (hl : l ≤ n) :
    qProd n l ≤ (2 * (l : ℝ)) * (Nat.choose (2 * n) (2 * l) : ℝ) := by
  have hnum : (∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 ≤
      ∏ k ∈ range (2 * l), ((2 * (n - l) + k + 1 : ℕ) : ℝ) := by
    rw [prod_range_two_mul_split, sq]
    have h1 : (∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ)) =
        ∏ k ∈ range l, ((2 * (n - l) + 2 * k + 1 : ℕ) : ℝ) :=
      prod_congr rfl fun k _ ↦ by
        exact_mod_cast (by omega : 2 * (n - l + k) + 1 = 2 * (n - l) + 2 * k + 1)
    have h2 : (∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ)) ≤
        ∏ k ∈ range l, ((2 * (n - l) + (2 * k + 1) + 1 : ℕ) : ℝ) := by
      gcongr with k _
      exact_mod_cast (by omega : 2 * (n - l + k) + 1 ≤ 2 * (n - l) + (2 * k + 1) + 1)
    rw [← h1]
    exact mul_le_mul_of_nonneg_left h2 (prod_nonneg fun k _ ↦ by positivity)
  have hden : (∏ k ∈ range (2 * l), ((k + 1 : ℕ) : ℝ)) ≤
      (2 * (l : ℝ)) * (∏ k ∈ range l, (2 * k + 1 : ℝ)) ^ 2 := by
    rw [prod_range_two_mul_split, sq]
    have hodd : (∏ k ∈ range l, ((2 * k + 1 : ℕ) : ℝ)) =
        ∏ k ∈ range l, (2 * k + 1 : ℝ) :=
      prod_congr rfl fun k _ ↦ by push_cast; ring
    have heven : (∏ k ∈ range l, ((2 * k + 1 + 1 : ℕ) : ℝ)) =
        ∏ k ∈ range l, (2 * (k : ℝ) + 2) :=
      prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [hodd, heven]
    have heven_le : (∏ k ∈ range l, (2 * (k : ℝ) + 2)) ≤
        (2 * (l : ℝ)) * (∏ k ∈ range l, (2 * k + 1 : ℝ)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [prod_range_succ, prod_range_succ']
      simp only [mul_zero, zero_add, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      have h1 : (∏ k ∈ range m, (2 * (k : ℝ) + 2)) ≤
          ∏ k ∈ range m, (2 * ((k : ℝ) + 1) + 1) := by
        have hrw : ∀ k : ℕ, 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 := fun k ↦ by ring
        simp_rw [hrw]
        gcongr
        norm_num
      have hcalc : (∏ k ∈ range m, (2 * (k : ℝ) + 2)) * (2 * (m : ℝ) + 2) ≤
          2 * ((m.succ : ℕ) : ℝ) * (1 * ∏ k ∈ range m, (2 * ((k : ℝ) + 1) + 1)) := by
        calc (∏ k ∈ range m, (2 * (k : ℝ) + 2)) * (2 * (m : ℝ) + 2)
            ≤ (∏ k ∈ range m, (2 * ((k : ℝ) + 1) + 1)) * (2 * ((m : ℝ) + 1)) := by
              refine mul_le_mul h1 ?_ (by positivity) (prod_nonneg fun k _ ↦ by positivity)
              linarith
          _ = 2 * ((m.succ : ℕ) : ℝ) * (1 * ∏ k ∈ range m, (2 * ((k : ℝ) + 1) + 1)) := by
              push_cast; ring
      simpa [one_mul] using hcalc
    calc (∏ k ∈ range l, (2 * k + 1 : ℝ)) * (∏ k ∈ range l, (2 * (k : ℝ) + 2))
        ≤ (∏ k ∈ range l, (2 * k + 1 : ℝ)) *
            ((2 * (l : ℝ)) * (∏ k ∈ range l, (2 * k + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left heven_le (prod_nonneg fun k _ ↦ by positivity)
      _ = (2 * (l : ℝ)) * ((∏ k ∈ range l, (2 * k + 1 : ℝ)) *
            (∏ k ∈ range l, (2 * k + 1 : ℝ))) := by ring
  have hchoose : (Nat.choose (2 * n) (2 * l) : ℝ) =
      (∏ k ∈ range (2 * l), ((2 * (n - l) + k + 1 : ℕ) : ℝ)) /
        (∏ k ∈ range (2 * l), ((k + 1 : ℕ) : ℝ)) := by
    have hdesc : (Nat.choose (2 * n) (2 * l) : ℝ) * ((2 * l).factorial : ℝ) =
        ((2 * n).descFactorial (2 * l) : ℝ) := by
      have hnat : (2 * n).choose (2 * l) * (2 * l).factorial = (2 * n).descFactorial (2 * l) := by
        rw [mul_comm]
        exact (Nat.descFactorial_eq_factorial_mul_choose (2 * n) (2 * l)).symm
      exact_mod_cast hnat
    have hfac : ((2 * l).factorial : ℝ) = ∏ k ∈ range (2 * l), ((k + 1 : ℕ) : ℝ) := by
      have hnat : (2 * l).factorial = ∏ k ∈ range (2 * l), (k + 1) := by
        induction (2 * l) with
        | zero => simp
        | succ m ihm => rw [Nat.factorial_succ, prod_range_succ, ihm, mul_comm]
      exact_mod_cast hnat
    have hdesc_prod : ((2 * n).descFactorial (2 * l) : ℝ) =
        ∏ k ∈ range (2 * l), ((2 * (n - l) + k + 1 : ℕ) : ℝ) := by
      have hlen : 2 * l ≤ 2 * n := by omega
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      have hrefl := prod_range_reflect (fun k : ℕ ↦ ((2 * n - k : ℕ) : ℝ)) (2 * l)
      rw [← hrefl]
      refine prod_congr rfl fun k hk ↦ ?_
      have hk' : k < 2 * l := mem_range.mp hk
      exact_mod_cast (by omega : 2 * n - (2 * l - 1 - k) = 2 * (n - l) + k + 1)
    have hfac_ne : (∏ k ∈ range (2 * l), ((k + 1 : ℕ) : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k _ ↦ by positivity
    rw [eq_div_iff hfac_ne, ← hfac, ← hdesc_prod, hdesc]
  rw [qProd_eq_odd_prod hl, hchoose]
  have hden1_pos : 0 < (∏ k ∈ range l, (2 * k + 1 : ℝ)) ^ 2 :=
    pow_pos (prod_pos fun k _ ↦ by positivity) 2
  have hden2_pos : 0 < ∏ k ∈ range (2 * l), ((k + 1 : ℕ) : ℝ) :=
    prod_pos fun k _ ↦ by positivity
  rw [div_le_iff₀ hden1_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden2_pos]
  calc (∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 *
        (∏ k ∈ range (2 * l), ((k + 1 : ℕ) : ℝ))
      ≤ (∏ k ∈ range (2 * l), ((2 * (n - l) + k + 1 : ℕ) : ℝ)) *
          ((2 * (l : ℝ)) * (∏ k ∈ range l, (2 * k + 1 : ℝ)) ^ 2) :=
        mul_le_mul hnum hden (by positivity) (by positivity)
    _ = 2 * (l : ℝ) * (∏ k ∈ range (2 * l), ((2 * (n - l) + k + 1 : ℕ) : ℝ)) *
          (∏ k ∈ range l, (2 * k + 1 : ℝ)) ^ 2 := by ring

/-- Unified binomial upper bound valid for all `0 ≤ l ≤ n` (including `l = 0`). -/
theorem qProd_le_max_one_two_mul_choose {n l : ℕ} (hl : l ≤ n) :
    qProd n l ≤ (max 1 (2 * l) : ℕ) * (Nat.choose (2 * n) (2 * l) : ℝ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp
  · have h := qProd_le_two_mul_choose hl0 hl
    have hmax : (max 1 (2 * l) : ℕ) = 2 * l := Nat.max_eq_right (by omega)
    rw [hmax]
    push_cast
    exact h

/-- **Ratio bound** (`Lemma 4.1(3)`): for `0 ≤ j ≤ l ≤ n`, `q_n(j) / q_n(l) ≤ q_l(j)`. -/
theorem qProd_div_qProd_le_qProd {n l j : ℕ} (hj : j ≤ l) (hl : l ≤ n) :
    qProd n j / qProd n l ≤ qProd l j := by
  rw [qProd_eq_odd_prod (hj.trans hl), qProd_eq_odd_prod hl, qProd_eq_odd_prod hj]
  have hsplit_num : ∏ k ∈ range l, (2 * (n - l + k : ℕ) + 1 : ℝ) =
      (∏ k ∈ range (l - j), (2 * (n - l + k : ℕ) + 1 : ℝ)) *
        (∏ k ∈ range j, (2 * (n - j + k : ℕ) + 1 : ℝ)) := by
    have hl_eq : l = (l - j) + j := (Nat.sub_add_cancel hj).symm
    conv_lhs => arg 1; arg 1; rw [hl_eq]
    rw [prod_range_add]
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    have hidx : n - l + (l - j + k) = n - j + k := by omega
    rw [hidx]
  have hsplit_den : ∏ k ∈ range l, (2 * k + 1 : ℝ) =
      (∏ k ∈ range j, (2 * k + 1 : ℝ)) *
        (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) := by
    have hl_eq : l = j + (l - j) := (Nat.add_sub_cancel' hj).symm
    conv_lhs => arg 1; arg 1; rw [hl_eq]
    rw [prod_range_add]
  rw [hsplit_num, hsplit_den, mul_pow, mul_pow]
  have hp1 : (∏ k ∈ range j, (2 * (n - j + k : ℕ) + 1 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ ↦ by positivity)
  have hp2 : (∏ k ∈ range j, (2 * k + 1 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ ↦ by positivity)
  have hp3 : (∏ k ∈ range (l - j), (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ ↦ by positivity)
  have hratio : ((∏ k ∈ range j, (2 * (n - j + k : ℕ) + 1 : ℝ)) ^ 2 /
      (∏ k ∈ range j, (2 * k + 1 : ℝ)) ^ 2) /
      (((∏ k ∈ range (l - j), (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 *
        (∏ k ∈ range j, (2 * (n - j + k : ℕ) + 1 : ℝ)) ^ 2) /
        ((∏ k ∈ range j, (2 * k + 1 : ℝ)) ^ 2 *
          (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) ^ 2)) =
      (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) ^ 2 /
        (∏ k ∈ range (l - j), (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 := by
    field_simp [hp1, hp2, hp3]
  rw [hratio]
  have hden_le : (∏ k ∈ range (l - j), (2 * k + 1 : ℝ)) ^ 2 ≤
      (∏ k ∈ range (l - j), (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2 := by
    refine pow_le_pow_left₀ (prod_nonneg fun k _ ↦ by positivity) ?_ 2
    gcongr with k _
    exact_mod_cast (by omega : k ≤ n - l + k)
  have hsymm :
      (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) ^ 2 /
        (∏ k ∈ range (l - j), (2 * k + 1 : ℝ)) ^ 2 =
      (∏ k ∈ range j, (2 * (l - j + k : ℕ) + 1 : ℝ)) ^ 2 /
        (∏ k ∈ range j, (2 * k + 1 : ℝ)) ^ 2 := by
    have hsplit_den' : ∏ k ∈ range l, (2 * k + 1 : ℝ) =
        (∏ k ∈ range (l - j), (2 * k + 1 : ℝ)) *
          (∏ k ∈ range j, (2 * (l - j + k : ℕ) + 1 : ℝ)) := by
      have hl_eq : l = (l - j) + j := (Nat.sub_add_cancel hj).symm
      conv_lhs => arg 1; arg 1; rw [hl_eq]
      rw [prod_range_add]
    have hprod_eq : (∏ k ∈ range j, (2 * k + 1 : ℝ)) *
          (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) =
        (∏ k ∈ range (l - j), (2 * k + 1 : ℝ)) *
          (∏ k ∈ range j, (2 * (l - j + k : ℕ) + 1 : ℝ)) :=
      hsplit_den.symm.trans hsplit_den'
    have hsq := congrArg (· ^ 2) hprod_eq
    simp only [mul_pow] at hsq
    rw [div_eq_div_iff (pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ ↦ by positivity)) hp2]
    linarith
  calc (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) ^ 2 /
        (∏ k ∈ range (l - j), (2 * (n - l + k : ℕ) + 1 : ℝ)) ^ 2
      ≤ (∏ k ∈ range (l - j), (2 * (j + k : ℕ) + 1 : ℝ)) ^ 2 /
          (∏ k ∈ range (l - j), (2 * k + 1 : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity)
          (pow_pos (prod_pos fun k _ ↦ by positivity) 2) hden_le
    _ = (∏ k ∈ range j, (2 * (l - j + k : ℕ) + 1 : ℝ)) ^ 2 /
          (∏ k ∈ range j, (2 * k + 1 : ℝ)) ^ 2 := hsymm

/-- Binomial corollary of `qProd_div_qProd_le_qProd` (`Lemma 4.1(3)`): for `0 ≤ j ≤ l ≤ n`,
`q_n(j) / q_n(l) ≤ max 1 (2j) * choose (2l) (2j)`. -/
theorem qProd_div_qProd_le {n l j : ℕ} (hj : j ≤ l) (hl : l ≤ n) :
    qProd n j / qProd n l ≤ (max 1 (2 * j) : ℕ) * (Nat.choose (2 * l) (2 * j) : ℝ) :=
  (qProd_div_qProd_le_qProd hj hl).trans (qProd_le_max_one_two_mul_choose hj)

end QProd

section BinomialExponentialSum

/-- The binomial exponential series `I_m(j) = ∑' k, choose (k + 2j + m) m * exp(-γk/2)`
(`Lemma 4.2`). -/
noncomputable def iSum (γ : ℝ) (m j : ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.choose (k + 2 * j + m) m : ℝ) * Real.exp (-(γ / 2) * (k : ℝ))

/-- Definitional formula for `iSum`. -/
theorem iSum_def (γ : ℝ) (m j : ℕ) :
    iSum γ m j =
      ∑' k : ℕ, (Nat.choose (k + 2 * j + m) m : ℝ) * Real.exp (-(γ / 2) * (k : ℝ)) := by
  rfl

private theorem choose_le_rpow_two (m n : ℕ) : (Nat.choose n m : ℝ) ≤ (n + 1 : ℝ) ^ m := by
  have h1 : Nat.choose n m ≤ (n + 1) ^ m :=
    (Nat.choose_le_pow n m).trans (Nat.pow_le_pow_left (Nat.le_succ n) m)
  exact_mod_cast h1

/-- Summability of the defining series of `iSum γ m j` for `γ > 0`. -/
theorem summable_iSum {γ : ℝ} (hγ : 0 < γ) (m j : ℕ) :
    Summable fun k : ℕ ↦ (Nat.choose (k + 2 * j + m) m : ℝ) * Real.exp (-(γ / 2) * (k : ℝ)) := by
  set r := Real.exp (-(γ / 2))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hbase : Summable fun k : ℕ ↦ (k : ℝ) ^ m * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hr_nn])
  have hshift : Summable fun k : ℕ ↦ ((k + 2 * j + m + 1 : ℝ) ^ m) * r ^ k := by
    have hs := ((summable_nat_add_iff (2 * j + m + 1)).mpr hbase).mul_left ((r ^ (2 * j + m + 1))⁻¹)
    refine hs.congr fun k ↦ ?_
    have hr_ne : r ^ (2 * j + m + 1) ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
    have hpow : r ^ (k + (2 * j + m + 1)) = r ^ (2 * j + m + 1) * r ^ k := by
      rw [pow_add, mul_comm]
    have hcast : ((k + (2 * j + m + 1) : ℕ) : ℝ) = (k : ℝ) + 2 * (j : ℝ) + (m : ℝ) + 1 := by
      push_cast; ring
    rw [hcast, hpow]
    field_simp [hr_ne]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
  have hexp : Real.exp (-(γ / 2) * (k : ℝ)) = r ^ k := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [hexp]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_nn k)
  have hc := choose_le_rpow_two m (k + 2 * j + m)
  push_cast at hc
  exact hc

/-- Base case `I_0(j) = (1 - exp(-γ/2))⁻¹`. -/
theorem iSum_zero {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    iSum γ 0 j = (1 - Real.exp (-(γ / 2)))⁻¹ := by
  rw [iSum_def]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hexp : (fun k : ℕ ↦ Real.exp (-(γ / 2) * (k : ℝ))) =
      fun k : ℕ ↦ Real.exp (-(γ / 2)) ^ k := by
    ext k; rw [← Real.exp_nat_mul, mul_comm]
  rw [hexp]
  exact tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))

/-- Reduction recurrence
`(1 - exp(-γ/2)) * I_{m+1}(j) = choose (2j + m) (m + 1) + I_m(j)`. -/
theorem iSum_recurrence {γ : ℝ} (hγ : 0 < γ) (m j : ℕ) :
    (1 - Real.exp (-(γ / 2))) * iSum γ (m + 1) j =
      (Nat.choose (2 * j + m) (m + 1) : ℝ) + iSum γ m j := by
  have hs1 := summable_iSum hγ (m + 1) j
  have hs0 := summable_iSum hγ m j
  have hexp_shift : ∀ k : ℕ,
      Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ)) =
        Real.exp (-(γ / 2)) * Real.exp (-(γ / 2) * (k : ℝ)) := fun k ↦ by
    rw [← Real.exp_add]
    congr 1; push_cast; ring
  have hsplit : iSum γ (m + 1) j =
      (Nat.choose (2 * j + (m + 1)) (m + 1) : ℝ) +
        (∑' k : ℕ, (Nat.choose (k + 2 * j + (m + 1)) (m + 1) : ℝ) *
          Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ))) +
        (∑' k : ℕ, (Nat.choose (k + 1 + 2 * j + m) m : ℝ) *
          Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ))) := by
    rw [iSum_def, hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, mul_zero, Real.exp_zero, mul_one]
    have hsum1 : Summable fun k : ℕ ↦ (Nat.choose (k + 2 * j + (m + 1)) (m + 1) : ℝ) *
        Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ)) := by
      have hs := hs1.mul_left (Real.exp (-(γ / 2)))
      refine hs.congr fun k ↦ ?_
      rw [hexp_shift k]
      ring
    have hsum2 : Summable fun k : ℕ ↦ (Nat.choose (k + 1 + 2 * j + m) m : ℝ) *
        Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ)) :=
      (summable_nat_add_iff 1).mpr hs0
    rw [add_assoc, ← hsum1.tsum_add hsum2]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hpas : Nat.choose (k + 1 + 2 * j + (m + 1)) (m + 1) =
        Nat.choose (k + 2 * j + (m + 1)) (m + 1) + Nat.choose (k + 1 + 2 * j + m) m := by
      have heq1 : k + 1 + 2 * j + (m + 1) = (k + 1 + 2 * j + m) + 1 := by omega
      have heq2 : k + 2 * j + (m + 1) = k + 1 + 2 * j + m := by omega
      rw [heq1, heq2, Nat.choose_succ_succ', add_comm]
    rw [hpas, Nat.cast_add, add_mul]
  have h1 : (∑' k : ℕ, (Nat.choose (k + 2 * j + (m + 1)) (m + 1) : ℝ) *
      Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ))) =
      Real.exp (-(γ / 2)) * iSum γ (m + 1) j := by
    rw [iSum_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hexp_shift k]; ring
  have h2 : (∑' k : ℕ, (Nat.choose (k + 1 + 2 * j + m) m : ℝ) *
      Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ))) =
      iSum γ m j - (Nat.choose (2 * j + m) m : ℝ) := by
    rw [iSum_def, hs0.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, mul_zero, Real.exp_zero, mul_one]
    have heq_t : ∑' k : ℕ, (Nat.choose (k + 1 + 2 * j + m) m : ℝ) *
        Real.exp (-(γ / 2) * ((k + 1 : ℕ) : ℝ)) =
        ∑' k : ℕ, (Nat.choose (k + 1 + 2 * j + m) m : ℝ) *
          Real.exp (-(γ / 2) * ((k : ℝ) + 1)) := by
      refine tsum_congr fun k ↦ ?_
      push_cast; ring_nf
    rw [heq_t]
    ring
  have hpas0 : (Nat.choose (2 * j + (m + 1)) (m + 1) : ℝ) - (Nat.choose (2 * j + m) m : ℝ) =
      (Nat.choose (2 * j + m) (m + 1) : ℝ) := by
    have hnat : Nat.choose (2 * j + m + 1) (m + 1) =
        Nat.choose (2 * j + m) (m + 1) + Nat.choose (2 * j + m) m := by
      rw [Nat.choose_succ_succ', add_comm]
    have hnat' : Nat.choose (2 * j + (m + 1)) (m + 1) =
        Nat.choose (2 * j + m) (m + 1) + Nat.choose (2 * j + m) m := by
      simpa [add_assoc] using hnat
    have hcast : (Nat.choose (2 * j + (m + 1)) (m + 1) : ℝ) =
        (Nat.choose (2 * j + m) (m + 1) : ℝ) + (Nat.choose (2 * j + m) m : ℝ) := by
      exact_mod_cast hnat'
    linarith
  have hrearr : (1 - Real.exp (-(γ / 2))) * iSum γ (m + 1) j =
      iSum γ (m + 1) j - Real.exp (-(γ / 2)) * iSum γ (m + 1) j := by ring
  rw [hrearr]
  nth_rw 1 [hsplit]
  rw [h1, h2]
  linarith

/-- **Binomial exponential series bound** (`Lemma 4.2`, eq. 745): for `γ > 0` and all `m, j : ℕ`,
`I_m(j) ≤ choose (2j + m) m / (1 - exp(-γ/2))^(m + 1)`. -/
theorem iSum_le {γ : ℝ} (hγ : 0 < γ) (m j : ℕ) :
    iSum γ m j ≤ (Nat.choose (2 * j + m) m : ℝ) / (1 - Real.exp (-(γ / 2))) ^ (m + 1) := by
  have h1m : 0 < 1 - Real.exp (-(γ / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1m_le : 1 - Real.exp (-(γ / 2)) ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
  induction m with
  | zero =>
    rw [iSum_zero hγ j]
    simp only [zero_add, pow_one, Nat.choose_zero_right, Nat.cast_one]
    rw [inv_eq_one_div]
  | succ m ih =>
    have hpow_le : (1 - Real.exp (-(γ / 2))) ^ (m + 1) ≤ 1 :=
      pow_le_one₀ h1m.le h1m_le
    have hpow_pos : 0 < (1 - Real.exp (-(γ / 2))) ^ (m + 1) := pow_pos h1m (m + 1)
    have hc1_le : (Nat.choose (2 * j + m) (m + 1) : ℝ) ≤
        (Nat.choose (2 * j + m) (m + 1) : ℝ) / (1 - Real.exp (-(γ / 2))) ^ (m + 1) :=
      (le_div_iff₀ hpow_pos).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hpow_le)
    have hpas : (Nat.choose (2 * j + m) (m + 1) : ℝ) + (Nat.choose (2 * j + m) m : ℝ) =
        (Nat.choose (2 * j + (m + 1)) (m + 1) : ℝ) := by
      have hnat : Nat.choose (2 * j + (m + 1)) (m + 1) =
          Nat.choose (2 * j + m) (m + 1) + Nat.choose (2 * j + m) m := by
        rw [← add_assoc, Nat.choose_succ_succ', add_comm]
      exact_mod_cast hnat.symm
    have hstep : (1 - Real.exp (-(γ / 2))) * iSum γ (m + 1) j ≤
        (Nat.choose (2 * j + (m + 1)) (m + 1) : ℝ) / (1 - Real.exp (-(γ / 2))) ^ (m + 1) := by
      calc (1 - Real.exp (-(γ / 2))) * iSum γ (m + 1) j
          = (Nat.choose (2 * j + m) (m + 1) : ℝ) + iSum γ m j := iSum_recurrence hγ m j
        _ ≤ (Nat.choose (2 * j + m) (m + 1) : ℝ) / (1 - Real.exp (-(γ / 2))) ^ (m + 1) +
              (Nat.choose (2 * j + m) m : ℝ) / (1 - Real.exp (-(γ / 2))) ^ (m + 1) :=
            add_le_add hc1_le ih
        _ = (Nat.choose (2 * j + (m + 1)) (m + 1) : ℝ) /
              (1 - Real.exp (-(γ / 2))) ^ (m + 1) := by
            rw [← add_div, hpas]
    rw [le_div_iff₀ (pow_pos h1m (m + 2)), pow_succ', ← mul_assoc,
      mul_comm (iSum γ (m + 1) j)]
    rwa [le_div_iff₀ hpow_pos] at hstep

end BinomialExponentialSum

section ShiftedProductSum

private theorem descFactorial_two_mul_split (a n : ℕ) :
    ((a + 2 * n).descFactorial (2 * n) : ℝ) =
      (∏ r ∈ range n, ((a + 2 * r + 1 : ℕ) : ℝ)) *
        (∏ r ∈ range n, ((a + 2 * r + 2 : ℕ) : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range]
  push_cast
  have hrefl := prod_range_reflect (fun s : ℕ ↦ ((a + 2 * n - s : ℕ) : ℝ)) (2 * n)
  rw [← hrefl, prod_range_two_mul_split]
  congr 1
  · refine prod_congr rfl fun r hr ↦ ?_
    have hr' : r < n := mem_range.mp hr
    exact_mod_cast (by omega : a + 2 * n - (2 * n - 1 - 2 * r) = a + 2 * r + 1)
  · refine prod_congr rfl fun r hr ↦ ?_
    have hr' : r < n := mem_range.mp hr
    exact_mod_cast (by omega : a + 2 * n - (2 * n - 1 - (2 * r + 1)) = a + 2 * r + 2)

private theorem prod_range_odd_shift (j n : ℕ) :
    (∏ r ∈ range n, (2 * (j + r) + 3 : ℝ)) * (2 * (j : ℝ) + 1) =
      (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) * (2 * ((j + n : ℕ) : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [prod_range_succ, prod_range_succ]
    have heq : (2 * ((j + m : ℕ) : ℝ) + 1) = (2 * (j + m) + 1 : ℝ) := by push_cast; ring
    calc (∏ r ∈ range m, (2 * (j + r) + 3 : ℝ)) * (2 * (j + m) + 3 : ℝ) * (2 * (j : ℝ) + 1)
        = ((∏ r ∈ range m, (2 * (j + r) + 3 : ℝ)) * (2 * (j : ℝ) + 1)) *
            (2 * (j + m) + 3 : ℝ) := by ring
      _ = ((∏ r ∈ range m, (2 * (j + r) + 1 : ℝ)) * (2 * ((j + m : ℕ) : ℝ) + 1)) *
            (2 * (j + m) + 3 : ℝ) := by rw [ihm]
      _ = (∏ r ∈ range m, (2 * (j + r) + 1 : ℝ)) * (2 * (j + m) + 1 : ℝ) *
            (2 * ((j + (m + 1) : ℕ) : ℝ) + 1) := by
          rw [heq]; push_cast; ring

/-- The shifted half-integer product series `J_n(j)` of `Lemma 4.3` (eq. 497). -/
noncomputable def jSum (γ : ℝ) (n j : ℕ) : ℝ :=
  ∑' k : ℕ, (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
    ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-γ * (k : ℝ))

/-- Definitional formula for `jSum`. -/
theorem jSum_def (γ : ℝ) (n j : ℕ) :
    jSum γ n j = ∑' k : ℕ, (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
      ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-γ * (k : ℝ)) := by
  rfl

private theorem term_jSum_le_even_iSum (γ : ℝ) (n j k : ℕ) :
    (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
      ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-γ * (k : ℝ)) ≤
    (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
      ((Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) *
        Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ))) := by
  have h1 : (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
      ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 =
      (∏ r ∈ range n, (2 * (k + j + r) + 1 : ℝ)) ^ 2 /
        (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2 := by
    rw [prod_div_distrib, div_pow]
    have hmul : ∀ (f : ℕ → ℝ), (∏ r ∈ range n, (2 * f r)) ^ 2 =
        (2 ^ n) ^ 2 * (∏ r ∈ range n, f r) ^ 2 := by
      intro f; rw [prod_mul_distrib, prod_const, card_range, mul_pow]
    have hnum_eq : (∏ r ∈ range n, (2 * (k + j + r) + 1 : ℝ)) =
        ∏ r ∈ range n, (2 * ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2)) :=
      prod_congr rfl fun r _ ↦ by ring
    have hden_eq : (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) =
        ∏ r ∈ range n, (2 * ((j : ℝ) + (r : ℝ) + 1 / 2)) :=
      prod_congr rfl fun r _ ↦ by ring
    rw [hnum_eq, hden_eq, hmul, hmul, mul_div_mul_left _ _ (by positivity)]
  have h2 : (∏ r ∈ range n, (2 * (k + j + r) + 1 : ℝ)) ^ 2 ≤
      ((2 * n).factorial : ℝ) * (Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) := by
    have hdesc : ((2 * n).factorial : ℝ) * (Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) =
        ((2 * k + 2 * j + 2 * n).descFactorial (2 * n) : ℝ) := by
      exact_mod_cast
        (Nat.descFactorial_eq_factorial_mul_choose (2 * k + 2 * j + 2 * n) (2 * n)).symm
    rw [hdesc, descFactorial_two_mul_split (2 * k + 2 * j) n, sq]
    have ha : (∏ r ∈ range n, (2 * (k + j + r) + 1 : ℝ)) =
        ∏ r ∈ range n, ((2 * k + 2 * j + 2 * r + 1 : ℕ) : ℝ) :=
      prod_congr rfl fun r _ ↦ by
        exact_mod_cast (by omega : 2 * (k + j + r) + 1 = 2 * k + 2 * j + 2 * r + 1)
    have hb : (∏ r ∈ range n, (2 * (k + j + r) + 1 : ℝ)) ≤
        ∏ r ∈ range n, ((2 * k + 2 * j + 2 * r + 2 : ℕ) : ℝ) := by
      gcongr with r _
      exact_mod_cast (by omega : 2 * (k + j + r) + 1 ≤ 2 * k + 2 * j + 2 * r + 2)
    rw [← ha]
    exact mul_le_mul_of_nonneg_left hb (prod_nonneg fun r _ ↦ by positivity)
  have hexp : Real.exp (-γ * (k : ℝ)) = Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ)) := by
    congr 1; push_cast; ring
  rw [h1, hexp]
  have hden_pos : 0 < (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2 :=
    pow_pos (prod_pos fun r _ ↦ by positivity) 2
  calc (∏ r ∈ range n, (2 * (k + j + r) + 1 : ℝ)) ^ 2 /
        (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2 *
        Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ))
      ≤ (((2 * n).factorial : ℝ) * (Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ)) /
          (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2 *
          Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ)) := by gcongr
    _ = (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
          ((Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) *
            Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ))) := by ring

/-- Summability of the defining series of `jSum γ n j` for `γ > 0`. -/
theorem summable_jSum {γ : ℝ} (hγ : 0 < γ) (n j : ℕ) :
    Summable fun k : ℕ ↦ (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
      ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-γ * (k : ℝ)) := by
  have heven : Summable fun k : ℕ ↦ (Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) *
      Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ)) :=
    (summable_iSum hγ (2 * n) j).comp_injective
      (fun _ _ h ↦ Nat.mul_left_cancel (by omega : 0 < 2) h)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (term_jSum_le_even_iSum γ n j)
    (heven.mul_left _)

/-- **Uniform bound on `J_n(j)`** (`Lemma 4.3`, eq. 501): for `γ > 0` and all `n, j : ℕ`,
`J_n(j) ≤ (2n + 1) / (1 - exp(-γ/2))^(2n + 1)`. -/
theorem jSum_le {γ : ℝ} (hγ : 0 < γ) (n j : ℕ) :
    jSum γ n j ≤ (2 * (n : ℝ) + 1) / (1 - Real.exp (-(γ / 2))) ^ (2 * n + 1) := by
  have heven : Summable fun k : ℕ ↦ (Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) *
      Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ)) :=
    (summable_iSum hγ (2 * n) j).comp_injective
      (fun _ _ h ↦ Nat.mul_left_cancel (by omega : 0 < 2) h)
  have htsum1 : jSum γ n j ≤
      (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
        iSum γ (2 * n) j := by
    rw [jSum_def, iSum_def]
    calc ∑' k : ℕ, (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
            ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-γ * (k : ℝ))
        ≤ ∑' k : ℕ, (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
            ((Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) *
              Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ))) :=
          (summable_jSum hγ n j).tsum_le_tsum (term_jSum_le_even_iSum γ n j) (heven.mul_left _)
      _ = (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
            ∑' k : ℕ, (Nat.choose (2 * k + 2 * j + 2 * n) (2 * n) : ℝ) *
              Real.exp (-(γ / 2) * ((2 * k : ℕ) : ℝ)) := tsum_mul_left
      _ ≤ (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
            ∑' m : ℕ, (Nat.choose (m + 2 * j + 2 * n) (2 * n) : ℝ) *
              Real.exp (-(γ / 2) * (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Summable.tsum_le_tsum_of_inj (fun k ↦ 2 * k)
            (fun a b h ↦ Nat.mul_left_cancel (by omega : 0 < 2) h)
            (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) heven (summable_iSum hγ (2 * n) j)
  have h1m : 0 < 1 - Real.exp (-(γ / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hcoeff : (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
      (Nat.choose (2 * j + 2 * n) (2 * n) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    have hdesc : ((2 * n).factorial : ℝ) * (Nat.choose (2 * j + 2 * n) (2 * n) : ℝ) =
        ((2 * j + 2 * n).descFactorial (2 * n) : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (2 * j + 2 * n) (2 * n)).symm
    have hsplit : ((2 * j + 2 * n).descFactorial (2 * n) : ℝ) =
        (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) * (∏ r ∈ range n, (2 * (j + r) + 2 : ℝ)) := by
      rw [descFactorial_two_mul_split (2 * j) n]
      congr 1
      · refine prod_congr rfl fun r _ ↦ ?_
        exact_mod_cast (by omega : 2 * j + 2 * r + 1 = 2 * (j + r) + 1)
      · refine prod_congr rfl fun r _ ↦ ?_
        exact_mod_cast (by omega : 2 * j + 2 * r + 2 = 2 * (j + r) + 2)
    have hden_ne : ∏ r ∈ range n, (2 * (j + r) + 1 : ℝ) ≠ 0 :=
      prod_ne_zero_iff.mpr fun r _ ↦ by positivity
    have hsimp : (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
        (Nat.choose (2 * j + 2 * n) (2 * n) : ℝ) =
        (∏ r ∈ range n, (2 * (j + r) + 2 : ℝ)) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) := by
      rw [div_mul_eq_mul_div, hdesc, hsplit, sq]
      field_simp [hden_ne]
    rw [hsimp]
    have htele : (∏ r ∈ range n, (2 * (j + r) + 2 : ℝ)) ≤
        (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) * (2 * (n : ℝ) + 1) := by
      have h1 : (∏ r ∈ range n, (2 * (j + r) + 2 : ℝ)) ≤
          ∏ r ∈ range n, (2 * (j + r) + 3 : ℝ) := by
        gcongr with r _
        linarith
      have hj1_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
      have h3 : (∏ r ∈ range n, (2 * (j + r) + 3 : ℝ)) ≤
          (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) * (2 * (n : ℝ) + 1) := by
        have hstep : (∏ r ∈ range n, (2 * (j + r) + 3 : ℝ)) * (2 * (j : ℝ) + 1) ≤
            (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) * (2 * (n : ℝ) + 1) * (2 * (j : ℝ) + 1) := by
          rw [prod_range_odd_shift j n]
          have hbound : 2 * ((j + n : ℕ) : ℝ) + 1 ≤ (2 * (n : ℝ) + 1) * (2 * (j : ℝ) + 1) := by
            push_cast
            nlinarith
          have hpnn : 0 ≤ ∏ r ∈ range n, (2 * (j + r) + 1 : ℝ) :=
            prod_nonneg fun r _ ↦ by positivity
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbound hpnn
        exact le_of_mul_le_mul_right hstep hj1_pos
      exact h1.trans h3
    rw [div_le_iff₀ (prod_pos fun r _ ↦ by positivity)]
    simpa [mul_comm] using htele
  calc jSum γ n j
      ≤ (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
          iSum γ (2 * n) j := htsum1
    _ ≤ (((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
          ((Nat.choose (2 * j + 2 * n) (2 * n) : ℝ) /
            (1 - Real.exp (-(γ / 2))) ^ (2 * n + 1)) := by
        gcongr
        exact iSum_le hγ (2 * n) j
    _ = ((((2 * n).factorial : ℝ) / (∏ r ∈ range n, (2 * (j + r) + 1 : ℝ)) ^ 2) *
          (Nat.choose (2 * j + 2 * n) (2 * n) : ℝ)) /
          (1 - Real.exp (-(γ / 2))) ^ (2 * n + 1) := by ring
    _ ≤ (2 * (n : ℝ) + 1) / (1 - Real.exp (-(γ / 2))) ^ (2 * n + 1) := by gcongr

end ShiftedProductSum

end Papers.arxiv_2301_08655
