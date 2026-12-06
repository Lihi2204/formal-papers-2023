module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Stewart, "On sequences of integers
   with small prime factors", arXiv:2308.02444, https://arxiv.org/abs/2308.02444. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2308_02444.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2308_02444.LinearFormLog
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SmoothNumbers

/-!
# Consecutive-Gap Lower Bounds and Unconditional Gap Divergence

This module formalizes the consecutive-gap lower bound of Theorem 1 (Section 3, Eqs. `(6)` and
`(9)`–`(18)`) and the resulting unconditional gap-divergence and constant-cutoff consequences
(Section 1, Eqs. `(1)`, `(2)`, and `(4)`) of C. L. Stewart, *On sequences of integers with small
prime factors* (`arXiv:2308.02444`).

The sublinear growth estimate `Real.isLittleO_log_rpow_stewartDelta_of_isLittleO` is proved in
standard Lean axioms; the consecutive-gap lower bounds and divergence theorems deduce their
estimates from Matveev's explicit lower bound (`PaperLib.Real.matveev_linearForm_log`) through
`Nat.exists_prime_linearForm_log_lower_bound` together with Chebyshev prime-counting bounds from
`Mathlib.NumberTheory.Chebyshev`.

## Main declarations

- `Nat.exists_uniform_smoothSeq_gap_lower_bound`: universal constant $c > 0$ (uniform across all
  nondecreasing functions $y : (0, \infty) \to [3, \infty)$) such that for all $i \ge 3$,
  $n_{i+1} - n_i > n_i / (\log n_i)^{\delta(c y(n_{i+1}))}$.
- `Nat.exists_smoothSeq_gap_lower_bound`: per-$y$ consecutive-gap lower bound matching the exact
  quantifier structure of Theorem 1, Eq. `(6)`.
- `Real.isLittleO_log_rpow_stewartDelta_of_isLittleO`: when
  $y(n) = o(\log_2 n \log_3 n / \log_4 n)$, $(\log n)^{\delta(c y(n))} = o(n)$ as $n \to \infty$
  for every $c > 0$.
- `Nat.tendsto_smoothSeq_gap_atTop_of_isLittleO`, `Nat.tendsto_smoothSeq_sub_atTop_of_isLittleO`:
  unconditional divergence $\lim_{i \to \infty} (n_{i+1} - n_i) = \infty$ (in $\mathbb{R}$ and in
  $\mathbb{N}$) whenever $y(n) = o(\log_2 n \log_3 n / \log_4 n)$.
- `Nat.tendsto_smoothSeq_const_gap_atTop`, `Nat.exists_smoothSeq_const_gap_lower_bound`:
  constant-cutoff specializations ($y \equiv y_0 \ge 3$) recovering Thue's gap divergence and
  Tijdeman's power-of-logarithm gap lower bound.

## Source correspondence

- Section 1, Thue gap divergence (`\label{eq1}`, lines 119–123):
  `Nat.tendsto_smoothSeq_const_gap_atTop`.
- Section 1, Tijdeman lower bound (`\label{2}`, lines 124–128):
  `Nat.exists_smoothSeq_const_gap_lower_bound`.
- Section 1, unconditional gap divergence under `y(n) = o(\log_2 n \log_3 n / \log_4 n)`
  (`\label{4}`, lines 135–138 & 166–169): `Real.isLittleO_log_rpow_stewartDelta_of_isLittleO`,
  `Nat.tendsto_smoothSeq_gap_atTop_of_isLittleO`, `Nat.tendsto_smoothSeq_sub_atTop_of_isLittleO`.
- Section 1, Theorem 1 first half (`\label{Theorem 1}`, `\label{6}`, lines 152–157) and Section 3
  proof (`\label{9}`–`\label{18}`, lines 245–295):
  `Nat.exists_uniform_smoothSeq_gap_lower_bound`, `Nat.exists_smoothSeq_gap_lower_bound`.

## Formalization notes

None.
-/

public section

namespace Nat

private lemma one_div_twelve_lt_log_log_three : (1 / 12 : ℝ) < Real.log (Real.log 3) := by
  have he11 : Real.exp (1 / 11 : ℝ) ≤ 11 / 10 := by
    have h1 : (10 / 11 : ℝ) ≤ Real.exp (-(1 / 11 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 11 : ℝ))]
    have hm : (10 / 11 : ℝ) * Real.exp (1 / 11 : ℝ) ≤ 1 := by
      calc (10 / 11 : ℝ) * Real.exp (1 / 11 : ℝ)
          ≤ Real.exp (-(1 / 11 : ℝ)) * Real.exp (1 / 11 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hexp_lt3 : Real.exp (12 / 11 : ℝ) < 3 := by
    rw [show (12 / 11 : ℝ) = 1 + 1 / 11 by norm_num, Real.exp_add]
    have he1 := Real.exp_one_lt_d9
    have he_pos := Real.exp_pos 1
    nlinarith
  have hlog3_gt : (12 / 11 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp (12 / 11 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt3
  have he12 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
    have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
    have hm : (11 / 12 : ℝ) * Real.exp (1 / 12 : ℝ) ≤ 1 := by
      calc (11 / 12 : ℝ) * Real.exp (1 / 12 : ℝ)
          ≤ Real.exp (-(1 / 12 : ℝ)) * Real.exp (1 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  rw [← Real.log_exp (1 / 12 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) (he12.trans_lt hlog3_gt)

private lemma log_three_mul_log_le {a : ℕ} (ha : 3 ≤ a) :
    Real.log (3 * Real.log (a : ℝ)) ≤ 25 * Real.log (Real.log (a : ℝ)) := by
  have ha3 : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog3_gt1 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hloga_ge : Real.log 3 ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) ha3
  have hloga_pos : 0 < Real.log (a : ℝ) := by linarith
  have hll_ge : (1 / 12 : ℝ) < Real.log (Real.log (a : ℝ)) :=
    one_div_twelve_lt_log_log_three.trans_le (Real.log_le_log (by linarith) hloga_ge)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [Real.log_mul (by norm_num) hloga_pos.ne']
  linarith

private lemma prod_le_mean_pow {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ℝ} (hx : ∀ j, 0 < x j) :
    ∏ j : Fin r, x j ≤ ((∑ j : Fin r, x j) / r) ^ r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set μ : ℝ := (∑ j : Fin r, x j) / r
  have hμ_pos : 0 < μ := _root_.div_pos (Finset.sum_pos (fun j _ ↦ hx j)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) hr_pos
  have hsum_log : ∑ j : Fin r, Real.log (x j / μ) ≤ 0 := by
    calc ∑ j : Fin r, Real.log (x j / μ)
        ≤ ∑ j : Fin r, (x j / μ - 1) :=
          Finset.sum_le_sum fun j _ ↦ Real.log_le_sub_one_of_pos (_root_.div_pos (hx j) hμ_pos)
      _ = (∑ j : Fin r, x j) / μ - r := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_one]
      _ = 0 := by
          have hμ_eq : ∑ j : Fin r, x j = μ * r := (div_mul_cancel₀ _ hr_pos.ne').symm
          rw [hμ_eq, mul_div_cancel_left₀ _ hμ_pos.ne', sub_self]
  have hlog_le : Real.log (∏ j : Fin r, x j) ≤ Real.log (μ ^ r) := by
    have hsplit : ∑ j : Fin r, Real.log (x j / μ) =
        Real.log (∏ j : Fin r, x j) - Real.log (μ ^ r) := by
      rw [Real.log_prod fun j _ ↦ (hx j).ne', Real.log_pow]
      simp_rw [Real.log_div (hx _).ne' hμ_pos.ne']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (Finset.prod_pos fun j _ ↦ hx j), Real.exp_log (pow_pos hμ_pos r)] at hexp

private lemma log_le_div_exp_one {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (_root_.div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

private lemma log_nth_prime_lt_four_mul_log {r : ℕ} (hr : 2 ≤ r) (j : Fin r) :
    Real.log (Nat.nth Nat.Prime j : ℝ) < 4 * Real.log (r : ℝ) := by
  have hp_pos : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
  suffices hlt : (Nat.nth Nat.Prime j : ℝ) < (r : ℝ) ^ (4 : ℕ) by
    have hlog := Real.log_lt_log hp_pos hlt
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  by_cases hr4 : r < 4
  · have hnth2 : Nat.nth Nat.Prime 2 = 5 := by
      have hc : Nat.count Nat.Prime 5 = 2 := by decide
      have hp5 : (5 : ℕ).Prime := by decide
      exact hc ▸ Nat.nth_count hp5
    have hj2 : (j : ℕ) ≤ 2 := by have := j.isLt; omega
    have hj_le : Nat.nth Nat.Prime j ≤ 5 :=
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hj2).trans_eq hnth2
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h16 : (16 : ℝ) ≤ (r : ℝ) ^ (4 : ℕ) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (r : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ zero_le_two hr2 4
    have hjR : (Nat.nth Nat.Prime j : ℝ) ≤ 5 := by exact_mod_cast hj_le
    linarith
  · push Not at hr4
    set m : ℕ := r ^ 3
    have hm64 : 64 ≤ m := calc 64 = 4 ^ 3 := by norm_num
      _ ≤ r ^ 3 := Nat.pow_le_pow_left hr4 3
    have hmR64 : (64 : ℝ) ≤ m := by exact_mod_cast hm64
    have hrR4 : (4 : ℝ) ≤ r := by exact_mod_cast hr4
    have hr_pos : (0 : ℝ) < r := by linarith
    have hm_eq : (m : ℝ) = (r : ℝ) ^ (3 : ℕ) := Nat.cast_pow r 3
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hpi_ge := Chebyshev.pi_ge m
    have hr_lt_pi : (r : ℝ) < (m.primeCounting : ℝ) := by
      have hlogr_le : Real.log (r : ℝ) ≤ (r : ℝ) / Real.exp 1 := log_le_div_exp_one hr_pos
      have hlogm_le : (r : ℝ) * Real.log (m : ℝ) ≤ (3 / 10 : ℝ) * m := by
        rw [hm_eq, Real.log_pow, Nat.cast_ofNat]
        have h1 : 3 * Real.log (r : ℝ) ≤ (6 / 5 : ℝ) * r := by
          rw [le_div_iff₀ (Real.exp_pos 1)] at hlogr_le
          nlinarith [Real.exp_one_gt_d9]
        have h2 : (r : ℝ) * (3 * Real.log (r : ℝ)) ≤ (6 / 5 : ℝ) * (r : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hlog_m1_le : Real.log ((m : ℝ) + 1) ≤ (38 / 100 : ℝ) * m := by
        have h1 := log_le_div_exp_one (by linarith : 0 < (m : ℝ) + 1)
        rw [le_div_iff₀ (Real.exp_pos 1)] at h1
        nlinarith [Real.exp_one_gt_d9]
      have hm_log2 : (69 / 100 : ℝ) * m ≤ (m : ℝ) * Real.log 2 := by
        nlinarith [Real.log_two_gt_d9]
      have hnum : (r : ℝ) * Real.log (m : ℝ) <
          (m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1) := by
        linarith
      exact ((lt_div_iff₀ hlogm_pos).mpr hnum).trans_le hpi_ge
    have hr_le_pi : r ≤ m.primeCounting := by exact_mod_cast hr_lt_pi.le
    have hj_cnt : (j : ℕ) < Nat.count Nat.Prime (m + 1) := by
      rw [← Nat.primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]
      exact lt_of_lt_of_le j.isLt hr_le_pi
    have hj_lt_m1 : Nat.nth Nat.Prime j < m + 1 := Nat.nth_lt_of_lt_count hj_cnt
    have hm1_le_r4 : m + 1 ≤ r ^ 4 := by
      have h4m : 4 * m ≤ r ^ 4 := by
        dsimp [m]
        calc 4 * r ^ 3 ≤ r * r ^ 3 := Nat.mul_le_mul_right _ hr4
          _ = r ^ 4 := by ring
      omega
    exact_mod_cast lt_of_lt_of_le hj_lt_m1 hm1_le_r4

private lemma sum_log_nth_prime_lt {r : ℕ} (hr : 2 ≤ r) :
    ∑ j : Fin r, Real.log (Nat.nth Nat.Prime j : ℝ) < 4 * (r : ℝ) * Real.log (r : ℝ) := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  calc ∑ j : Fin r, Real.log (Nat.nth Nat.Prime j : ℝ)
      < ∑ _j : Fin r, (4 * Real.log (r : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ log_nth_prime_lt_four_mul_log hr j
    _ = 4 * (r : ℝ) * Real.log (r : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma primeCounting_floor_le_five_mul_div_log {Y : ℝ} (hY : 3 ≤ Y) :
    ((Nat.floor Y).primeCounting : ℝ) ≤ 5 * Y / Real.log Y := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_le_log4_mul_div (by linarith : 1 < Y)
  have hlog_sqrt : Real.log √Y = Real.log Y / 2 := Real.log_sqrt hY_pos.le
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hterm1 : Real.log 4 * Y / Real.log √Y ≤ 4 * Y / Real.log Y := by
    rw [hlog_sqrt, show Real.log 4 * Y / (Real.log Y / 2) = 2 * Real.log 4 * Y / Real.log Y by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogY_pos.le
  have hterm2 : √Y ≤ Y / Real.log Y := by
    have hsqrt_pos : 0 < √Y := Real.sqrt_pos.mpr hY_pos
    have hl := log_le_div_exp_one hsqrt_pos
    rw [hlog_sqrt, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)] at hl
    have hlogY_le_sqrt : Real.log Y ≤ √Y := by nlinarith [Real.exp_one_gt_d9]
    rw [le_div_iff₀ hlogY_pos]
    calc √Y * Real.log Y ≤ √Y * √Y := mul_le_mul_of_nonneg_left hlogY_le_sqrt hsqrt_pos.le
      _ = Y := Real.mul_self_sqrt hY_pos.le
  linarith [show 4 * Y / Real.log Y + Y / Real.log Y = 5 * Y / Real.log Y by ring]

private lemma mul_log_pow_lt_stewartDelta {c₅ : ℝ} (hc₅ : 1 < c₅) {Y : ℝ} (hY : 3 ≤ Y) :
    (c₅ * Real.log ((Nat.floor Y).primeCounting : ℝ)) ^ (Nat.floor Y).primeCounting <
      Real.stewartDelta ((10 * (Real.log c₅ + 2)) ^ 2 * Y) := by
  set r : ℕ := (Nat.floor Y).primeCounting
  have hfl3 : 3 ≤ Nat.floor Y := Nat.le_floor hY
  have hr2 : 2 ≤ r :=
    (by decide : 2 ≤ (3 : ℕ).primeCounting).trans (Nat.monotone_primeCounting hfl3)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlogr_pos : 0 < Real.log (r : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  set c₆ : ℝ := Real.log c₅ + 2
  have hc₆_gt2 : 2 < c₆ := by linarith [Real.log_pos hc₅]
  have hiter_ge1 : 1 ≤ Real.iterClipLog 2 (r : ℝ) := Real.one_le_iterClipLog (by omega) (r : ℝ)
  have hll_le_iter : Real.log (Real.log (r : ℝ)) ≤ Real.iterClipLog 2 (r : ℝ) := by
    rw [Real.iterClipLog_two]
    exact (Real.log_le_log hlogr_pos (le_max_right 1 (Real.log (r : ℝ)))).trans
      (le_max_right 1 _)
  have hstep16 : (c₅ * Real.log (r : ℝ)) ^ r <
      Real.exp (c₆ * (r : ℝ) * Real.iterClipLog 2 (r : ℝ)) := by
    have hbase_pos : 0 < c₅ * Real.log (r : ℝ) := by positivity
    rw [← Real.exp_log (pow_pos hbase_pos r), Real.log_pow,
      Real.log_mul (by linarith) hlogr_pos.ne', Real.exp_lt_exp]
    have hlin : Real.log c₅ + Real.log (Real.log (r : ℝ)) < c₆ * Real.iterClipLog 2 (r : ℝ) := by
      have h1 : Real.log c₅ ≤ Real.log c₅ * Real.iterClipLog 2 (r : ℝ) :=
        le_mul_of_one_le_right (Real.log_pos hc₅).le hiter_ge1
      dsimp [c₆]
      nlinarith
    nlinarith
  set m : ℝ := 10 * c₆
  set c : ℝ := m ^ 2
  have hm_gt20 : 20 < m := by dsimp [m]; linarith
  have hc_gt400 : 400 < c := by dsimp [c]; nlinarith
  have hlogY_gt1 : 1 < Real.log Y :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hr_le_div : (r : ℝ) ≤ 5 * Y / Real.log Y := primeCounting_floor_le_five_mul_div_log hY
  have hr_le_cY : (r : ℝ) ≤ c * Y := by
    have h5Y : 5 * Y / Real.log Y ≤ 5 * Y := _root_.div_le_self (by linarith) hlogY_gt1.le
    nlinarith
  have hcY_pos : 0 < c * Y := by nlinarith
  have hiter_mono : Real.iterClipLog 2 (r : ℝ) ≤ Real.iterClipLog 2 (c * Y) :=
    Real.monotoneOn_iterClipLog 2 hr_pos hcY_pos hr_le_cY
  have hcoef : 5 * c₆ * (Real.log c + 1) ≤ c := by
    have hlogc : Real.log c ≤ 2 * (m - 1) := by
      dsimp [c]
      rw [Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < m)]
    have h5c6 : 5 * c₆ = m / 2 := by dsimp [m]; ring
    rw [h5c6]
    dsimp [c]
    nlinarith
  have hlogcY_pos : 0 < Real.log (c * Y) := Real.log_pos (by nlinarith)
  have hquot : c₆ * (5 * Y / Real.log Y) ≤ c * Y / Real.log (c * Y) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hlogcY_pos,
      Real.log_mul (by linarith) (by linarith)]
    have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
    have h1 : Real.log c ≤ Real.log c * Real.log Y :=
      le_mul_of_one_le_right hlogc_pos.le hlogY_gt1.le
    have hsub : 5 * c₆ * (Real.log c + Real.log Y) ≤ c * Real.log Y := by nlinarith
    have hmY := mul_le_mul_of_nonneg_right hsub (by linarith : 0 ≤ Y)
    linarith
  have hexp_le : Real.exp (c₆ * (r : ℝ) * Real.iterClipLog 2 (r : ℝ)) ≤
      Real.stewartDelta (c * Y) := by
    rw [Real.stewartDelta_def, Real.exp_le_exp]
    calc c₆ * (r : ℝ) * Real.iterClipLog 2 (r : ℝ)
        ≤ c₆ * (5 * Y / Real.log Y) * Real.iterClipLog 2 (c * Y) := by
          have hm1 : c₆ * (r : ℝ) ≤ c₆ * (5 * Y / Real.log Y) :=
            mul_le_mul_of_nonneg_left hr_le_div (by linarith)
          exact mul_le_mul hm1 hiter_mono (by linarith) (by positivity)
      _ ≤ (c * Y / Real.log (c * Y)) * Real.iterClipLog 2 (c * Y) :=
          mul_le_mul_of_nonneg_right hquot (by linarith [hiter_ge1, hiter_mono])
      _ = c * Y * Real.iterClipLog 2 (c * Y) / Real.log (c * Y) := div_mul_eq_mul_div _ _ _
  exact hstep16.trans_le hexp_le

private lemma prod_nth_prime_pow_padicValNat_eq {N m : ℕ}
    (hm : m ∈ Nat.factoredNumbers (Nat.primesLE N)) :
    ∏ j : Fin N.primeCounting,
      (Nat.nth Nat.Prime j) ^ padicValNat (Nat.nth Nat.Prime j) m = m := by
  have hS : ∀ q ∈ Nat.primesLE N, q.Prime := fun q hq ↦ (Nat.mem_primesLE.mp hq).2
  have h1 := TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS hm
  rw [Nat.prod_primesLE_eq_prod_range_nth
    (fun q ↦ q ^ padicValNat q m) N, ← Fin.prod_univ_eq_prod_range] at h1
  exact h1

private lemma log_div_of_mem_factoredNumbers_primesLE {N a b : ℕ}
    (ha : a ∈ Nat.factoredNumbers (Nat.primesLE N))
    (hb : b ∈ Nat.factoredNumbers (Nat.primesLE N)) :
    Real.log ((b : ℝ) / a) =
      ∑ j : Fin N.primeCounting,
        (((padicValNat (Nat.nth Nat.Prime j) b : ℤ) -
          padicValNat (Nat.nth Nat.Prime j) a : ℤ) : ℝ) *
          Real.log (Nat.nth Nat.Prime j : ℝ) := by
  have ha0 : a ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers ha
  have hb0 : b ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hb
  have hlog_prod : ∀ (m : ℕ), m ∈ Nat.factoredNumbers (Nat.primesLE N) →
      Real.log (m : ℝ) = ∑ j : Fin N.primeCounting,
        (padicValNat (Nat.nth Nat.Prime j) m : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) := by
    intro m hm
    conv_lhs => rw [← prod_nth_prime_pow_padicValNat_eq hm]
    push_cast
    rw [Real.log_prod fun (j : Fin N.primeCounting) _ ↦ pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.prime_nth_prime j).ne_zero)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_pow]
  rw [Real.log_div (Nat.cast_ne_zero.mpr hb0) (Nat.cast_ne_zero.mpr ha0),
    hlog_prod b hb, hlog_prod a ha, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma abs_padicValNat_sub_le_three_mul_log {a b : ℕ} (ha3 : 3 ≤ a) (hb_pos : 0 < b)
    (hb_le_2a : b ≤ 2 * a) (q : ℕ) :
    |(((padicValNat q b : ℤ) - padicValNat q a : ℤ) : ℝ)| ≤ 3 * Real.log (a : ℝ) := by
  have hbR_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hloga_gt1 : 1 < Real.log (a : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hb_lt_sq : (b : ℝ) ≤ (a : ℝ) ^ (2 : ℕ) := by
    have hb2a : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb_le_2a
    nlinarith
  have hlogb_le : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
    have h1 := Real.log_le_log hbR_pos hb_lt_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hvb : (padicValNat q b : ℝ) ≤ 3 * Real.log (a : ℝ) := by
    have hv := TauCeti.padicValNat_le_log_div_log_two q b
    have hdiv : Real.log (b : ℝ) / Real.log 2 ≤ 3 * Real.log (a : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact hv.trans hdiv
  have hva : (padicValNat q a : ℝ) ≤ 3 * Real.log (a : ℝ) := by
    have hv := TauCeti.padicValNat_le_log_div_log_two q a
    have hdiv : Real.log (a : ℝ) / Real.log 2 ≤ 3 * Real.log (a : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact hv.trans hdiv
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (padicValNat q b),
    Nat.cast_nonneg (α := ℝ) (padicValNat q a)]

/-- Uniform consecutive-gap lower bound for $y$-smooth integer sequences: there exists an absolute
constant `c > 0` such that for every function `y : ℝ → ℝ` that is nondecreasing on `(0, ∞)` and
satisfies `y x ≥ 3` for all `x > 0`, and every index `i ≥ 3`,
`n_i / (log n_i) ^ δ(c * y(n_{i+1})) < n_{i+1} - n_i`. -/
theorem exists_uniform_smoothSeq_gap_lower_bound :
    ∃ c > 0, ∀ (y : ℝ → ℝ),
      MonotoneOn y (Set.Ioi 0) →
      (∀ x > 0, 3 ≤ y x) →
      ∀ i ≥ 3,
        (Nat.smoothSeq y i : ℝ) /
            (Real.log (Nat.smoothSeq y i)) ^
              Real.stewartDelta (c * y (Nat.smoothSeq y (i + 1))) <
          (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i := by
  obtain ⟨c₃, hc₃_gt1, hc₃_bound⟩ := exists_prime_linearForm_log_lower_bound
  let c₅ : ℝ := 100 * c₃
  have hc₅_gt1 : 1 < c₅ := by dsimp [c₅]; linarith
  let c : ℝ := (10 * (Real.log c₅ + 2)) ^ 2
  have hc_pos : 0 < c := by
    have hlog_pos : 0 < Real.log c₅ := Real.log_pos hc₅_gt1
    dsimp [c]
    exact sq_pos_of_pos (by linarith)
  refine ⟨c, hc_pos, fun y hy_mono hy_ge i hi3 ↦ ?_⟩
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  set a : ℕ := smoothSeq y i
  set b : ℕ := smoothSeq y (i + 1)
  have ha3 : 3 ≤ a := three_le_smoothSeq hy_ge hi3
  have hab : a < b := strictMono_smoothSeq hy2 (Nat.lt_succ_self i)
  have hb_le_2a : b ≤ 2 * a := smoothSeq_succ_le_two_mul hy_mono hy2 (by omega)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hdiv_gt1 : 1 < (b : ℝ) / a := by
    rw [one_lt_div ha_pos]
    exact_mod_cast hab
  have hstep9_10 : (a : ℝ) * Real.log ((b : ℝ) / a) < (b : ℝ) - a := by
    have hlt := Real.log_lt_sub_one_of_pos (_root_.div_pos hb_pos ha_pos) hdiv_gt1.ne'
    have hmul := mul_lt_mul_of_pos_left hlt ha_pos
    rwa [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hmul
  set Y : ℝ := y (b : ℝ)
  have hY3 : 3 ≤ Y := hy_ge (b : ℝ) hb_pos
  set N : ℕ := Nat.floor Y
  have hN3 : 3 ≤ N := Nat.le_floor hY3
  set r : ℕ := N.primeCounting
  have hr2 : 2 ≤ r :=
    (by decide : 2 ≤ (3 : ℕ).primeCounting).trans (Nat.monotone_primeCounting hN3)
  have ha_mem : a ∈ Nat.factoredNumbers (Nat.primesLE N) := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    refine ⟨by omega, fun q hq ↦ ?_⟩
    obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
    have ha_sm := (mem_smoothSeqSet_iff_prime_dvd (by linarith [hy_ge a ha_pos])).mp
      (smoothSeq_mem_smoothSeqSet hy2 (by omega : 1 ≤ i))
    have hya_le_Y : y (a : ℝ) ≤ Y :=
      hy_mono ha_pos hb_pos (Nat.cast_le.mpr hab.le)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((ha_sm.2 q hq_prime hq_dvd).trans hya_le_Y), hq_prime⟩
  have hb_mem : b ∈ Nat.factoredNumbers (Nat.primesLE N) := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    refine ⟨by omega, fun q hq ↦ ?_⟩
    obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hb_sm := (mem_smoothSeqSet_iff_prime_dvd (by linarith [hY3])).mp
      (smoothSeq_mem_smoothSeqSet hy2 (by omega : 1 ≤ i + 1))
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hb_sm.2 q hq_prime hq_dvd), hq_prime⟩
  let p : Fin r → ℕ := fun j ↦ Nat.nth Nat.Prime j
  let l : Fin r → ℤ := fun j ↦ (padicValNat (p j) b : ℤ) - padicValNat (p j) a
  have hp_prime : ∀ j : Fin r, (p j).Prime := fun j ↦ Nat.prime_nth_prime j
  have hp_inj : Function.Injective p := fun j₁ j₂ h ↦
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  have hlog_eq : Real.log ((b : ℝ) / a) = ∑ j : Fin r, (l j : ℝ) * Real.log (p j : ℝ) :=
    log_div_of_mem_factoredNumbers_primesLE ha_mem hb_mem
  have hlog_div_pos : 0 < Real.log ((b : ℝ) / a) := Real.log_pos hdiv_gt1
  have hl_ne : ∃ j : Fin r, l j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ j : Fin r, (l j : ℝ) * Real.log (p j : ℝ) = 0 := by simp [hall]
    linarith [hlog_eq]
  set B : ℝ := 3 * Real.log (a : ℝ)
  have hloga_gt1 : 1 < Real.log (a : ℝ) :=
    (Real.lt_log_iff_exp_lt ha_pos).mpr (by
      have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha3
      linarith [Real.exp_one_lt_d9])
  have hB3 : 3 ≤ B := by dsimp [B]; linarith
  have hlB : ∀ j : Fin r, |(l j : ℝ)| ≤ B := fun j ↦
    abs_padicValNat_sub_le_three_mul_log ha3 (by omega) hb_le_2a (p j)
  have hlin_lb := hc₃_bound (by omega : 1 ≤ r) p l B hp_prime hp_inj hl_ne hlB hB3
  rw [← hlog_eq, abs_of_pos hlog_div_pos] at hlin_lb
  have hprod_pos : 0 < ∏ j : Fin r, Real.log (p j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Real.log_pos (Nat.one_lt_cast.mpr (hp_prime j).one_lt)
  have hprod_le : (25 * c₃) ^ r * ∏ j : Fin r, Real.log (p j : ℝ) ≤
      (c₅ * Real.log (r : ℝ)) ^ r := by
    have hamgm := prod_le_mean_pow (by omega : 1 ≤ r)
      (fun j : Fin r ↦ Real.log_pos (Nat.one_lt_cast.mpr (hp_prime j).one_lt))
    have hsum := (sum_log_nth_prime_lt hr2).le
    have hmean : (∑ j : Fin r, Real.log (p j : ℝ)) / r ≤ 4 * Real.log (r : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      dsimp [p]
      linarith
    have hpow : ((∑ j : Fin r, Real.log (p j : ℝ)) / r) ^ r ≤ (4 * Real.log (r : ℝ)) ^ r :=
      pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun j _ ↦
        (Real.log_pos (Nat.one_lt_cast.mpr (hp_prime j).one_lt)).le) (Nat.cast_nonneg r)) hmean r
    calc (25 * c₃) ^ r * ∏ j : Fin r, Real.log (p j : ℝ)
        ≤ (25 * c₃) ^ r * (4 * Real.log (r : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_left (hamgm.trans hpow) (by positivity)
      _ = (c₅ * Real.log (r : ℝ)) ^ r := by
          rw [← mul_pow]
          dsimp [c₅]
          ring_nf
  have hdelta_gt : (c₅ * Real.log (r : ℝ)) ^ r < Real.stewartDelta (c * Y) :=
    mul_log_pow_lt_stewartDelta hc₅_gt1 hY3
  have hexp_lt :
      -Real.stewartDelta (c * Y) * Real.log (Real.log (a : ℝ)) <
        Real.log (Real.log ((b : ℝ) / a)) := by
    have hll_pos : 0 < Real.log (Real.log (a : ℝ)) := Real.log_pos hloga_gt1
    have h25_pow : (25 : ℝ) ≤ (25 : ℝ) ^ r := by
      calc (25 : ℝ) = (25 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (25 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log B ≤
        (25 * c₃) ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log (Real.log (a : ℝ)) := by
      have hlogB := log_three_mul_log_le ha3
      calc c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log B
          ≤ c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * (25 * Real.log (Real.log (a : ℝ))) :=
            mul_le_mul_of_nonneg_left hlogB (by positivity)
        _ = 25 * (c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log (Real.log (a : ℝ))) := by
            ring
        _ ≤ (25 : ℝ) ^ r *
              (c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log (Real.log (a : ℝ))) :=
            mul_le_mul_of_nonneg_right h25_pow (by positivity)
        _ = (25 * c₃) ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log (Real.log (a : ℝ)) := by
            rw [mul_pow]; ring
    have h2 : (25 * c₃) ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log (Real.log (a : ℝ)) <
        Real.stewartDelta (c * Y) * Real.log (Real.log (a : ℝ)) :=
      mul_lt_mul_of_pos_right (hprod_le.trans_lt hdelta_gt) hll_pos
    linarith
  have hrpow_lt : (Real.log (a : ℝ)) ^ (-Real.stewartDelta (c * Y)) < Real.log ((b : ℝ) / a) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log (a : ℝ)), mul_comm]
    have hexp := Real.exp_lt_exp.mpr hexp_lt
    rwa [Real.exp_log hlog_div_pos] at hexp
  have hdiv_lt : (a : ℝ) / (Real.log (a : ℝ)) ^ Real.stewartDelta (c * Y) <
      (a : ℝ) * Real.log ((b : ℝ) / a) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ Real.log (a : ℝ))]
    exact mul_lt_mul_of_pos_left hrpow_lt ha_pos
  exact hdiv_lt.trans hstep9_10

/-- Consecutive-gap lower bound for the $y$-smooth sequence $(n_i)_{i=1}^\infty$: for every
function `y : ℝ → ℝ` that is nondecreasing on `(0, ∞)` and satisfies `y x ≥ 3` for all `x > 0`,
there exists `c > 0` such that for all `i ≥ 3`,
`n_i / (log n_i) ^ δ(c * y(n_{i+1})) < n_{i+1} - n_i`. -/
theorem exists_smoothSeq_gap_lower_bound
    (y : ℝ → ℝ) (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x) :
    ∃ c > 0, ∀ i ≥ 3,
      (Nat.smoothSeq y i : ℝ) /
          (Real.log (Nat.smoothSeq y i)) ^
            Real.stewartDelta (c * y (Nat.smoothSeq y (i + 1))) <
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_uniform_smoothSeq_gap_lower_bound
  exact ⟨c, hc_pos, hc_bound y hy_mono hy_ge⟩

end Nat

namespace Real

private lemma four_mul_le_exp_of_sixteen_le {u : ℝ} (hu : 16 ≤ u) :
    4 * u ≤ Real.exp u := by
  have hhalf : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hhalf 2
  rw [← Real.exp_nat_mul] at hsq
  have heq : ((2 : ℕ) : ℝ) * (u / 2) = u := by push_cast; ring
  rw [heq] at hsq
  nlinarith

private lemma exists_eventually_stewartDelta_le_of_lt_exp_one
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {c : ℝ} (hc : 0 < c) (hexp : ∀ n : ℕ, 1 ≤ n → c * y n < Real.exp 1) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in Filter.atTop, Real.stewartDelta (c * y n) ≤ K := by
  by_cases hgt1 : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ 1 < c * y n₀
  · obtain ⟨n₀, hn₀_pos, hn₀_gt1⟩ := hgt1
    refine ⟨Real.exp (3 / Real.log (c * y n₀)), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    have hn₀R : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcyn_ge : c * y n₀ ≤ c * y n :=
      mul_le_mul_of_nonneg_left (hy_mono hn₀R hnR (Nat.cast_le.mpr hn)) hc.le
    have hcyn_lt_e : c * y n < Real.exp 1 := hexp n (by omega)
    have hlog0_pos : 0 < Real.log (c * y n₀) := Real.log_pos hn₀_gt1
    have hlog_ge : Real.log (c * y n₀) ≤ Real.log (c * y n) :=
      Real.log_le_log (by linarith) hcyn_ge
    have hiter_eq1 : iterClipLog 2 (c * y n) = 1 := by
      have hlog_lt1 : Real.log (c * y n) ≤ 1 :=
        (Real.log_le_iff_le_exp (by linarith)).mpr hcyn_lt_e.le
      rw [iterClipLog_two, max_eq_left hlog_lt1, Real.log_one, max_eq_left zero_le_one]
    rw [stewartDelta_def, hiter_eq1, mul_one, Real.exp_le_exp]
    calc c * y n / Real.log (c * y n)
        ≤ 3 / Real.log (c * y n) :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by linarith)
      _ ≤ 3 / Real.log (c * y n₀) :=
          div_le_div_of_nonneg_left (by norm_num) hlog0_pos hlog_ge
  · push Not at hgt1
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcyn_pos : 0 < c * y n := mul_pos hc (by linarith [hy_ge n hnR])
    have hcyn_le1 : c * y n ≤ 1 := hgt1 n hn
    have hlog_np : Real.log (c * y n) ≤ 0 := Real.log_nonpos hcyn_pos.le hcyn_le1
    have hiter_nn : 0 ≤ iterClipLog 2 (c * y n) := (iterClipLog_pos (by omega) _).le
    rw [stewartDelta_def]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hcyn_pos.le hiter_nn) hlog_np)

private lemma eventually_stewartDelta_le_sqrt_log
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.stewartDelta (c * y n) ≤ (Real.log n) ^ (1 / 2 : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hev_L1 : ∀ᶠ n : ℕ in Filter.atTop, iterClipLog 1 (n : ℝ) = Real.log n := by
    filter_upwards [hcast.eventually (eventually_iterClipLog_succ_eq_log 0)] with n hn
    simpa using hn
  have hev_L2 : ∀ᶠ n : ℕ in Filter.atTop, iterClipLog 2 (n : ℝ) = Real.log (iterClipLog 1 n) :=
    hcast.eventually (eventually_iterClipLog_succ_eq_log 1)
  have hev_L3 : ∀ᶠ n : ℕ in Filter.atTop, iterClipLog 3 (n : ℝ) = Real.log (iterClipLog 2 n) :=
    hcast.eventually (eventually_iterClipLog_succ_eq_log 2)
  have hev_L4 : ∀ᶠ n : ℕ in Filter.atTop, iterClipLog 4 (n : ℝ) = Real.log (iterClipLog 3 n) :=
    hcast.eventually (eventually_iterClipLog_succ_eq_log 3)
  have hev_L4_ge16 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ iterClipLog 4 (n : ℝ) :=
    hcast.eventually ((tendsto_iterClipLog_atTop 4).eventually_ge_atTop 16)
  by_cases hexp : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ Real.exp 1 ≤ c * y N₁
  · obtain ⟨N₁, hN₁_pos, hN₁_ge⟩ := hexp
    have hev_o := hy_o.bound (show (0 : ℝ) < 1 / (4 * c) by positivity)
    filter_upwards [Filter.eventually_ge_atTop N₁, hev_L1, hev_L2, hev_L3, hev_L4, hev_L4_ge16,
      hev_o] with n hnN₁ hL1 hL2 hL3 hL4 hL4_16 ho
    set L₁ := iterClipLog 1 (n : ℝ)
    set L₂ := iterClipLog 2 (n : ℝ)
    set L₃ := iterClipLog 3 (n : ℝ)
    set L₄ := iterClipLog 4 (n : ℝ)
    have hL₃_pos : 0 < L₃ := iterClipLog_pos (by omega) n
    have hL₂_pos : 0 < L₂ := iterClipLog_pos (by omega) n
    have hL₁_pos : 0 < L₁ := iterClipLog_pos (by omega) n
    have hL₃_eq_exp : L₃ = Real.exp L₄ := by
      have h := congrArg Real.exp hL4
      rw [Real.exp_log hL₃_pos] at h
      exact h.symm
    have hL₃_ge : 4 * L₄ ≤ L₃ := hL₃_eq_exp ▸ four_mul_le_exp_of_sixteen_le hL4_16
    have hL₃_16 : 16 ≤ L₃ := by linarith
    have hL₂_eq_exp : L₂ = Real.exp L₃ := by
      have h := congrArg Real.exp hL3
      rw [Real.exp_log hL₂_pos] at h
      exact h.symm
    have hL₂_ge : 4 * L₃ ≤ L₂ := hL₂_eq_exp ▸ four_mul_le_exp_of_sixteen_le hL₃_16
    have hcyn_ge_e : Real.exp 1 ≤ c * y n := by
      have hN1R : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (by omega)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hy_le : y N₁ ≤ y n := hy_mono hN1R hnR (Nat.cast_le.mpr hnN₁)
      exact hN₁_ge.trans (mul_le_mul_of_nonneg_left hy_le hc.le)
    set X : ℝ := (1 / 4 : ℝ) * L₂ * L₃ / L₄
    have hyn_pos : 0 < y n := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      linarith [hy_ge n hnR]
    have hcyn_le_X : c * y n ≤ X := by
      have hRHS_pos : 0 < L₂ * L₃ / L₄ := by positivity
      rw [Real.norm_of_nonneg hyn_pos.le, Real.norm_of_nonneg hRHS_pos.le] at ho
      have hm := mul_le_mul_of_nonneg_left ho hc.le
      dsimp [X]
      calc c * y n ≤ c * (1 / (4 * c) * (L₂ * L₃ / L₄)) := hm
        _ = (1 / 4 : ℝ) * L₂ * L₃ / L₄ := by field_simp [hc.ne']
    have hX_ge_L2 : L₂ ≤ X := by
      dsimp [X]
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hX_le_sq : X ≤ L₂ ^ 2 := by
      dsimp [X]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hdelta_mono : stewartDelta (c * y n) ≤ stewartDelta X :=
      monotoneOn_stewartDelta hcyn_ge_e (hcyn_ge_e.trans hcyn_le_X) hcyn_le_X
    have hlogX_ge : L₃ ≤ Real.log X := by
      rw [hL3]
      exact Real.log_le_log hL₂_pos hX_ge_L2
    have hlogX_le : Real.log X ≤ 2 * L₃ := by
      have h1 := Real.log_le_log (by linarith : 0 < X) hX_le_sq
      rwa [Real.log_pow, Nat.cast_ofNat, ← hL3] at h1
    have hiterX_le : iterClipLog 2 X ≤ 2 * L₄ := by
      rw [iterClipLog_two, max_eq_right (by linarith : 1 ≤ Real.log X)]
      refine max_le (by linarith) ?_
      calc Real.log (Real.log X)
          ≤ Real.log (2 * L₃) := Real.log_le_log (by linarith) hlogX_le
        _ = Real.log 2 + L₄ := by rw [Real.log_mul two_ne_zero hL₃_pos.ne', hL4]
        _ ≤ 2 * L₄ := by linarith [Real.log_two_lt_d9]
    have hdeltaX_le : stewartDelta X ≤ (Real.log n) ^ (1 / 2 : ℝ) := by
      rw [stewartDelta_def, ← hL1, rpow_def_of_pos hL₁_pos, ← hL2, exp_le_exp]
      have hnum : X * iterClipLog 2 X ≤ ((1 / 2 : ℝ) * L₂) * L₃ := by
        calc X * iterClipLog 2 X
            ≤ ((1 / 4 : ℝ) * L₂ * L₃ / L₄) * (2 * L₄) :=
              mul_le_mul_of_nonneg_left hiterX_le (by linarith)
          _ = ((1 / 2 : ℝ) * L₂) * L₃ := by field_simp [show L₄ ≠ 0 by linarith]; ring
      rw [div_le_iff₀ (by linarith)]
      calc X * iterClipLog 2 X
          ≤ ((1 / 2 : ℝ) * L₂) * L₃ := hnum
        _ ≤ ((1 / 2 : ℝ) * L₂) * Real.log X :=
            mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
        _ = L₂ * (1 / 2 : ℝ) * Real.log X := by ring
    exact hdelta_mono.trans hdeltaX_le
  · push Not at hexp
    obtain ⟨K, hK_ev⟩ := exists_eventually_stewartDelta_le_of_lt_exp_one hy_mono hy_ge hc hexp
    have hK_le_sqrt : ∀ᶠ n : ℕ in Filter.atTop, K ≤ (Real.log n) ^ (1 / 2 : ℝ) := by
      have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp hcast
      filter_upwards [hlog_top.eventually_ge_atTop (max 1 (K ^ 2))] with n hn
      have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hn
      rcases le_or_gt K 0 with hK0 | hK0
      · exact hK0.trans (rpow_nonneg (by linarith) _)
      · have hK2 : K ^ (2 : ℕ) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hn
        have hr := rpow_le_rpow (by positivity) hK2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← rpow_natCast, ← rpow_mul hK0.le, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
          rpow_one] at hr
    filter_upwards [hK_ev, hK_le_sqrt] with n h1 h2
    exact h1.trans h2

private lemma eventually_log_rpow_sqrt_log_le_sqrt :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ ((Real.log n) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hll_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)
  filter_upwards [Filter.eventually_ge_atTop 3, hll_top.eventually_ge_atTop 64] with n hn3 hll64
  set L : ℝ := Real.log (n : ℝ)
  set M : ℝ := Real.log L
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL_eq : L = Real.exp M := (Real.exp_log hL_pos).symm
  have hsqrtL_ge : 2 * M ≤ L ^ (1 / 2 : ℝ) := by
    rw [rpow_def_of_pos hL_pos, show M * (1 / 2 : ℝ) = M / 2 by ring]
    have h4 : (M / 4) ^ 2 ≤ Real.exp (M / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (M / 4)]) 2
    have heq : ((2 : ℕ) : ℝ) * (M / 4) = M / 2 := by push_cast; ring
    rw [← Real.exp_nat_mul, heq] at h4
    nlinarith
  have hexp_bound : L ^ (1 / 2 : ℝ) * M ≤ (1 / 2 : ℝ) * L := by
    have hm := mul_le_mul_of_nonneg_left hsqrtL_ge (rpow_nonneg hL_pos.le (1 / 2 : ℝ))
    have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← rpow_add hL_pos]; norm_num
    linarith
  rw [rpow_def_of_pos hL_pos, rpow_def_of_pos hn_pos, Real.exp_le_exp]
  dsimp [L, M] at hexp_bound ⊢
  linarith

/-- If `y` is nondecreasing on `(0, ∞)` with `y x ≥ 3` for all `x > 0` and satisfies
`y n = o(log_2 n * log_3 n / log_4 n)` along `Filter.atTop`, then for every `c > 0`,
`(log n) ^ δ(c * y n) = o(n)` as `n → ∞`. -/
theorem isLittleO_log_rpow_stewartDelta_of_isLittleO
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n))
    {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ (Real.log n) ^ Real.stewartDelta (c * y n)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((1 / ε) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max 3 N₀),
    eventually_stewartDelta_le_sqrt_log hy_mono hy_ge hy_o hc,
    eventually_log_rpow_sqrt_log_le_sqrt] with n hn hdelta hsqrt
  have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 3 N₀).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_d9]
  have hrpow_le : (Real.log n) ^ Real.stewartDelta (c * y n) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    (rpow_le_rpow_of_exponent_le hlog_ge1 hdelta).trans hsqrt
  have hsqrt_le_eps : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ε * n := by
    have hn_ge_eps : (1 / ε) ^ (2 : ℕ) ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr hnN₀)
    have hinv_le : 1 / ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := rpow_le_rpow (by positivity) hn_ge_eps (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← rpow_natCast, ← rpow_mul (by positivity),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, rpow_one] at hr
    have hm := mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg hε.le (rpow_nonneg hn_pos.le (1 / 2 : ℝ)))
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
      rw [← rpow_add hn_pos]; norm_num
    have hsimp : ε * (n : ℝ) ^ (1 / 2 : ℝ) * (1 / ε) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [hε.ne']
    linarith [show ε * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = ε * n by
      rw [mul_assoc, hsq]]
  rw [Real.norm_of_nonneg (rpow_nonneg (by linarith) _), Real.norm_of_nonneg hn_pos.le]
  exact hrpow_le.trans hsqrt_le_eps

end Real

namespace Nat

/-- Unconditional consecutive-gap divergence in `ℝ`: if `y` is nondecreasing on `(0, ∞)` with
`y x ≥ 3` for all `x > 0` and satisfies `y n = o(log_2 n * log_3 n / log_4 n)`, then
`n_{i+1} - n_i → +∞` as `i → ∞`. -/
theorem tendsto_smoothSeq_gap_atTop_of_isLittleO
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n)) :
    Filter.Tendsto
      (fun i : ℕ ↦ (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i)
      Filter.atTop Filter.atTop := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_smoothSeq_gap_lower_bound y hy_mono hy_ge
  have ho := Real.isLittleO_log_rpow_stewartDelta_of_isLittleO hy_mono hy_ge hy_o hc_pos
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  have hseq_top : Filter.Tendsto (fun i : ℕ ↦ smoothSeq y (i + 1)) Filter.atTop Filter.atTop :=
    (tendsto_smoothSeq_atTop hy2).comp (Filter.tendsto_add_atTop_nat 1)
  rw [Filter.tendsto_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hev_m := ho.bound (show (0 : ℝ) < 1 / (2 * M') by positivity)
  filter_upwards [Filter.eventually_ge_atTop 3, hseq_top.eventually hev_m] with i hi3 hm
  set a : ℕ := smoothSeq y i
  set b : ℕ := smoothSeq y (i + 1)
  have ha3 : 3 ≤ a := three_le_smoothSeq hy_ge hi3
  have hab : a < b := strictMono_smoothSeq hy2 (Nat.lt_succ_self i)
  have hb_le_2a : (b : ℝ) ≤ 2 * (a : ℝ) := by
    exact_mod_cast smoothSeq_succ_le_two_mul hy_mono hy2 (by omega)
  have ha_pos : (0 : ℝ) < a := by positivity
  have hloga_ge1 : 1 ≤ Real.log (a : ℝ) := by
    rw [Real.le_log_iff_exp_le ha_pos]
    have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha3
    linarith [Real.exp_one_lt_d9]
  have hlog_mono : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log ha_pos (Nat.cast_le.mpr hab.le)
  have hdelta_pos : 0 < Real.stewartDelta (c * y b) := Real.stewartDelta_pos _
  have hrpow_mono :
      (Real.log (a : ℝ)) ^ Real.stewartDelta (c * y b) ≤
        (Real.log (b : ℝ)) ^ Real.stewartDelta (c * y b) :=
    Real.rpow_le_rpow (by linarith) hlog_mono hdelta_pos.le
  have hb_bound :
      (Real.log (b : ℝ)) ^ Real.stewartDelta (c * y b) ≤ (1 / (2 * M')) * (b : ℝ) := by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (b : ℝ)) _),
      Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) b)] using hm
  have hden_le : (Real.log (a : ℝ)) ^ Real.stewartDelta (c * y b) ≤ (a : ℝ) / M' := by
    calc (Real.log (a : ℝ)) ^ Real.stewartDelta (c * y b)
        ≤ (1 / (2 * M')) * (b : ℝ) := hrpow_mono.trans hb_bound
      _ ≤ (1 / (2 * M')) * (2 * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left hb_le_2a (by positivity)
      _ = (a : ℝ) / M' := by field_simp [hM'_pos.ne']
  have hden_pos : 0 < (Real.log (a : ℝ)) ^ Real.stewartDelta (c * y b) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hM'_le : M' ≤ (a : ℝ) / (Real.log (a : ℝ)) ^ Real.stewartDelta (c * y b) := by
    rw [le_div_iff₀ hden_pos]
    have hm' := mul_le_mul_of_nonneg_left hden_le hM'_pos.le
    rwa [mul_div_cancel₀ _ hM'_pos.ne'] at hm'
  exact ((le_max_left M 1).trans hM'_le).trans (hc_bound i hi3).le

/-- Unconditional consecutive-gap divergence in `ℕ`: if `y` is nondecreasing on `(0, ∞)` with
`y x ≥ 3` for all `x > 0` and satisfies `y n = o(log_2 n * log_3 n / log_4 n)`, then
`n_{i+1} - n_i → ∞` in `ℕ` as `i → ∞`. -/
theorem tendsto_smoothSeq_sub_atTop_of_isLittleO
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n)) :
    Filter.Tendsto
      (fun i : ℕ ↦ Nat.smoothSeq y (i + 1) - Nat.smoothSeq y i)
      Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  have hreal := tendsto_smoothSeq_gap_atTop_of_isLittleO hy_mono hy_ge hy_o
  rw [Filter.tendsto_atTop] at hreal ⊢
  intro M
  filter_upwards [hreal M] with i hi
  have hle : smoothSeq y i ≤ smoothSeq y (i + 1) :=
    (strictMono_smoothSeq hy2 (Nat.lt_succ_self i)).le
  rw [← Nat.cast_sub hle] at hi
  exact_mod_cast hi

/-- Thue's gap divergence for integers with prime factors bounded by a fixed constant `y₀ ≥ 3`:
`n_{i+1} - n_i → +∞` as `i → ∞`. -/
theorem tendsto_smoothSeq_const_gap_atTop {y₀ : ℝ} (hy₀ : 3 ≤ y₀) :
    Filter.Tendsto
      (fun i : ℕ ↦ (Nat.smoothSeq (fun _ ↦ y₀) (i + 1) : ℝ) - Nat.smoothSeq (fun _ ↦ y₀) i)
      Filter.atTop Filter.atTop := by
  refine tendsto_smoothSeq_gap_atTop_of_isLittleO monotoneOn_const (fun _ _ ↦ hy₀) ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hev_L4 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.iterClipLog 4 (n : ℝ) = Real.log (Real.iterClipLog 3 n) :=
    hcast.eventually (Real.eventually_iterClipLog_succ_eq_log 3)
  have hev_L4_16 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ Real.iterClipLog 4 (n : ℝ) :=
    hcast.eventually ((Real.tendsto_iterClipLog_atTop 4).eventually_ge_atTop 16)
  have hev_L2 : ∀ᶠ n : ℕ in Filter.atTop, y₀ / ε ≤ Real.iterClipLog 2 (n : ℝ) :=
    hcast.eventually ((Real.tendsto_iterClipLog_atTop 2).eventually_ge_atTop (y₀ / ε))
  filter_upwards [hev_L4, hev_L4_16, hev_L2] with n hL4 hL4_16 hL2
  have hL3_pos : 0 < Real.iterClipLog 3 (n : ℝ) := Real.iterClipLog_pos (by omega) n
  have hL2_pos : 0 < Real.iterClipLog 2 (n : ℝ) := Real.iterClipLog_pos (by omega) n
  have hL3_eq : Real.iterClipLog 3 (n : ℝ) = Real.exp (Real.iterClipLog 4 (n : ℝ)) := by
    have h := congrArg Real.exp hL4
    rw [Real.exp_log hL3_pos] at h
    exact h.symm
  have hL3_ge : 4 * Real.iterClipLog 4 (n : ℝ) ≤ Real.iterClipLog 3 (n : ℝ) :=
    hL3_eq ▸ Real.four_mul_le_exp_of_sixteen_le hL4_16
  have hquot_ge1 : 1 ≤ Real.iterClipLog 3 (n : ℝ) / Real.iterClipLog 4 (n : ℝ) := by
    rw [one_le_div (by linarith)]
    linarith
  have hrhs_ge : Real.iterClipLog 2 (n : ℝ) ≤
      Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right hL2_pos.le hquot_ge1
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  have hm := mul_le_mul_of_nonneg_left (hL2.trans hrhs_ge) hε.le
  rwa [mul_div_cancel₀ _ hε.ne'] at hm

/-- Tijdeman's gap lower bound for integers with prime factors bounded by a fixed constant
`y₀ ≥ 3`: there exists `c > 0` such that whenever `3 ≤ n_i`,
`n_i / (log n_i) ^ c < n_{i+1} - n_i`. -/
theorem exists_smoothSeq_const_gap_lower_bound {y₀ : ℝ} (hy₀ : 3 ≤ y₀) :
    ∃ c > (0 : ℝ), ∀ i : ℕ, 3 ≤ Nat.smoothSeq (fun _ ↦ y₀) i →
      (Nat.smoothSeq (fun _ ↦ y₀) i : ℝ) /
          (Real.log (Nat.smoothSeq (fun _ ↦ y₀) i)) ^ c <
        (Nat.smoothSeq (fun _ ↦ y₀) (i + 1) : ℝ) - Nat.smoothSeq (fun _ ↦ y₀) i := by
  let y : ℝ → ℝ := fun _ ↦ y₀
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ :=
    exists_smoothSeq_gap_lower_bound y monotoneOn_const (fun _ _ ↦ hy₀)
  refine ⟨Real.stewartDelta (c₀ * y₀), Real.stewartDelta_pos _, fun i hi ↦ ?_⟩
  have hy2 : ∀ x > 0, 2 ≤ y x := fun _ _ ↦ by linarith
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hs0 : smoothSeq (fun _ ↦ y₀) 0 = 0 := smoothSeq_zero _
    have hs1 : smoothSeq (fun _ ↦ y₀) 1 = 1 := smoothSeq_one hy2
    have hs2 : smoothSeq (fun _ ↦ y₀) 2 = 2 := smoothSeq_two hy2
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega
  exact hc₀_bound i hi3

end Nat

end
