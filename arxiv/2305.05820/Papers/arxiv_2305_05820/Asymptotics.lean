module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Scaling Helpers for $m(n)$ and $k(n)$

This module collects the asymptotic growth, logarithm-to-power comparison, and threshold scaling
lemmas for $m(n) = \lfloor n^\alpha \rfloor_+$ and $k(n) = \lfloor \beta \log_2 n \rfloor_+$
used across the repeat-free (`RepeatFree.lean`), overlapping-repeat (`OverlapRepeat.lean`),
achievability (`Achievability.lean`), and Paley–Zygmund converse (`Converse.lean`,
`SecondConverse.lean`) analyses of Kel Levick and Ilan Shomorony, *Fundamental Limits of Multiple
Sequence Reconstruction from Substrings* (`arXiv:2305.05820v1`).

## Main declarations

- `Papers.arxiv_2305_05820.mSeq_le_rpow`: $(m(n) : \mathbb{R}) \le n^\alpha$.
- `Papers.arxiv_2305_05820.kSeq_le_mul_logb`: $(k(n) : \mathbb{R}) \le \beta \log_2 n$.
- `Papers.arxiv_2305_05820.two_pow_kSeq_inv_le`: $2^{-k(n)} \le 2 n^{-\beta}$.
- `Papers.arxiv_2305_05820.logb_two_le_rpow_div`:
  $\log_2 x \le x^\varepsilon / (\varepsilon \log 2)$.
- `Papers.arxiv_2305_05820.tendsto_natCast_rpow_neg_zero`: $n^\gamma \to 0$ for $\gamma < 0$.
- `Papers.arxiv_2305_05820.eventually_two_le_kSeq_and_lt`: eventually $2 \le k(n) < n$ for
  $\beta > 0$.
- `Papers.arxiv_2305_05820.eventually_two_le_mSeq_and_half_rpow_le`: eventually $2 \le m(n)$ and
  $\frac{1}{2} n^\alpha \le m(n)$ for $\alpha > 0$.
- `Papers.arxiv_2305_05820.eventually_mul_kSeq_add_two_le`: eventually $C (k(n) + 2) \le n$.
- `Papers.arxiv_2305_05820.eventually_mul_kSeq_pow_two_pow_le`: eventually
  $C k(n)^p 2^{a k(n)} \le m(n)^2 n^b$ when $a\beta < 2\alpha + b$.
- `Papers.arxiv_2305_05820.mul_pow_two_pow_inv_le` &
  `Papers.arxiv_2305_05820.quarter_mul_sq_le_choose_two`.

## Source correspondence

Corresponds to the asymptotic parameter regime $m = n^\alpha$, $k = \beta \log_2 n$ (`main.tex`
lines 340, 344–350) and the scaling steps in Sections III (`main.tex` lines 422–426), IV
(`main.tex` lines 504–516, 651–660), and V (`main.tex` lines 741–832).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_05820

open Filter
open scoped Topology

/-- For all $n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$,
$(m(n) : \mathbb{R}) = \lfloor n^\alpha \rfloor_+ \le n^\alpha$. -/
theorem mSeq_le_rpow (α : ℝ) (n : ℕ) : (mSeq α n : ℝ) ≤ (n : ℝ) ^ α := by
  rw [mSeq_def]
  exact Nat.floor_le (by positivity)

/-- For $\alpha \ge 0$ and $n \ge 1$, $1 \le m(n) = \lfloor n^\alpha \rfloor_+$. -/
theorem one_le_mSeq {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ mSeq α n := by
  rw [mSeq_def]
  refine Nat.le_floor ?_
  have : (1 : ℝ) ^ α ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) hα
  simpa using this

/-- For $\beta > 0$ and $n \ge 1$,
$(k(n) : \mathbb{R}) = \lfloor \beta \log_2 n \rfloor_+ \le \beta \log_2 n$. -/
theorem kSeq_le_mul_logb {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    (kSeq β n : ℝ) ≤ β * Real.logb 2 (n : ℝ) := by
  rw [kSeq_def]
  apply Nat.floor_le
  exact mul_nonneg hβ.le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))

/-- For $\beta > 0$ and $n \ge 1$, $2^{-k(n)} \le 2 \cdot n^{-\beta}$. -/
theorem two_pow_kSeq_inv_le {β : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ (kSeq β n))⁻¹ ≤ 2 * (n : ℝ) ^ (-β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : β * Real.logb 2 (n : ℝ) - 1 ≤ (kSeq β n : ℝ) := by
    rw [kSeq_def]
    have h : β * Real.logb 2 (n : ℝ) < (⌊β * Real.logb 2 (n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one (β * Real.logb 2 (n : ℝ))
    linarith
  have hpow_ge : (2 : ℝ) ^ (β * Real.logb 2 (n : ℝ) - 1) ≤ (2 : ℝ) ^ (kSeq β n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt
  have hpow_eq : (2 : ℝ) ^ (β * Real.logb 2 (n : ℝ) - 1) = (n : ℝ) ^ β / 2 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, mul_comm β, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  rw [hpow_eq] at hpow_ge
  have hpos1 : 0 < (n : ℝ) ^ β / 2 := by positivity
  have hinv := inv_anti₀ hpos1 hpow_ge
  rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le] at hinv
  exact hinv

/-- For any $x > 0$ and $\varepsilon > 0$, $\log_2 x \le x^\varepsilon / (\varepsilon \log 2)$. -/
theorem logb_two_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.logb 2 x ≤ x ^ ε / (ε * Real.log 2) := by
  rw [Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow hx ε).symm
  have h2 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  have h3 : ε * Real.log x ≤ x ^ ε := by linarith
  rw [div_le_div_iff₀ hlog2 (mul_pos hε hlog2)]
  nlinarith

/-- For any exponent $\gamma < 0$, $(n : \mathbb{R})^\gamma \to 0$ as $n \to \infty$. -/
theorem tendsto_natCast_rpow_neg_zero {γ : ℝ} (hγ : γ < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -γ)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- For $\beta > 0$, eventually $2 \le k(n)$ and $k(n) < n$. -/
theorem eventually_two_le_kSeq_and_lt {β : ℝ} (hβ_pos : 0 < β) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ kSeq β n ∧ kSeq β n < n := by
  have h1 : ∀ᶠ n : ℕ in atTop, 2 ≤ kSeq β n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ (2 / β)) + 2)] with n hn
    rw [kSeq_def]
    apply Nat.le_floor
    have hn2 : (2 : ℝ) ^ (2 / β) ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ (2 / β) ≤ (Nat.ceil ((2 : ℝ) ^ (2 / β)) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (2 / β)) ≤ n)
    have hlog : 2 / β ≤ Real.logb 2 (n : ℝ) := by
      have hself : Real.logb 2 ((2 : ℝ) ^ (2 / β)) = 2 / β :=
        Real.logb_rpow (by norm_num) (by norm_num)
      rw [← hself]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hn2
    have hmul := mul_le_mul_of_nonneg_left hlog hβ_pos.le
    rw [mul_div_cancel₀ _ hβ_pos.ne'] at hmul
    exact_mod_cast hmul
  have h2 : ∀ᶠ n : ℕ in atTop, kSeq β n < n := by
    have hC : 0 < (1 / 2 : ℝ) * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    filter_upwards [eventually_ge_atTop
      (Nat.ceil ((2 * β / ((1 / 2 : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 2)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_le := logb_two_le_rpow_div hn_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hk_le := kSeq_le_mul_logb hβ_pos hn1
    have hsqrt_le : 2 * β / ((1 / 2 : ℝ) * Real.log 2) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hbase : (2 * β / ((1 / 2 : ℝ) * Real.log 2)) ^ (2 : ℝ) ≤ (n : ℝ) := by
        calc (2 * β / ((1 / 2 : ℝ) * Real.log 2)) ^ (2 : ℝ)
            ≤ (Nat.ceil ((2 * β / ((1 / 2 : ℝ) * Real.log 2)) ^ (2 : ℝ)) : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast (by omega :
              Nat.ceil ((2 * β / ((1 / 2 : ℝ) * Real.log 2)) ^ (2 : ℝ)) ≤ n)
      have hrpow := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by positivity)] at hrpow
      norm_num at hrpow
      exact hrpow
    have hprod : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hlt_real : (kSeq β n : ℝ) < (n : ℝ) := by
      calc (kSeq β n : ℝ) ≤ β * Real.logb 2 (n : ℝ) := hk_le
        _ ≤ β * ((n : ℝ) ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.log 2)) :=
            mul_le_mul_of_nonneg_left hlog_le hβ_pos.le
        _ = (β / ((1 / 2 : ℝ) * Real.log 2)) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ < (2 * β / ((1 / 2 : ℝ) * Real.log 2)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hn_pos _)
            exact div_lt_div_of_pos_right (by linarith) hC
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        _ = (n : ℝ) := hprod
    exact_mod_cast hlt_real
  exact h1.and h2

/-- For $\alpha > 0$, eventually $m(n) \ge 2$ and $(m(n) : \mathbb{R}) \ge \frac{1}{2} n^\alpha$. -/
theorem eventually_two_le_mSeq_and_half_rpow_le {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ mSeq α n ∧ (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (mSeq α n : ℝ) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 2] with n hn
  rw [mSeq_def]
  have hlt : (n : ℝ) ^ α < (⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) ^ α)
  exact ⟨Nat.le_floor (by exact_mod_cast hn), by linarith⟩

/-- For $\beta > 0$ and any constant $C \in \mathbb{N}$, eventually $C (k(n) + 2) \le n$. -/
theorem eventually_mul_kSeq_add_two_le {β : ℝ} (hβ : 0 < β) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (kSeq β n + 2) ≤ n := by
  let β' : ℝ := (C : ℝ) * β + 2 * (C : ℝ) + 1
  have hβ' : 0 < β' := by positivity
  filter_upwards [eventually_ge_atTop 2, eventually_two_le_kSeq_and_lt hβ'] with n hn2 ⟨_, hlt⟩
  have hle : C * (kSeq β n + 2) ≤ kSeq β' n := by
    have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := 1),
        Real.rpow_one]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
    have hk := kSeq_le_mul_logb hβ (by omega : 1 ≤ n)
    rw [kSeq_def β' n]
    apply Nat.le_floor; push_cast; dsimp [β']; nlinarith
  omega

/-- General asymptotic dominance helper for Paley–Zygmund denominators: whenever $\alpha > 0$,
$\beta > 0$, and $a \beta < 2\alpha + b$, eventually $C k(n)^p 2^{a k(n)} \le m(n)^2 n^b$. -/
theorem eventually_mul_kSeq_pow_two_pow_le {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p a b : ℕ) (hab : (a : ℝ) * β < 2 * α + (b : ℝ)) :
    ∀ᶠ n : ℕ in atTop, C * (kSeq β n : ℝ) ^ p * (2 : ℝ) ^ (a * kSeq β n) ≤
      (mSeq α n : ℝ) ^ 2 * (n : ℝ) ^ b := by
  let ε : ℝ := (2 * α + (b : ℝ) - (a : ℝ) * β) / ((p : ℝ) + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let D : ℝ := max C 1 * (β / (ε * Real.log 2)) ^ p
  have htend : Tendsto (fun n : ℕ ↦ D * (n : ℝ) ^ (-ε)) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_neg_zero (by linarith : -ε < 0)).const_mul D
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_mSeq_and_half_rpow_le hα,
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn ⟨_, hm_half⟩ hsmall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_le : (kSeq β n : ℝ) ≤ (β / (ε * Real.log 2)) * (n : ℝ) ^ ε :=
    (kSeq_le_mul_logb hβ hn).trans
      ((mul_le_mul_of_nonneg_left (logb_two_le_rpow_div hn_pos hε) hβ.le).trans_eq (by ring))
  have hk_pow : (kSeq β n : ℝ) ^ p ≤ (β / (ε * Real.log 2)) ^ p * (n : ℝ) ^ ((p : ℝ) * ε) :=
    (pow_le_pow_left₀ (by positivity) hk_le p).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) p, ← Real.rpow_mul hn_pos.le,
            mul_comm (p : ℝ)])
  have h2pow : (2 : ℝ) ^ (a * kSeq β n) ≤ (n : ℝ) ^ ((a : ℝ) * β) := by
    have h1 : (2 : ℝ) ^ (kSeq β n) ≤ (n : ℝ) ^ β := by
      rw [← Real.rpow_natCast 2]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (kSeq_le_mul_logb hβ hn)).trans_eq
        (by rw [mul_comm β, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hn_pos])
    rw [mul_comm a, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h1 a).trans_eq
      (by rw [← Real.rpow_natCast ((n : ℝ) ^ β) a, ← Real.rpow_mul hn_pos.le, mul_comm (a : ℝ)])
  have hexp : (p : ℝ) * ε + (a : ℝ) * β = 2 * α + (b : ℝ) + (-ε) := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    dsimp [ε]; field_simp [hp1]; ring
  have hm_sq : (1 / 4 : ℝ) * (n : ℝ) ^ (2 * α) ≤ (mSeq α n : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hm_half 2
    have hr : ((1 / 2 : ℝ) * (n : ℝ) ^ α) ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ (2 * α) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le]; ring_nf
    linarith
  calc C * (kSeq β n : ℝ) ^ p * (2 : ℝ) ^ (a * kSeq β n)
      ≤ max C 1 * ((β / (ε * Real.log 2)) ^ p * (n : ℝ) ^ ((p : ℝ) * ε)) *
          (n : ℝ) ^ ((a : ℝ) * β) :=
        mul_le_mul (mul_le_mul (le_max_left C 1) hk_pow (by positivity) (by positivity))
          h2pow (by positivity) (by positivity)
    _ = D * (n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * α + (b : ℝ)) := by
        have hmul : D * ((n : ℝ) ^ ((p : ℝ) * ε) * (n : ℝ) ^ ((a : ℝ) * β)) =
            D * (n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * α + (b : ℝ)) := by
          rw [← Real.rpow_add hn_pos, hexp, Real.rpow_add hn_pos]; ring
        linarith
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ b := by
        rw [Real.rpow_add hn_pos, Real.rpow_natCast, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsmall.le (by positivity)) (by positivity)
    _ ≤ (mSeq α n : ℝ) ^ 2 * (n : ℝ) ^ b := mul_le_mul_of_nonneg_right hm_sq (by positivity)

/-- Algebraic rescaling of $C k^p 2^{a k} \le m^2 n^b$ by $m^2 n^c 2^{-(a+d)k}$. -/
theorem mul_pow_two_pow_inv_le {m n k : ℕ} {C : ℝ} {p a b c d : ℕ}
    (hdom : C * (k : ℝ) ^ p * (2 : ℝ) ^ (a * k) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ b) :
    C * (m : ℝ) ^ 2 * (n : ℝ) ^ c * (k : ℝ) ^ p * ((2 : ℝ) ^ (d * k))⁻¹ ≤
      (m : ℝ) ^ 4 * (n : ℝ) ^ (b + c) * ((2 : ℝ) ^ ((a + d) * k))⁻¹ := by
  have hmul := mul_le_mul_of_nonneg_right hdom
    (by positivity : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ c * ((2 : ℝ) ^ ((a + d) * k))⁻¹)
  have hpow : (2 : ℝ) ^ (a * k) * ((2 : ℝ) ^ ((a + d) * k))⁻¹ = ((2 : ℝ) ^ (d * k))⁻¹ := by
    rw [add_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc C * (m : ℝ) ^ 2 * (n : ℝ) ^ c * (k : ℝ) ^ p * ((2 : ℝ) ^ (d * k))⁻¹
      = (C * (k : ℝ) ^ p * (2 : ℝ) ^ (a * k)) *
          ((m : ℝ) ^ 2 * (n : ℝ) ^ c * ((2 : ℝ) ^ ((a + d) * k))⁻¹) := by rw [← hpow]; ring
    _ ≤ ((m : ℝ) ^ 2 * (n : ℝ) ^ b) *
          ((m : ℝ) ^ 2 * (n : ℝ) ^ c * ((2 : ℝ) ^ ((a + d) * k))⁻¹) := hmul
    _ = (m : ℝ) ^ 4 * (n : ℝ) ^ (b + c) * ((2 : ℝ) ^ ((a + d) * k))⁻¹ := by rw [pow_add]; ring

/-- For any integer $m \ge 2$, $\binom{m}{2} \ge \frac{1}{4} m^2$ in $\mathbb{R}$. -/
theorem quarter_mul_sq_le_choose_two {m : ℕ} (hm : 2 ≤ m) :
    (1 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ (Nat.choose m 2 : ℝ) := by
  have h1 : m ^ 2 ≤ 4 * Nat.choose m 2 := by
    rw [Nat.choose_two_right]
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rw [show 4 * (m * (m - 1) / 2) = 2 * (m * (m - 1)) by omega]
    rcases m with _ | _ | m' <;> [omega; omega; (simp only [Nat.add_sub_cancel]; nlinarith)]
  have hcast : ((m ^ 2 : ℕ) : ℝ) ≤ ((4 * Nat.choose m 2 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at hcast; linarith

end Papers.arxiv_2305_05820
