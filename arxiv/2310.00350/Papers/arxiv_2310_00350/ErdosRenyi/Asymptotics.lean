module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.ErdosRenyi.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Component-Moment Estimates for $G(n, p)$

This module establishes the asymptotic estimates on expected component counts $\mathbb{E}[N_j]$ in
the Erdős–Rényi random graph $G(n, p)$ near the $k$-cluster connectivity threshold
$\Lambda = n p_n = \frac{1}{k}(\log n + (k - 1)\log\log n) + u(n)$ with $u(n) = o(\log\log n)$
(Appendix A of Bobrowski–Skraba, `arXiv:2310.00350v1`).

## Main declarations

- `Papers.arxiv_2310_00350.tendsto_p_zero_of_lambda`: $p_n \to 0$ in the threshold window.
- `Papers.arxiv_2310_00350.tendsto_sum_small_expected_div`:
  $\frac{1}{n}\sum_{j=1}^{k-1} j \mathbb{E}[N_j] \to 0$.
- `Papers.arxiv_2310_00350.tendsto_sum_mid_expected`:
  $\sum_{j=k+1}^{\lfloor n/2 \rfloor} \mathbb{E}[N_j] \to 0$.
- `Papers.arxiv_2310_00350.eventually_expected_k_le` and
  `Papers.arxiv_2310_00350.eventually_le_expected_k`: matching upper and lower bounds
  $c e^{-k u(n)} \le \mathbb{E}[N_k] \le C e^{-k u(n)}$ for constants $0 < c, C$.

## Source correspondence

- `main.tex` Appendix A (lines 600–647): asymptotic upper and lower bounds derived from
  Equation (3) (`eqn:N_j_bound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

section ThresholdAsymptotics

/-! ### Elementary real and asymptotic helpers -/

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_pow_log_mul_rpow_neg_atTop (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) α hα).comp
    tendsto_log_nat_atTop
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm (-α)]

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
    tendsto_log_log_nat_atTop
  refine h0.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hlog
  simp only [Function.comp_apply, Real.rpow_one, neg_mul, one_mul, Real.exp_neg,
    Real.exp_log hlog, div_eq_mul_inv]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
      have h2 : Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd : Tendsto (fun n : ℕ ↦ f a n + ∑ i ∈ s, f i n) atTop (𝓝 0) := by
        simpa using h1.add h2
      exact hadd.congr fun n ↦ (Finset.sum_insert ha).symm

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_sub_two_sq_le_one_sub {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have h1 : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have hmul : (1 : ℝ) ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) := by
    have hpoly : (1 : ℝ) ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by nlinarith [sq_nonneg x]
    exact hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hpos : 0 < Real.exp (-x - 2 * x ^ 2) := Real.exp_pos _
  have hcancel : Real.exp (x + 2 * x ^ 2) * Real.exp (-x - 2 * x ^ 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma choose_le_exp_div_pow {n j : ℕ} (hj : 1 ≤ j) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hexp_term : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ)) (j + 1))
  calc
    (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
    _ = ((n : ℝ) / (j : ℝ)) ^ j * ((j : ℝ) ^ j / (j.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hj_pos.ne']
    _ ≤ ((n : ℝ) / (j : ℝ)) ^ j * (Real.exp 1) ^ j := by
        rw [← Real.exp_nat_mul, mul_one]
        exact mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by rw [← mul_pow]; congr 1; ring

private lemma pow_half_div_factorial_le_choose {n k : ℕ} (h2k : 2 * k ≤ n) :
    ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac_pos]
  have hdesc : n.choose k * k.factorial = n.descFactorial k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hpow : (n + 1 - k) ^ k ≤ n.descFactorial k := Nat.pow_sub_le_descFactorial n k
  have hsubR : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    have hk_le : k ≤ n + 1 := by omega
    rw [Nat.cast_sub hk_le]
    have h2kR : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    push_cast
    linarith
  have hdescR : (((n + 1 - k : ℕ) : ℝ)) ^ k ≤ (n.choose k : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast (hdesc ▸ hpow)
  exact (pow_le_pow_left₀ (by positivity) hsubR k).trans hdescR

private lemma geom_half_sum_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have heq : ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

/-! ### Asymptotic estimates for $\Lambda = \frac{1}{k}(\log n + (k-1)\log\log n) + u(n)$ -/

private lemma tendsto_lambda_div_log {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  have hterm1 :
      Tendsto (fun n : ℕ ↦
        (1 / (k : ℝ)) + (((k : ℝ) - 1) / (k : ℝ)) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          (u n / Real.log (Real.log (n : ℝ))) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        atTop (𝓝 (1 / (k : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (((k : ℝ) - 1) / (k : ℝ)) *
        (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((k : ℝ) - 1) / (k : ℝ))).mul tendsto_log_log_div_log
    have h2 : Tendsto (fun n : ℕ ↦ (u n / Real.log (Real.log (n : ℝ))) *
        (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using hu_o.mul tendsto_log_log_div_log
    simpa using ((tendsto_const_nhds (x := (1 / (k : ℝ)))).add h1).add h2
  refine hterm1.congr' ?_
  filter_upwards [hp, tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hpn hlog hloglog
  rw [hpn]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp [hlog.ne', hloglog.ne', hk0]

/-- In the $k$-cluster threshold window $\Lambda = \frac{1}{k}(\log n + (k-1)\log\log n) + u(n)$
with $u(n) = o(\log\log n)$, the edge probability $p_n \to 0$. -/
theorem tendsto_p_zero_of_lambda {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_mul_rpow_neg_atTop 1 zero_lt_one
  have hprod : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_lambda_div_log hk hu_o hp).mul hlog_div
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_neg_one]
  field_simp [hn_pos.ne', hlog.ne']

private lemma tendsto_lambda_sq_div_n {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hlog2 := tendsto_pow_log_mul_rpow_neg_atTop 2 zero_lt_one
  have hprod : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ^ 2 *
        ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_lambda_div_log hk hu_o hp).pow 2).mul hlog2
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_neg_one]
  field_simp [hn_pos.ne', hlog.ne']

private lemma exp_neg_k_lambda {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hlog : 0 < Real.log (n : ℝ))
    {Λ un : ℝ}
    (hΛ : Λ = (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) +
      un) :
    Real.exp (-(k : ℝ) * Λ) =
      (n : ℝ)⁻¹ * ((Real.log (n : ℝ)) ^ (k - 1))⁻¹ * Real.exp (-(k : ℝ) * un) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp : -(k : ℝ) * Λ =
      -Real.log (n : ℝ) + (-(((k - 1 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ))) +
        -(k : ℝ) * un) := by
    rw [hΛ, Nat.cast_sub hk, Nat.cast_one]
    field_simp [hk0]
    ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log hlog, mul_assoc]

private lemma tendsto_expected_div_n_fixed {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦
      (∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlim_div := tendsto_lambda_div_log hk hu_o hp
  have hα_pos : (0 : ℝ) < 3 / (8 * (k : ℝ)) := by positivity
  have hdom : Tendsto (fun n : ℕ ↦
      ((j : ℝ) ^ (j - 2) * (2 : ℝ) ^ (j - 1)) *
        ((Real.log (n : ℝ)) ^ (j - 1) * (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (j : ℝ) ^ (j - 2) * (2 : ℝ) ^ (j - 1))).mul
      (tendsto_pow_log_mul_rpow_neg_atTop (j - 1) hα_pos)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg n)) ?_ hdom
  have hlow : (3 / (4 * (k : ℝ))) < 1 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
  have hhigh : 1 / (k : ℝ) < 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity)]; linarith
  filter_upwards [eventually_ge_atTop (max 1 (2 * j)),
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hlim_div.eventually (Ioo_mem_nhds hlow hhigh)] with n hn hlog hΛ_ioo
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have h2j : 2 * j ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have h1p0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  set Λ := (n : ℝ) * (p n : ℝ)
  have hΛ_lo : 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) ≤ Λ := by
    have := (lt_div_iff₀ hlog).mp hΛ_ioo.1; linarith
  have hΛ_hi : Λ ≤ 2 * Real.log (n : ℝ) := by
    have := (div_lt_iff₀ hlog).mp hΛ_ioo.2; linarith
  have hΛ_nn : 0 ≤ Λ := mul_nonneg (Nat.cast_nonneg n) hp0
  have hp_eq : (p n : ℝ) = Λ / (n : ℝ) := by dsimp only [Λ]; field_simp [hn_pos.ne']
  have hnj_ge : (n : ℝ) / 2 ≤ ((n - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ n)]
    have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2j
    linarith
  have h1p_exp : (1 - (p n : ℝ)) ^ (j * (n - j)) ≤ (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) := by
    have hstep1 : (1 - (p n : ℝ)) ^ (j * (n - j)) ≤
        Real.exp (-(p n : ℝ) * ((j * (n - j) : ℕ) : ℝ)) := by
      calc (1 - (p n : ℝ)) ^ (j * (n - j))
          ≤ (Real.exp (-(p n : ℝ))) ^ (j * (n - j)) :=
            pow_le_pow_left₀ h1p0 (one_sub_le_exp_neg _) _
        _ = Real.exp (((j * (n - j) : ℕ) : ℝ) * (-(p n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(p n : ℝ) * ((j * (n - j) : ℕ) : ℝ)) := by ring_nf
    refine hstep1.trans ?_
    rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hprod_ge : Λ / 2 ≤ (p n : ℝ) * ((j * (n - j) : ℕ) : ℝ) := by
      push_cast
      rw [hp_eq]
      have h1 : (n : ℝ) / 2 ≤ (j : ℝ) * ((n - j : ℕ) : ℝ) :=
        hnj_ge.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hj1R)
      calc Λ / 2 = Λ / (n : ℝ) * ((n : ℝ) / 2) := by field_simp [hn_pos.ne']
        _ ≤ Λ / (n : ℝ) * ((j : ℝ) * ((n - j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hΛ_nn hn_pos.le)
    have hhalf_eq : 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) / 2 =
        Real.log (n : ℝ) * (3 / (8 * (k : ℝ))) := by ring
    linarith
  have hEq3 := integral_numComponentsOfSize_le n hj (p n)
  rw [div_le_iff₀ hn_pos]
  calc
    ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)
      ≤ (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p n : ℝ) ^ (j - 1) *
          (1 - (p n : ℝ)) ^ (j * (n - j)) := hEq3
    _ ≤ (n : ℝ) ^ j * (j : ℝ) ^ (j - 2) * (Λ / (n : ℝ)) ^ (j - 1) *
          (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) := by
        rw [← hp_eq]
        have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        gcongr
    _ = (j : ℝ) ^ (j - 2) * Λ ^ (j - 1) * (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) * (n : ℝ) := by
        rw [div_pow]
        have hpow_n : (n : ℝ) ^ j = (n : ℝ) ^ (j - 1) * (n : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hj]
        rw [hpow_n]
        field_simp [hn_pos.ne']
    _ ≤ (j : ℝ) ^ (j - 2) * (2 * Real.log (n : ℝ)) ^ (j - 1) *
          (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) * (n : ℝ) := by
        gcongr
    _ = ((j : ℝ) ^ (j - 2) * (2 : ℝ) ^ (j - 1)) *
          ((Real.log (n : ℝ)) ^ (j - 1) * (n : ℝ) ^ (-(3 / (8 * (k : ℝ))))) * (n : ℝ) := by
        rw [mul_pow]; ring

/-- The expected fraction of vertices lying in small connected components of size `1 ≤ j < k`
vanishes in the $k$-cluster threshold window. -/
theorem tendsto_sum_small_expected_div {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) /
        (n : ℝ)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℝ) * ((∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) /
          (n : ℝ))) atTop (𝓝 0) := by
    exact tendsto_finset_sum_zero (Finset.Icc 1 (k - 1)) fun j hj ↦ by
      simpa using (tendsto_const_nhds (x := (j : ℝ))).mul
        (tendsto_expected_div_n_fixed hk (Finset.mem_Icc.mp hj).1 hu_o hp)
  refine hsum.congr fun n ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma tendsto_mid_low_expected_fixed {k j : ℕ} (hk : 1 ≤ k) (hjk : k + 1 ≤ j) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦
      ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) atTop (𝓝 0) := by
  have hj1 : 1 ≤ j := by omega
  have hlim_div := tendsto_lambda_div_log hk hu_o hp
  have hlim_p := tendsto_p_zero_of_lambda hk hu_o hp
  have hα_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hdom : Tendsto (fun n : ℕ ↦
      ((j : ℝ) ^ (j - 2) * Real.exp 1 * (2 : ℝ) ^ (j - 1)) *
        ((Real.log (n : ℝ)) ^ (j - 1) * (n : ℝ) ^ (-(1 / (2 * (k : ℝ)))))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (j : ℝ) ^ (j - 2) * Real.exp 1 * (2 : ℝ) ^ (j - 1))).mul
      (tendsto_pow_log_mul_rpow_neg_atTop (j - 1) hα_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_ hdom
  have hlow : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) < 1 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk_pos]
    nlinarith
  have hhigh : 1 / (k : ℝ) < 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hp_j2 : Tendsto (fun n : ℕ ↦ (j : ℝ) ^ 2 * (p n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (j : ℝ) ^ 2)).mul hlim_p
  filter_upwards [eventually_ge_atTop (max 1 j),
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hlim_div.eventually (Ioo_mem_nhds hlow hhigh),
    hp_j2.eventually (Iic_mem_nhds zero_lt_one)] with n hn hlog hΛ_ioo hpj2
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hjn : j ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have h1p0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  set Λ := (n : ℝ) * (p n : ℝ)
  have hΛ_lo : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) * Real.log (n : ℝ) ≤ Λ := by
    have := (lt_div_iff₀ hlog).mp hΛ_ioo.1; linarith
  have hΛ_hi : Λ ≤ 2 * Real.log (n : ℝ) := by
    have := (div_lt_iff₀ hlog).mp hΛ_ioo.2; linarith
  have hΛ_nn : 0 ≤ Λ := mul_nonneg (Nat.cast_nonneg n) hp0
  have hp_eq : (p n : ℝ) = Λ / (n : ℝ) := by dsimp only [Λ]; field_simp [hn_pos.ne']
  have hjΛ_lo : (1 + 1 / (2 * (k : ℝ))) * Real.log (n : ℝ) ≤ (j : ℝ) * Λ := by
    have hjkR : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
    calc
      (1 + 1 / (2 * (k : ℝ))) * Real.log (n : ℝ)
        = ((k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) *
            Real.log (n : ℝ)) := by field_simp [hk0, hkp1]
      _ ≤ (j : ℝ) * Λ := mul_le_mul hjkR hΛ_lo (by positivity) (Nat.cast_nonneg j)
  have h1p_exp : (1 - (p n : ℝ)) ^ (j * (n - j)) ≤
      Real.exp 1 * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / (2 * (k : ℝ))))) := by
    have hstep1 : (1 - (p n : ℝ)) ^ (j * (n - j)) ≤
        Real.exp (-(j : ℝ) * Λ + (j : ℝ) ^ 2 * (p n : ℝ)) := by
      calc (1 - (p n : ℝ)) ^ (j * (n - j))
          ≤ (Real.exp (-(p n : ℝ))) ^ (j * (n - j)) :=
            pow_le_pow_left₀ h1p0 (one_sub_le_exp_neg _) _
        _ = Real.exp (((j * (n - j) : ℕ) : ℝ) * (-(p n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(j : ℝ) * Λ + (j : ℝ) ^ 2 * (p n : ℝ)) := by
            congr 1; push_cast [Nat.cast_sub hjn]; dsimp only [Λ]; ring
    refine hstep1.trans ?_
    have hexp_inv : (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hn_pos]
    have hexp_n : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / (2 * (k : ℝ)))) =
        Real.exp (-(1 + 1 / (2 * (k : ℝ))) * Real.log (n : ℝ)) := by
      rw [hexp_inv, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
      congr 1; ring
    rw [hexp_n, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hEq3 := integral_numComponentsOfSize_le n hj1 (p n)
  calc
    ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)
      ≤ (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p n : ℝ) ^ (j - 1) *
          (1 - (p n : ℝ)) ^ (j * (n - j)) := hEq3
    _ ≤ (n : ℝ) ^ j * (j : ℝ) ^ (j - 2) * (Λ / (n : ℝ)) ^ (j - 1) *
          (Real.exp 1 * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / (2 * (k : ℝ)))))) := by
        rw [← hp_eq]
        have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        gcongr
    _ = (j : ℝ) ^ (j - 2) * Real.exp 1 * Λ ^ (j - 1) * (n : ℝ) ^ (-(1 / (2 * (k : ℝ)))) := by
        rw [div_pow]
        have hpow_n : (n : ℝ) ^ j = (n : ℝ) ^ (j - 1) * (n : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hj1]
        rw [hpow_n]
        field_simp [hn_pos.ne']
    _ ≤ (j : ℝ) ^ (j - 2) * Real.exp 1 * (2 * Real.log (n : ℝ)) ^ (j - 1) *
          (n : ℝ) ^ (-(1 / (2 * (k : ℝ)))) := by gcongr
    _ = ((j : ℝ) ^ (j - 2) * Real.exp 1 * (2 : ℝ) ^ (j - 1)) *
          ((Real.log (n : ℝ)) ^ (j - 1) * (n : ℝ) ^ (-(1 / (2 * (k : ℝ))))) := by
        rw [mul_pow]; ring

private lemma tendsto_mid_high_expected {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.Icc (4 * k) (n / 2),
        ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) atTop (𝓝 0) := by
  have hlim_div := tendsto_lambda_div_log hk hu_o hp
  have hdom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_ hdom
  have hlow : (3 / (4 * (k : ℝ))) < 1 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
  have hhigh : 1 / (k : ℝ) < 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hbase_small : Tendsto (fun n : ℕ ↦
      2 * Real.exp 1 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / (24 * (k : ℝ))))) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x := 2 * Real.exp 1)).mul
      (tendsto_pow_log_mul_rpow_neg_atTop 1 (by positivity : (0 : ℝ) < 1 / (24 * (k : ℝ))))
  have hnr_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (3 * (k : ℝ))))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (3 * (k : ℝ)))).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (4 * (k : ℝ))),
    hlim_div.eventually (Ioo_mem_nhds hlow hhigh),
    hbase_small.eventually (Iic_mem_nhds zero_lt_one),
    hnr_half.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn1 hlog_big hΛ_ioo hbase1 hhalf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlog_big
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have h1p0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  set Λ := (n : ℝ) * (p n : ℝ)
  have hΛ_lo : 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) ≤ Λ := by
    have := (lt_div_iff₀ hlog).mp hΛ_ioo.1; linarith
  have hΛ_hi : Λ ≤ 2 * Real.log (n : ℝ) := by
    have := (div_lt_iff₀ hlog).mp hΛ_ioo.2; linarith
  have hΛ_ge1 : 1 ≤ Λ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h3 : (3 : ℝ) ≤ 3 / (4 * (k : ℝ)) * (4 * (k : ℝ)) := by field_simp [hk_pos.ne']; linarith
    have h4 : 3 / (4 * (k : ℝ)) * (4 * (k : ℝ)) ≤ 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_big (by positivity)
    linarith
  have hp_eq : (p n : ℝ) = Λ / (n : ℝ) := by dsimp only [Λ]; field_simp [hn_pos.ne']
  set r := Real.exp 1 * Λ * Real.exp (-Λ / 2)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ (n : ℝ) ^ (-(1 / (3 * (k : ℝ)))) := by
    have hexp_le : Real.exp (-Λ / 2) ≤ (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
      have hhalf_eq : 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) / 2 =
          Real.log (n : ℝ) * (3 / (8 * (k : ℝ))) := by ring
      linarith
    have hsplit_exp : (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) =
        (n : ℝ) ^ (-(1 / (24 * (k : ℝ)))) * (n : ℝ) ^ (-(1 / (3 * (k : ℝ)))) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk0]; ring
    calc r = Real.exp 1 * Λ * Real.exp (-Λ / 2) := rfl
      _ ≤ Real.exp 1 * (2 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(3 / (8 * (k : ℝ)))) := by gcongr
      _ = (2 * Real.exp 1 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / (24 * (k : ℝ))))) *
            (n : ℝ) ^ (-(1 / (3 * (k : ℝ)))) := by rw [hsplit_exp]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(1 / (3 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_right hbase1 (by positivity)
      _ = (n : ℝ) ^ (-(1 / (3 * (k : ℝ)))) := one_mul _
  have hterm : ∀ j ∈ Finset.Icc (4 * k) (n / 2),
      ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n) ≤
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 4 * k) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj4k, hjn2⟩
    have hj1 : 1 ≤ j := by omega
    have hj2 : 2 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hnj_ge : (n : ℝ) / 2 ≤ ((n - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ n)]
      have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
      linarith
    have h1p_exp : (1 - (p n : ℝ)) ^ (j * (n - j)) ≤ (Real.exp (-Λ / 2)) ^ j := by
      calc (1 - (p n : ℝ)) ^ (j * (n - j))
          ≤ (Real.exp (-(p n : ℝ))) ^ (j * (n - j)) :=
            pow_le_pow_left₀ h1p0 (one_sub_le_exp_neg _) _
        _ = Real.exp (((j * (n - j) : ℕ) : ℝ) * (-(p n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((j : ℝ) * (-Λ / 2)) := by
            rw [Real.exp_le_exp]
            push_cast
            rw [hp_eq]
            have hstep : (j : ℝ) * (Λ / 2) ≤ (j : ℝ) * ((n - j : ℕ) : ℝ) * (Λ / (n : ℝ)) := by
              have h1 : (n : ℝ) / 2 * (Λ / (n : ℝ)) = Λ / 2 := by field_simp [hn_pos.ne']
              rw [← h1, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hnj_ge (by positivity)) (Nat.cast_nonneg j)
            linarith
        _ = (Real.exp (-Λ / 2)) ^ j := Real.exp_nat_mul _ _
    have hEq3 := integral_numComponentsOfSize_le n hj1 (p n)
    have hch := choose_le_exp_div_pow (n := n) hj1
    have hpow_j : (j : ℝ) ^ j = (j : ℝ) ^ (j - 2) * (j : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hj2]
    have hpow_n : (n : ℝ) ^ j = (n : ℝ) ^ (j - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hj1]
    have hpow_Λ : Λ ^ j = Λ ^ (j - 1) * Λ := by
      rw [← pow_succ, Nat.sub_add_cancel hj1]
    have hmul_eq :
        (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j * (j : ℝ) ^ (j - 2) * (Λ / (n : ℝ)) ^ (j - 1) *
            (Real.exp (-Λ / 2)) ^ j =
          ((n : ℝ) / ((j : ℝ) ^ 2 * Λ)) * r ^ j := by
      dsimp only [r]
      rw [div_pow (Real.exp 1 * (n : ℝ)) (j : ℝ), div_pow Λ (n : ℝ),
        mul_pow (Real.exp 1) (n : ℝ), mul_pow (Real.exp 1 * Λ) (Real.exp (-Λ / 2)),
        mul_pow (Real.exp 1) Λ, hpow_j, hpow_n, hpow_Λ]
      field_simp [hj_pos.ne', hn_pos.ne', (by linarith : Λ ≠ 0)]
    have hcoeff : (n : ℝ) / ((j : ℝ) ^ 2 * Λ) ≤ (n : ℝ) := by
      have hden : (1 : ℝ) ≤ (j : ℝ) ^ 2 * Λ := by
        have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        nlinarith
      exact div_le_self hn_pos.le hden
    have hr_pow : r ^ j ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 4 * k) := by
      have h4k_pow : ((n : ℝ) ^ (-(1 / (3 * (k : ℝ))))) ^ (4 * k) = (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1
        push_cast
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]
      have hr_split : r ^ j = r ^ (4 * k) * r ^ (j - 4 * k) := by
        rw [← pow_add, Nat.add_sub_of_le hj4k]
      calc r ^ j = r ^ (4 * k) * r ^ (j - 4 * k) := hr_split
        _ ≤ ((n : ℝ) ^ (-(1 / (3 * (k : ℝ))))) ^ (4 * k) * (1 / 2 : ℝ) ^ (j - 4 * k) :=
            mul_le_mul (pow_le_pow_left₀ hr_nn hr_le _)
              (pow_le_pow_left₀ hr_nn (hr_le.trans hhalf) _) (by positivity) (by positivity)
        _ = (n : ℝ) ^ (-(4 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 4 * k) := by rw [h4k_pow]
    have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hn_pos]
      congr 1; norm_num
    calc
      ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)
        ≤ (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) * (p n : ℝ) ^ (j - 1) *
            (1 - (p n : ℝ)) ^ (j * (n - j)) := hEq3
      _ ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j * (j : ℝ) ^ (j - 2) * (Λ / (n : ℝ)) ^ (j - 1) *
            (Real.exp (-Λ / 2)) ^ j := by rw [← hp_eq]; gcongr
      _ = ((n : ℝ) / ((j : ℝ) ^ 2 * Λ)) * r ^ j := hmul_eq
      _ ≤ (n : ℝ) * r ^ j := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (-(4 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 4 * k)) :=
          mul_le_mul_of_nonneg_left hr_pow hn_pos.le
      _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 4 * k) := by rw [← mul_assoc, hn_rpow]
  calc
    ∑ j ∈ Finset.Icc (4 * k) (n / 2),
        ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)
      ≤ ∑ j ∈ Finset.Icc (4 * k) (n / 2),
          (n : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 4 * k) := Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) *
          ∑ j ∈ Finset.Icc (4 * k) (n / 2), (1 / 2 : ℝ) ^ (j - 4 * k) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) *
          ∑ i ∈ Finset.range (n / 2 + 1), (1 / 2 : ℝ) ^ i := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_le :
            ∑ j ∈ Finset.Icc (4 * k) (n / 2), (1 / 2 : ℝ) ^ (j - 4 * k) =
              ∑ i ∈ Finset.range (n / 2 + 1 - 4 * k), (1 / 2 : ℝ) ^ i :=
          Finset.sum_nbij' (· - 4 * k) (· + 4 * k)
            (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
            (fun i _ ↦ by omega)
            (fun _ _ ↦ rfl)
        rw [hsum_le]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le _ _)) fun _ _ _ ↦ by positivity
    _ ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (geom_half_sum_le_two _) (by positivity)
    _ = 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by ring

/-- The expected total number of medium-sized connected components of size `k < j ≤ n / 2`
vanishes in the $k$-cluster threshold window. -/
theorem tendsto_sum_mid_expected {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.Icc (k + 1) (n / 2),
        ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) atTop (𝓝 0) := by
  have hlow : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.Ico (k + 1) (4 * k),
        ∫ G, (numComponentsOfSize G j : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.Ico (k + 1) (4 * k)) fun j hj ↦
      tendsto_mid_low_expected_fixed hk (Finset.mem_Ico.mp hj).1 hu_o hp
  have hhigh := tendsto_mid_high_expected hk hu_o hp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
    (by simpa using hlow.add hhigh)
  filter_upwards [eventually_ge_atTop (8 * k)] with n hn
  have hsub : Finset.Icc (k + 1) (n / 2) =
      Finset.Ico (k + 1) (4 * k) ∪ Finset.Icc (4 * k) (n / 2) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico (k + 1) (4 * k)) (Finset.Icc (4 * k) (n / 2)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_Ico.mp hj1; have := Finset.mem_Icc.mp hj2; omega
  rw [hsub, Finset.sum_union hdisj]

/-- Asymptotic upper bound $\mathbb{E}[N_k] \le C e^{-k u(n)}$ in the $k$-cluster threshold
window. -/
theorem eventually_expected_k_le {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n) ≤
        C * Real.exp (-(k : ℝ) * u n) := by
  refine ⟨(k : ℝ) ^ (k - 2) * Real.exp 1 * (2 : ℝ) ^ (k - 1), by positivity, ?_⟩
  have hlim_div := tendsto_lambda_div_log hk hu_o hp
  have hlim_p := tendsto_p_zero_of_lambda hk hu_o hp
  have hhigh : 1 / (k : ℝ) < 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hp_k2 : Tendsto (fun n : ℕ ↦ (k : ℝ) ^ 2 * (p n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ) ^ 2)).mul hlim_p
  filter_upwards [hp, eventually_ge_atTop (max 1 k),
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hlim_div.eventually (Iio_mem_nhds hhigh),
    hp_k2.eventually (Iic_mem_nhds zero_lt_one)] with n hpn hn hlog hΛ_lt hpk2
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hkn : k ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have h1p0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  set Λ := (n : ℝ) * (p n : ℝ)
  have hΛ_hi : Λ ≤ 2 * Real.log (n : ℝ) := by
    have := (div_lt_iff₀ hlog).mp hΛ_lt; linarith
  have hΛ_nn : 0 ≤ Λ := mul_nonneg (Nat.cast_nonneg n) hp0
  have hp_eq : (p n : ℝ) = Λ / (n : ℝ) := by dsimp only [Λ]; field_simp [hn_pos.ne']
  have h1p_exp : (1 - (p n : ℝ)) ^ (k * (n - k)) ≤
      Real.exp 1 * ((n : ℝ)⁻¹ * ((Real.log (n : ℝ)) ^ (k - 1))⁻¹ *
        Real.exp (-(k : ℝ) * u n)) := by
    have hstep1 : (1 - (p n : ℝ)) ^ (k * (n - k)) ≤
        Real.exp (-(k : ℝ) * Λ + (k : ℝ) ^ 2 * (p n : ℝ)) := by
      calc (1 - (p n : ℝ)) ^ (k * (n - k))
          ≤ (Real.exp (-(p n : ℝ))) ^ (k * (n - k)) :=
            pow_le_pow_left₀ h1p0 (one_sub_le_exp_neg _) _
        _ = Real.exp (((k * (n - k) : ℕ) : ℝ) * (-(p n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(k : ℝ) * Λ + (k : ℝ) ^ 2 * (p n : ℝ)) := by
            congr 1; push_cast [Nat.cast_sub hkn]; dsimp only [Λ]; ring
    refine hstep1.trans ?_
    rw [Real.exp_add, exp_neg_k_lambda hk hn1 hlog hpn, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpk2) (by positivity)
  have hEq3 := integral_numComponentsOfSize_le n hk (p n)
  calc
    ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)
      ≤ (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (p n : ℝ) ^ (k - 1) *
          (1 - (p n : ℝ)) ^ (k * (n - k)) := hEq3
    _ ≤ (n : ℝ) ^ k * (k : ℝ) ^ (k - 2) * (Λ / (n : ℝ)) ^ (k - 1) *
          (Real.exp 1 * ((n : ℝ)⁻¹ * ((Real.log (n : ℝ)) ^ (k - 1))⁻¹ *
            Real.exp (-(k : ℝ) * u n))) := by
        rw [← hp_eq]
        have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
        gcongr
    _ ≤ (n : ℝ) ^ k * (k : ℝ) ^ (k - 2) * (2 * Real.log (n : ℝ) / (n : ℝ)) ^ (k - 1) *
          (Real.exp 1 * ((n : ℝ)⁻¹ * ((Real.log (n : ℝ)) ^ (k - 1))⁻¹ *
            Real.exp (-(k : ℝ) * u n))) := by gcongr
    _ = ((k : ℝ) ^ (k - 2) * Real.exp 1 * (2 : ℝ) ^ (k - 1)) * Real.exp (-(k : ℝ) * u n) := by
        rw [div_pow, mul_pow]
        have hpow_n : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hpow_n]
        field_simp [hn_pos.ne', hlog.ne']

/-- Asymptotic lower bound $c e^{-k u(n)} \le \mathbb{E}[N_k]$ in the $k$-cluster threshold
window. -/
theorem eventually_le_expected_k {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (-(k : ℝ) * u n) ≤
        ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n) := by
  let c : ℝ :=
    ((2 : ℝ) ^ k * (k.factorial : ℝ))⁻¹ * (k : ℝ) ^ (k - 2) *
      (3 / (4 * (k : ℝ))) ^ (k - 1) * Real.exp (-1)
  have hc_pos : 0 < c := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  refine ⟨c, hc_pos, ?_⟩
  have hlim_div := tendsto_lambda_div_log hk hu_o hp
  have hlim_p := tendsto_p_zero_of_lambda hk hu_o hp
  have hlim_sq := tendsto_lambda_sq_div_n hk hu_o hp
  have hlow : 3 / (4 * (k : ℝ)) < 1 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
  have h2k_sq : Tendsto (fun n : ℕ ↦ 2 * (k : ℝ) * (((n : ℝ) * (p n : ℝ)) ^ 2 / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * (k : ℝ))).mul hlim_sq
  filter_upwards [hp, eventually_ge_atTop (max 1 (2 * k)),
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hlim_div.eventually (Ioi_mem_nhds hlow),
    hlim_p.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h2k_sq.eventually (Iic_mem_nhds zero_lt_one)] with n hpn hn hlog hΛ_gt hp_half hsq1
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have h2k : 2 * k ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have hch0 : 0 ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
  set Λ := (n : ℝ) * (p n : ℝ)
  have hΛ_lo : 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) ≤ Λ := by
    have := (lt_div_iff₀ hlog).mp hΛ_gt; linarith
  have hp_eq : (p n : ℝ) = Λ / (n : ℝ) := by dsimp only [Λ]; field_simp [hn_pos.ne']
  have h34_le_p : 3 / (4 * (k : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ) := by
    rw [hp_eq]; gcongr
  have hexp_le : k.choose 2 - (k - 1) + k * (n - k) ≤ k * n := by
    have hch2 : k.choose 2 ≤ k * k := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    have hkn_mul : k * (n - k) + k * k = k * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : k ≤ n)]
    omega
  have h1p_lo :
      Real.exp (-1) * ((n : ℝ)⁻¹ * ((Real.log (n : ℝ)) ^ (k - 1))⁻¹ *
        Real.exp (-(k : ℝ) * u n)) ≤
      (1 - (p n : ℝ)) ^ (k.choose 2 - (k - 1) + k * (n - k)) := by
    have hpow_mono : (1 - (p n : ℝ)) ^ (k * n) ≤
        (1 - (p n : ℝ)) ^ (k.choose 2 - (k - 1) + k * (n - k)) :=
      pow_le_pow_of_le_one (sub_nonneg.mpr (p n).2.2) (by linarith) hexp_le
    refine le_trans ?_ hpow_mono
    have hstep1 : (Real.exp (-(p n : ℝ) - 2 * (p n : ℝ) ^ 2)) ^ (k * n) ≤
        (1 - (p n : ℝ)) ^ (k * n) :=
      pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_two_sq_le_one_sub hp_half) _
    refine le_trans ?_ hstep1
    rw [← Real.exp_nat_mul]
    have hident : ((k * n : ℕ) : ℝ) * (-(p n : ℝ) - 2 * (p n : ℝ) ^ 2) =
        -(k : ℝ) * Λ + -(2 * (k : ℝ) * (Λ ^ 2 / (n : ℝ))) := by
      push_cast; rw [hp_eq]; field_simp [hn_pos.ne']; ring
    rw [hident, Real.exp_add, exp_neg_k_lambda hk hn1 hlog hpn, mul_comm (Real.exp (-1))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hLow := le_integral_numComponentsOfSize n hk (p n)
  have hch_lo := pow_half_div_factorial_le_choose h2k
  calc
    c * Real.exp (-(k : ℝ) * u n)
      = (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) * (k : ℝ) ^ (k - 2) *
          ((3 / (4 * (k : ℝ)) * Real.log (n : ℝ)) / (n : ℝ)) ^ (k - 1) *
          (Real.exp (-1) * ((n : ℝ)⁻¹ * ((Real.log (n : ℝ)) ^ (k - 1))⁻¹ *
            Real.exp (-(k : ℝ) * u n))) := by
        dsimp only [c]
        rw [div_pow (n : ℝ) 2, div_pow _ (n : ℝ),
          mul_pow (3 / (4 * (k : ℝ))) (Real.log (n : ℝ))]
        have hpow_n : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        rw [hpow_n]
        field_simp [hn_pos.ne', hlog.ne', hfac]
    _ ≤ (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (p n : ℝ) ^ (k - 1) *
          (1 - (p n : ℝ)) ^ (k.choose 2 - (k - 1) + k * (n - k)) := by
        gcongr
    _ ≤ ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n) := hLow

end ThresholdAsymptotics

end Papers.arxiv_2310_00350
