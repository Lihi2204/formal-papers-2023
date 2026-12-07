module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Topology.UnitInterval

import Papers.arxiv_2309_03986.Basic

/-!
# Tail Concentration Bounds for `NoisyMax` Events $\mathcal{A}$ and $\mathcal{B}$

This module formalizes Appendix B (Lemma 4.5
and Lemma 4.6) from Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao,
and Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"*
(`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **Lemma 4.5**:
  - `noisyMaxEventACutoff`, `noisyMax_eventA_compl_prob_le`,
    `noisyMax_eventA_compl_prob_le_exp_neg_rpow`.
- **Lemma 4.6**:
  - `noisyMaxEventBCutoff`, `noisyMax_eventB_top_unsampled_prob_le`,
    `noisyMax_eventB_binom_tail_multiplicative`, `noisyMax_eventB_binom_tail_kl`,
    `noisyMax_eventB_binom_tail_sub_one_kl`, `noisyMax_eventB_compl_cond_prob_le`,
    `noisyMax_eventB_compl_cond_prob_sub_one_le`,
    `noisyMax_eventB_compl_cond_prob_le_two_mul_exp_neg_rpow`.

## Source correspondence

- `journal_paper.tex`:
  - Section 4.2.2 (lines 644–686).
  - Appendix B (lines 783–823).

## Proof Notes

- **Appendix B, Proof of Lemma 4.6, Step $(c)$ (line 809)**:
  The inequality $\mathbb{P}(\mathrm{Binom}(n, \delta) \ge \delta n + n^{3/4}) \le
  \exp(-\sqrt{n}/3)$ holds for all $\delta \in (0, 1 - n^{-1/4}]$ via the additive KL Chernoff
  bound ($\epsilon = n^{-1/4}$) and binary Pinsker's inequality
  ($2\epsilon^2 \le D_{\mathsf{KL}}(\delta + \epsilon \| \delta)$, giving
  $\exp(-2\sqrt{n}) \le \exp(-\sqrt{n}/3)$ in `noisyMax_eventB_binom_tail_kl`, and with
  $\epsilon = n^{-1/4} - n^{-1}$ for $n \ge 3$ in `noisyMax_eventB_binom_tail_sub_one_kl`); the
  multiplicative Chernoff bound when $\delta \ge n^{-1/4}$ is also recorded in
  `noisyMax_eventB_binom_tail_multiplicative`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Appendix B: Helper Lemmas 4.5 and 4.6 for Theorem 2.4 -/

/-- Cutoff threshold $\frac{n}{\log n} + n^{3/4}$ defining event
$\mathcal{A} = \{|\mathcal{S}| \le \frac{n}{\log n} + n^{3/4}\}$ in Line 644 of Section 4.2.2 and
Lemma 4.5. -/
noncomputable def noisyMaxEventACutoff (n : ℕ) : ℝ :=
  (n : ℝ) / Real.log n + (n : ℝ) ^ (3 / 4 : ℝ)

/-- Definitional unfolding of `noisyMaxEventACutoff`. -/
theorem noisyMaxEventACutoff_def (n : ℕ) :
    noisyMaxEventACutoff n = (n : ℝ) / Real.log n + (n : ℝ) ^ (3 / 4 : ℝ) := by
  unfold noisyMaxEventACutoff; rfl

/-- Cutoff threshold $\sqrt{n} + \delta n + n^{3/4}$ defining event
$\mathcal{B} = \{|\mathcal{T}| \le \sqrt{n} + \delta n + n^{3/4}\}$ in Line 645 of Section 4.2.2
and Lemma 4.6. -/
noncomputable def noisyMaxEventBCutoff (n : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt n + δ * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ)

/-- Definitional unfolding of `noisyMaxEventBCutoff`. -/
theorem noisyMaxEventBCutoff_def (n : ℕ) (δ : ℝ) :
    noisyMaxEventBCutoff n δ = Real.sqrt n + δ * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) := by
  unfold noisyMaxEventBCutoff; rfl

private lemma rpow_one_fourth_mul_three_fourths {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]; norm_num

private lemma self_mul_rpow_neg_one_fourth {x : ℝ} (hx : 0 < x) :
    x * x ^ (-1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
  rw [show (3 / 4 : ℝ) = 1 + (-1 / 4) by norm_num, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_neg_half_mul_self {x : ℝ} (hx : 0 < x) :
    x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]

private lemma self_mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x * x ^ (-1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
  rw [mul_comm, rpow_neg_half_mul_self hx]

private lemma rpow_three_fourths_div_self {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 4 : ℝ) / x = x ^ (-1 / 4 : ℝ) := by
  rw [show (-1 / 4 : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one]

private lemma rpow_half_div_self {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) / x = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one]

private lemma rpow_one_fourth_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_neg_one_fourth_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) = x ^ (-1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- **Lemma 4.5 (Appendix B lines 786–793)**:
for $n \in \mathbb{N}$ with $1 \le \log n \le n^{1/4}$ and sampling parameter
$q = 1 / \log n \in (0, 1]$, the probability of the complement event
$\mathcal{A}^c = \{\mathrm{Binom}(n, 1/\log n) > \frac{n}{\log n} + n^{3/4}\}$ satisfies
$$\mathbb{P}\left(\mathrm{Binom}\left(n, \frac{1}{\log n}\right) >
    \frac{n}{\log n} + n^{3/4}\right)
  \le \mathbb{P}\left(\mathrm{Binom}\left(n, \frac{1}{\log n}\right) \ge
    \frac{n}{\log n} + n^{3/4}\right)
  \le \exp\left(-\frac{n^{1/2}\log n}{3}\right).$$ -/
theorem noisyMax_eventA_compl_prob_le {n : ℕ} {q : unitInterval}
    (hlog1 : 1 ≤ Real.log n) (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hq : (q : ℝ) = 1 / Real.log n) :
    Bin(n, q).real {k : ℕ | noisyMaxEventACutoff n < (k : ℝ)} ≤
      Bin(n, q).real {k : ℕ | noisyMaxEventACutoff n ≤ (k : ℝ)} ∧
    Bin(n, q).real {k : ℕ | noisyMaxEventACutoff n ≤ (k : ℝ)} ≤
      Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)) := by
  refine ⟨measureReal_mono fun k (hk : noisyMaxEventACutoff n < (k : ℝ)) ↦ hk.le, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp only [Nat.cast_zero, Real.log_zero] at hlog1; linarith
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog1
  have hrpow14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  set δ_rel : ℝ := Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)
  have hδ0 : 0 ≤ δ_rel := div_nonneg hlog_pos.le hrpow14_pos.le
  have hδ1 : δ_rel ≤ 1 := (div_le_one hrpow14_pos).mpr hlog_le
  have hchern := chernoff_binom_multiplicative n q hδ0 hδ1
  have h14_34 := rpow_one_fourth_mul_three_fourths hn_pos.le
  have hcutoff_eq : (1 + δ_rel) * ((n : ℝ) * (q : ℝ)) = noisyMaxEventACutoff n := by
    unfold noisyMaxEventACutoff; dsimp only [δ_rel]
    rw [hq]
    have hstep1 :
        (1 + Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) * ((n : ℝ) * (1 / Real.log n)) =
          (n : ℝ) / Real.log n + (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
      field_simp [hlog_pos.ne', hrpow14_pos.ne']
    have hstep2 : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_eq_iff hrpow14_pos.ne', mul_comm, h14_34]
    linarith
  have hsq14 := rpow_one_fourth_sq hn_pos.le
  have h12_12 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hexp_eq :
      -(δ_rel ^ 2 * (n : ℝ) * (q : ℝ) / 3) = -((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3) := by
    dsimp only [δ_rel]
    rw [div_pow, hsq14, hq]
    have hrpow12_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hnum : (Real.log n) ^ 2 * (n : ℝ) =
        ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) := by
      calc (Real.log n) ^ 2 * (n : ℝ)
        _ = (Real.log n) ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [h12_12]
        _ = ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) := by
            ring
    calc -(((Real.log n) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) * (1 / Real.log n) / 3)
      _ = -(((Real.log n) ^ 2 * (n : ℝ)) / (3 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log n)) := by ring
      _ = -((((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n)) /
            (3 * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n))) := by rw [hnum]; ring
      _ = -((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3) := by
          field_simp [hlog_pos.ne', hrpow12_pos.ne']
  rwa [hcutoff_eq, hexp_eq] at hchern

/-- Corollary of Lemma 4.5 (Appendix B line 792): whenever
$3 \le \log n \le n^{1/4}$ and $c_1 \le 1/2$,
$\mathbb{P}(\mathcal{A}^c) \le \exp(-(n : \mathbb{R})^{c_1})$. -/
theorem noisyMax_eventA_compl_prob_le_exp_neg_rpow {n : ℕ} {q : unitInterval} {c₁ : ℝ}
    (hlog3 : 3 ≤ Real.log n) (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hq : (q : ℝ) = 1 / Real.log n) (hc₁ : c₁ ≤ 1 / 2) :
    Bin(n, q).real {k : ℕ | noisyMaxEventACutoff n ≤ (k : ℝ)} ≤
      Real.exp (-(n : ℝ) ^ c₁) := by
  have hlog1 : 1 ≤ Real.log n := by linarith
  have hA := (noisyMax_eventA_compl_prob_le hlog1 hlog_le hq).right
  refine hA.trans (Real.exp_le_exp.mpr ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    have hn0 : n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hlt)
    subst hn0; simp only [Nat.cast_zero, Real.log_zero] at hlog3; linarith
  have hrpow_le : (n : ℝ) ^ c₁ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hc₁
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hn1) _
  have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
  linarith

/-- **Lemma 4.6, Step 1 (Appendix B lines 803–805)**:
for $1 \le \log n$, the probability $(1 - \frac{1}{\log n})^{\sqrt{n}}$ that the top $\sqrt{n}$
elements are unsampled into $\mathcal{S}$ satisfies
$$\left(1 - \frac{1}{\log n}\right)^{\lceil \sqrt{n} \rceil}
  \le \left(1 - \frac{1}{\log n}\right)^{\sqrt{n}}
  \le \exp\left(-\frac{\sqrt{n}}{\log n}\right).$$ -/
theorem noisyMax_eventB_top_unsampled_prob_le {n : ℕ} (hlog1 : 1 ≤ Real.log n) :
    (1 - 1 / Real.log n) ^ ⌈Real.sqrt n⌉₊ ≤ (1 - 1 / Real.log n) ^ Real.sqrt n ∧
    (1 - 1 / Real.log n) ^ Real.sqrt n ≤ Real.exp (-Real.sqrt n / Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp only [Nat.cast_zero, Real.log_zero] at hlog1; linarith
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog1
  have hbase_nn : 0 ≤ 1 - 1 / Real.log n := sub_nonneg.mpr ((div_le_one hlog_pos).mpr hlog1)
  have hbase_le1 : 1 - 1 / Real.log n ≤ 1 := sub_le_self 1 (div_nonneg zero_le_one hlog_pos.le)
  have h1 : (1 - 1 / Real.log n) ^ ⌈Real.sqrt n⌉₊ ≤ (1 - 1 / Real.log n) ^ Real.sqrt n := by
    rcases hbase_nn.eq_or_lt with h0 | hbase_pos
    · rw [← h0, zero_pow (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne',
        Real.zero_rpow (Real.sqrt_pos.mpr hn_pos).ne']
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 (Nat.le_ceil _)
  have h2 : (1 - 1 / Real.log n) ^ Real.sqrt n ≤ Real.exp (-Real.sqrt n / Real.log n) := by
    have hexp1 : 1 - 1 / Real.log n ≤ Real.exp (-(1 / Real.log n)) := by
      have h := Real.add_one_le_exp (-(1 / Real.log n)); linarith
    calc (1 - 1 / Real.log n) ^ Real.sqrt n
      _ ≤ (Real.exp (-(1 / Real.log n))) ^ Real.sqrt n :=
          Real.rpow_le_rpow hbase_nn hexp1 (Real.sqrt_nonneg _)
      _ = Real.exp (-Real.sqrt n / Real.log n) := by
          rw [← Real.exp_mul]; congr 1; ring
  exact ⟨h1, h2⟩

/-- **Lemma 4.6, Step 2a (Multiplicative Chernoff Bound for $\mathrm{Binom}(n, \delta)$,
Appendix B lines 808–809)**:
for $n \ge 1$ and $\delta \in [n^{-1/4}, 1]$ in `unitInterval`, applying Lemma A.4 Clause 1 with
relative deviation $\tilde{\delta} = n^{-1/4}/\delta \in [0, 1]$ yields
$$\mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge \delta n + n^{3/4}\right)
  \le \exp\left(-\frac{\sqrt{n}}{3\delta}\right)
  \le \exp\left(-\frac{\sqrt{n}}{3}\right).$$ -/
theorem noisyMax_eventB_binom_tail_multiplicative {n : ℕ} (hn : 1 ≤ n) (δ : unitInterval)
    (hδ_ge : (n : ℝ) ^ (-1 / 4 : ℝ) ≤ (δ : ℝ)) :
    Bin(n, δ).real {k : ℕ | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-(Real.sqrt n / (3 * (δ : ℝ)))) ∧
    Real.exp (-(Real.sqrt n / (3 * (δ : ℝ)))) ≤
      Real.exp (-Real.sqrt n / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_pos : 0 < (n : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hδ_pos : 0 < (δ : ℝ) := hrpow_pos.trans_le hδ_ge
  have hδ_le1 : (δ : ℝ) ≤ 1 := unitInterval.le_one δ
  set δ_tilde : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ) / (δ : ℝ)
  have hδt0 : 0 ≤ δ_tilde := div_nonneg hrpow_pos.le hδ_pos.le
  have hδt1 : δ_tilde ≤ 1 := (div_le_one hδ_pos).mpr hδ_ge
  have hchern := chernoff_binom_multiplicative n δ hδt0 hδt1
  have hcutoff :
      (1 + δ_tilde) * ((n : ℝ) * (δ : ℝ)) =
        (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [δ_tilde]
    have hmul :
        (1 + (n : ℝ) ^ (-1 / 4 : ℝ) / (δ : ℝ)) * ((n : ℝ) * (δ : ℝ)) =
          (δ : ℝ) * (n : ℝ) + (n : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
      field_simp [hδ_pos.ne']
    rw [hmul, self_mul_rpow_neg_one_fourth hn_pos]
  have hexp_eq :
      -(δ_tilde ^ 2 * (n : ℝ) * (δ : ℝ) / 3) = -(Real.sqrt n / (3 * (δ : ℝ))) := by
    dsimp only [δ_tilde]
    rw [div_pow, rpow_neg_one_fourth_sq hn_pos, Real.sqrt_eq_rpow]
    have h12 := rpow_neg_half_mul_self hn_pos
    calc -(((n : ℝ) ^ (-1 / 2 : ℝ) / (δ : ℝ) ^ 2) * (n : ℝ) * (δ : ℝ) / 3)
      _ = -(((n : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ)) * (δ : ℝ) / (3 * (δ : ℝ) ^ 2)) := by ring
      _ = -((n : ℝ) ^ (1 / 2 : ℝ) / (3 * (δ : ℝ))) := by
          rw [h12]; congr 1; field_simp [hδ_pos.ne']
  rw [hcutoff, hexp_eq] at hchern
  refine ⟨hchern, Real.exp_le_exp.mpr ?_⟩
  have hdiv : Real.sqrt n / 3 ≤ Real.sqrt n / (3 * (δ : ℝ)) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
  rw [neg_div]; linarith

/-- **Lemma 4.6, Step 2b (Unconditional Additive-KL Chernoff + Pinsker Bound for
$\mathrm{Binom}(n, \delta)$, Appendix B lines 808–809)**:
for any $n \ge 1$ and $\delta \in \mathrm{unitInterval}$ with $\delta > 0$ and
$\delta + n^{-1/4} \le 1$, applying Lemma A.4 Clause 2 with $\epsilon = n^{-1/4}$ and binary
Pinsker's inequality $2\epsilon^2 \le D_{\mathsf{KL}}(\delta + \epsilon \| \delta)$ yields
$$\mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge \delta n + n^{3/4}\right)
  \le \exp\left(-2\sqrt{n}\right)
  \le \exp\left(-\frac{\sqrt{n}}{3}\right).$$ -/
theorem noisyMax_eventB_binom_tail_kl {n : ℕ} (hn : 1 ≤ n) (δ : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ_add : (δ : ℝ) + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1) :
    Bin(n, δ).real {k : ℕ | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-2 * Real.sqrt n) ∧
    Real.exp (-2 * Real.sqrt n) ≤ Real.exp (-Real.sqrt n / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set ε : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hδ1 : (δ : ℝ) < 1 := by linarith
  have hchern := chernoff_binom_additive_kl n δ hδ0 hδ1 hε_pos.le hδ_add
  have hcutoff :
      (n : ℝ) * ((δ : ℝ) + ε) = (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [mul_add, mul_comm (n : ℝ) (δ : ℝ), self_mul_rpow_neg_one_fourth hn_pos]
  rw [hcutoff] at hchern
  let q_ui : unitInterval := ⟨(δ : ℝ) + ε, by positivity, hδ_add⟩
  have hpinsker_enn := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL q_ui δ
  rw [InformationTheory.binaryKL_of_pos_of_lt_one q_ui hδ0 hδ1] at hpinsker_enn
  have hkl_def :
      (q_ui : ℝ) * Real.log ((q_ui : ℝ) / (δ : ℝ)) +
        (1 - (q_ui : ℝ)) * Real.log ((1 - (q_ui : ℝ)) / (1 - (δ : ℝ))) =
      InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ) := rfl
  rw [hkl_def] at hpinsker_enn
  have hkl_nn : 0 ≤ InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ) :=
    InformationTheory.binaryKLDiv_nonneg ⟨by positivity, hδ_add⟩ ⟨hδ0, hδ1⟩
  have hpinsker : 2 * ε ^ 2 ≤ InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ) := by
    have h := (ENNReal.ofReal_le_ofReal_iff hkl_nn).mp hpinsker_enn
    have hsub : (q_ui : ℝ) - (δ : ℝ) = ε := by dsimp only [q_ui]; ring
    rwa [hsub] at h
  have hn_eps_sq : (n : ℝ) * (2 * ε ^ 2) = 2 * Real.sqrt n := by
    dsimp only [ε]
    rw [rpow_neg_one_fourth_sq hn_pos, Real.sqrt_eq_rpow]
    have h12 := self_mul_rpow_neg_half hn_pos
    linarith
  have hexp_le :
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ)) ≤
        Real.exp (-2 * Real.sqrt n) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hpinsker hn_pos.le
    linarith
  refine ⟨hchern.trans hexp_le, Real.exp_le_exp.mpr ?_⟩
  have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  linarith

/-- **Lemma 4.6, Step 2c (`-1`-shifted tail for `ŷ ∈ Z`)**: for $n \ge 3$, $\delta > 0$, and
$\delta + n^{-1/4} \le 1$, since $3^{3/4} > 2$ gives $2 n (n^{-1/4} - n^{-1})^2 > \sqrt{n}/2 \ge
\sqrt{n}/3$, additive-KL Chernoff with $\epsilon = n^{-1/4} - n^{-1}$ yields
$$\mathbb{P}\left(\mathrm{Binom}(n, \delta) \ge \delta n + n^{3/4} - 1\right)
  \le \exp\left(-\frac{\sqrt{n}}{3}\right).$$ -/
theorem noisyMax_eventB_binom_tail_sub_one_kl {n : ℕ} (hn : 3 ≤ n) (δ : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ_add : (δ : ℝ) + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1) :
    Bin(n, δ).real {k : ℕ | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1 ≤ (k : ℝ)} ≤
      Real.exp (-Real.sqrt n / 3) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht4_gt : (2 : ℝ) ^ (4 : ℕ) < ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
    norm_num
    have h3 : (16 : ℝ) < (n : ℝ) ^ (3 : ℕ) := by
      have : (3 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hn3 3
      linarith
    simpa [Real.rpow_natCast] using h3
  have ht_gt2 : (2 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg hn_pos.le _) ht4_gt
  have hrpow34_pos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
  have hneg34_lt : (n : ℝ) ^ (-3 / 4 : ℝ) < 1 / 2 := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) ht_gt2
  set ε : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ) - (n : ℝ)⁻¹
  have hε_factor : ε = (n : ℝ) ^ (-1 / 4 : ℝ) * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) := by
    dsimp only [ε]
    have hmul : (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 4 : ℝ) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_add hn_pos]; norm_num; exact Real.rpow_neg_one (n : ℝ)
    linarith [show (n : ℝ) ^ (-1 / 4 : ℝ) * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) =
      (n : ℝ) ^ (-1 / 4 : ℝ) - (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 4 : ℝ) by ring]
  have hrpow14_pos : 0 < (n : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hε_pos : 0 < ε := by
    rw [hε_factor]; exact mul_pos hrpow14_pos (by linarith)
  have hε_le : ε ≤ (n : ℝ) ^ (-1 / 4 : ℝ) := by
    dsimp only [ε]; linarith [inv_pos.mpr hn_pos]
  have hδ_add' : (δ : ℝ) + ε ≤ 1 := by linarith
  have hδ1 : (δ : ℝ) < 1 := by linarith
  have hchern := chernoff_binom_additive_kl n δ hδ0 hδ1 hε_pos.le hδ_add'
  have hcutoff :
      (n : ℝ) * ((δ : ℝ) + ε) = (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1 := by
    dsimp only [ε]
    rw [mul_add, mul_sub, mul_comm (n : ℝ) (δ : ℝ), self_mul_rpow_neg_one_fourth hn_pos,
      mul_inv_cancel₀ hn_pos.ne']
    ring
  rw [hcutoff] at hchern
  let q_ui : unitInterval := ⟨(δ : ℝ) + ε, by positivity, hδ_add'⟩
  have hpinsker_enn := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL q_ui δ
  rw [InformationTheory.binaryKL_of_pos_of_lt_one q_ui hδ0 hδ1] at hpinsker_enn
  have hkl_def :
      (q_ui : ℝ) * Real.log ((q_ui : ℝ) / (δ : ℝ)) +
        (1 - (q_ui : ℝ)) * Real.log ((1 - (q_ui : ℝ)) / (1 - (δ : ℝ))) =
      InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ) := rfl
  rw [hkl_def] at hpinsker_enn
  have hkl_nn : 0 ≤ InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ) :=
    InformationTheory.binaryKLDiv_nonneg ⟨by positivity, hδ_add'⟩ ⟨hδ0, hδ1⟩
  have hpinsker : 2 * ε ^ 2 ≤ InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ) := by
    have h := (ENNReal.ofReal_le_ofReal_iff hkl_nn).mp hpinsker_enn
    have hsub : (q_ui : ℝ) - (δ : ℝ) = ε := by dsimp only [q_ui]; ring
    rwa [hsub] at h
  have hsq_half : (1 / 4 : ℝ) ≤ (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := by nlinarith
  have hn_eps_sq : Real.sqrt n / 3 ≤ (n : ℝ) * (2 * ε ^ 2) := by
    rw [hε_factor, mul_pow, rpow_neg_one_fourth_sq hn_pos]
    have h12 := self_mul_rpow_neg_half hn_pos
    rw [← Real.sqrt_eq_rpow] at h12
    have hmul_eq : (n : ℝ) * (2 * ((n : ℝ) ^ (-1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) ^ 2)) =
        2 * Real.sqrt n * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := by
      calc (n : ℝ) * (2 * ((n : ℝ) ^ (-1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) ^ 2))
        _ = 2 * ((n : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ)) * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := by ring
        _ = 2 * Real.sqrt n * (1 - (n : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := by rw [h12]
    rw [hmul_eq]
    have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    nlinarith
  have hexp_le :
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((δ : ℝ) + ε) (δ : ℝ)) ≤
        Real.exp (-Real.sqrt n / 3) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hpinsker hn_pos.le
    linarith
  exact hchern.trans hexp_le

/-- **Lemma 4.6 (Appendix B lines 815–821)**:
on any probability space $(\Omega, \mu)$ where $|\mathcal{T}| \le |\mathcal{X}^+| + Z^-$ with
$\mathbb{P}(|\mathcal{X}^+| \ge \sqrt{n}) \le (1 - \frac{1}{\log n})^{\sqrt{n}}$ and
$\mathbb{P}(Z^- \ge \delta n + n^{3/4}) \le \mathbb{P}(\mathrm{Binom}(n, \delta) \ge
\delta n + n^{3/4})$, for $1 \le \log n$, $\delta \in (0, 1)$, and $\delta + n^{-1/4} \le 1$,
$$\mathbb{P}\left(|\mathcal{T}| \ge \sqrt{n} + \delta n + n^{3/4}\right)
  \le \exp\left(-\frac{\sqrt{n}}{\log n}\right) + \exp\left(-\frac{\sqrt{n}}{3}\right).$$ -/
theorem noisyMax_eventB_compl_cond_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (hlog1 : 1 ≤ Real.log n) (δ : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ_add : (δ : ℝ) + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1)
    {T Xplus Zminus : Ω → ℝ}
    (hdom : ∀ ω, T ω ≤ Xplus ω + Zminus ω)
    (hXplus : μ.real {ω | Real.sqrt n ≤ Xplus ω} ≤ (1 - 1 / Real.log n) ^ Real.sqrt n)
    (hZminus :
      μ.real {ω | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) ≤ Zminus ω} ≤
        Bin(n, δ).real {k : ℕ | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ)}) :
    μ.real {ω | noisyMaxEventBCutoff n (δ : ℝ) ≤ T ω} ≤
      Real.exp (-Real.sqrt n / Real.log n) + Real.exp (-Real.sqrt n / 3) := by
  have hn1 : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0; simp only [Nat.cast_zero, Real.log_zero] at hlog1; linarith
  have hsub :
      {ω | noisyMaxEventBCutoff n (δ : ℝ) ≤ T ω} ⊆
        {ω | Real.sqrt n ≤ Xplus ω} ∪
          {ω | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) ≤ Zminus ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, noisyMaxEventBCutoff] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    have hle := hdom ω
    by_contra hnot; push Not at hnot; linarith [hnot.left, hnot.right]
  have hunion :
      μ.real {ω | noisyMaxEventBCutoff n (δ : ℝ) ≤ T ω} ≤
        μ.real {ω | Real.sqrt n ≤ Xplus ω} +
          μ.real {ω | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) ≤ Zminus ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h1 := (noisyMax_eventB_top_unsampled_prob_le hlog1).right
  have h2 := noisyMax_eventB_binom_tail_kl hn1 δ hδ0 hδ_add
  linarith [hXplus.trans h1, hZminus.trans (h2.left.trans h2.right)]

/-- **`1 + |X⁺| + Z⁻` version of Lemma 4.6 accounting for `ŷ ∈ Z`** (for $n \ge 3$):
if `T ω ≤ 1 + Xplus ω + Zminus ω` (since `ŷ ∈ Z` contributes at most `1`), then
`{noisyMaxEventBCutoff n δ ≤ T}` is covered by `{√n ≤ Xplus} ∪ {δ n + n^{3/4} - 1 ≤ Zminus}`. -/
theorem noisyMax_eventB_compl_cond_prob_sub_one_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (hn : 3 ≤ n) (hlog1 : 1 ≤ Real.log n) (δ : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ_add : (δ : ℝ) + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1)
    {T Xplus Zminus : Ω → ℝ}
    (hdom : ∀ ω, T ω ≤ 1 + Xplus ω + Zminus ω)
    (hXplus : μ.real {ω | Real.sqrt n ≤ Xplus ω} ≤ (1 - 1 / Real.log n) ^ Real.sqrt n)
    (hZminus :
      μ.real {ω | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1 ≤ Zminus ω} ≤
        Bin(n, δ).real {k : ℕ | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1 ≤ (k : ℝ)}) :
    μ.real {ω | noisyMaxEventBCutoff n (δ : ℝ) ≤ T ω} ≤
      Real.exp (-Real.sqrt n / Real.log n) + Real.exp (-Real.sqrt n / 3) := by
  have hsub :
      {ω | noisyMaxEventBCutoff n (δ : ℝ) ≤ T ω} ⊆
        {ω | Real.sqrt n ≤ Xplus ω} ∪
          {ω | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1 ≤ Zminus ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, noisyMaxEventBCutoff] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    have hle := hdom ω
    by_contra hnot; push Not at hnot; linarith [hnot.left, hnot.right]
  have hunion :
      μ.real {ω | noisyMaxEventBCutoff n (δ : ℝ) ≤ T ω} ≤
        μ.real {ω | Real.sqrt n ≤ Xplus ω} +
          μ.real {ω | (δ : ℝ) * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1 ≤ Zminus ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h1 := (noisyMax_eventB_top_unsampled_prob_le hlog1).right
  have h2 := noisyMax_eventB_binom_tail_sub_one_kl hn δ hδ0 hδ_add
  linarith [hXplus.trans h1, hZminus.trans h2]

/-- Corollary of Lemma 4.6 (Appendix B line 821): whenever
$3 \le \log n \le n^{1/2 - c_2}$,
$\exp(-\sqrt{n}/\log n) + \exp(-\sqrt{n}/3) \le 2\exp(-n^{c_2})$. -/
theorem noisyMax_eventB_compl_cond_prob_le_two_mul_exp_neg_rpow {n : ℕ} {c₂ : ℝ}
    (hlog3 : 3 ≤ Real.log n) (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 2 - c₂)) :
    Real.exp (-Real.sqrt n / Real.log n) + Real.exp (-Real.sqrt n / 3) ≤
      2 * Real.exp (-(n : ℝ) ^ c₂) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    have hn0 : n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hlt)
    subst hn0; simp only [Nat.cast_zero, Real.log_zero] at hlog3; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hlog_pos : 0 < Real.log n := by linarith
  have h1 : Real.exp (-Real.sqrt n / Real.log n) ≤ Real.exp (-(n : ℝ) ^ c₂) := by
    apply Real.exp_le_exp.mpr
    have hmul : (n : ℝ) ^ c₂ * Real.log n ≤ Real.sqrt n := by
      calc (n : ℝ) ^ c₂ * Real.log n
        _ ≤ (n : ℝ) ^ c₂ * (n : ℝ) ^ (1 / 2 - c₂) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hn_pos.le _)
        _ = Real.sqrt n := by
            rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; congr 1; ring
    have hdiv : (n : ℝ) ^ c₂ ≤ Real.sqrt n / Real.log n := (le_div_iff₀ hlog_pos).mpr hmul
    rw [neg_div]; linarith
  have h2 : Real.exp (-Real.sqrt n / 3) ≤ Real.exp (-(n : ℝ) ^ c₂) := by
    apply Real.exp_le_exp.mpr
    have hmul : (n : ℝ) ^ c₂ * 3 ≤ Real.sqrt n := by
      calc (n : ℝ) ^ c₂ * 3
        _ ≤ (n : ℝ) ^ c₂ * Real.log n :=
            mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ c₂ * (n : ℝ) ^ (1 / 2 - c₂) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hn_pos.le _)
        _ = Real.sqrt n := by
            rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; congr 1; ring
    have hdiv : (n : ℝ) ^ c₂ ≤ Real.sqrt n / 3 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr hmul
    rw [neg_div]; linarith
  linarith

end Papers.arxiv_2309_03986
