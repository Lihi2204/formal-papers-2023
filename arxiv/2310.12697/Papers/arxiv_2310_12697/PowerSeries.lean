module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yan-Fang Li, Dongkyu Lim, and Feng Qi, "Closed-form formulas, determinantal expressions, recursive
relations, power series, and special values of several functions used in Clark--Ismail's two
conjectures", arXiv:2310.12697 (v1), https://arxiv.org/abs/2310.12697 (DOI:
10.30546/1683-6154.22.4.2023.443). Original paper copyright (c) 2023 Yan-Fang Li, Dongkyu Lim,
and Feng Qi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.FaaDiBruno
public import Papers.arxiv_2310_12697.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Power Series Expansions, Stirling Formulas, and Special Values

This module formalizes the Stirling-number and Bernoulli-number derivative formulas and convergent
Maclaurin series expansions for $G_j$ and $f_j$ from `main.tex`
(`arXiv:2310.12697v1`), together with the closed-form derivative expansion of
$(1 - e^{-v})^{-1}$ and $G_j^{(k)}(v)$ away from $v = 0$ and a formal analysis of the
boundary discrepancy in Section 4 at $v = 0$.

## Main declarations

- `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_stirling`: explicit Stirling-number
  formula for $G_j^{(k)}(0)$ ($j \ge 1$, $k \ge 0$).
- `Papers.arxiv_2310_12697.hasSum_f_stirling`: convergent Maclaurin series of $f_j(v)$ on
  $|v| < 2\pi$ with Stirling-number coefficients.
- `Papers.arxiv_2310_12697.partialBellPoly_iteratedDeriv_F1_zero`: explicit evaluation of
  `Combinatorics.partialBellPoly n q (fun m ↦ iteratedDeriv m F1 0)`.
- `Papers.arxiv_2310_12697.iteratedDeriv_inv_one_sub_exp_neg`: $j$-th derivative of
  $(1 - e^{-v})^{-1}$ for $v \ne 0$.
- `Papers.arxiv_2310_12697.iteratedDeriv_G_eq_sum_stirling`,
  `Papers.arxiv_2310_12697.f_eq_sum_stirling`: closed-form formulas for $G_j^{(k)}(v)$ and
  $f_j(v)$ for $v \ne 0$.
- `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_zero_of_lt`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_pred_zero_eq_sum_stirling`,
  `Papers.arxiv_2310_12697.erratum_thm2_G_deriv_zero_counterexample`,
  `Papers.arxiv_2310_12697.erratum_thm2_intermediate_sum_counterexample`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_sum_stirling_repaired`: sharp $v = 0$
  boundary analysis, explicit counterexamples, and repaired Taylor-extracted formula for Section 4.
- `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_bernoulli`,
  `Papers.arxiv_2310_12697.hasSum_f_div_factorial_bernoulli`,
  `Papers.arxiv_2310_12697.f_div_factorial_eq_half_add_tsum_bernoulli`: Bernoulli-number
  derivative formula and Maclaurin series for $f_j(v) / j!$ on $|v| < 2\pi$.

## Source correspondence

- `main.tex` (`arXiv:2310.12697v1`), Section 2: `iteratedDeriv_inv_one_sub_exp_neg`.
- `main.tex` (`arXiv:2310.12697v1`), Section 3: Part (1) and the four special
  values are in
  `Papers/arxiv_2310_12697/Defs.lean`; Part (2) is
  `iteratedDeriv_G_zero_eq_stirling`; Part (3) is `hasSum_f_stirling`; the
  intermediate Bell-polynomial identity is
  `Papers.arxiv_2310_12697.partialBellPoly_iteratedDeriv_F1_zero`.
- `main.tex` (`arXiv:2310.12697v1`), Section 4: `iteratedDeriv_G_eq_sum_stirling`,
  `Papers.arxiv_2310_12697.f_eq_sum_stirling`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_zero_of_lt`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_pred_zero_eq_sum_stirling`,
  `Papers.arxiv_2310_12697.erratum_thm2_G_deriv_zero_counterexample`,
  `Papers.arxiv_2310_12697.erratum_thm2_intermediate_sum_counterexample`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_sum_stirling_repaired`.
- `main.tex` (`arXiv:2310.12697v1`), Section 8:
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_bernoulli` (alongside
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_bernoulli` in
  `Papers/arxiv_2310_12697/Defs.lean`),
  `Papers.arxiv_2310_12697.hasSum_f_div_factorial_bernoulli`,
  `Papers.arxiv_2310_12697.f_div_factorial_eq_half_add_tsum_bernoulli`.

## Formalization Notes

- Statement discrepancy in Section 4 (`\label{First=Formula-f(j)-thm}` of
  `main.tex`, `arXiv:2310.12697v1`): the second specialization
  for $G_j^{(k)}(0)$ when $k \ge j - 1$ holds at the boundary $k = j - 1$ (where it equals
  $(j - 1)!$, proved in `iteratedDeriv_G_pred_zero_eq_sum_stirling`), but does not hold in
  general for $k \ge j$. At $j = 1, k = 1$, $G_1'(0) = f_1(0) = 1/2$, whereas the stated sum
  evaluates to $1$ (`erratum_thm2_G_deriv_zero_counterexample`). The discrepancy arises because
  the intermediate sum claimed to vanish for $0 \le q < k - j + 1$ in the proof is $-1 \ne 0$
  at $j = 1, k = 2, q = 1$ (`erratum_thm2_intermediate_sum_counterexample`), and because the
  singular prefactor $v^{j - k - 1 + q}$ extracts higher-order Taylor coefficients of
  $(v / (1 - e^{-v}))^{\ell - q + 1}$ at $v = 0$. The repaired expansion is proved in
  `iteratedDeriv_G_zero_eq_sum_stirling_repaired`, and the exact closed forms for all $k$ are
  `iteratedDeriv_G_zero_eq_stirling` and `iteratedDeriv_G_zero_bernoulli`.
-/

@[expose] public section

namespace Papers.arxiv_2310_12697

open Filter Topology
open scoped ContDiff Nat

section Section3Stirling

private lemma bernoulli_div_factorial_eq_sum_stirlingSecond (m : ℕ) :
    (bernoulli m : ℝ) / (m.factorial : ℝ) =
      ((m + 1).factorial : ℝ) *
        ∑ q ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
            (Nat.stirlingSecond (m + q) q : ℝ) /
              (((m - q).factorial : ℝ) * ((m + q).factorial : ℝ)) := by
  cases m with
  | zero =>
    simp [bernoulli_zero]
  | succ n =>
    have hq :
        (bernoulli (n + 1) : ℝ) =
          (((n + 1).factorial : ℝ) * ((n + 2).factorial : ℝ) *
            ∑ q ∈ Finset.range (n + 2),
              (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
                (Nat.stirlingSecond (n + q + 1) q : ℝ) /
                  (((n + 1 - q).factorial : ℝ) * ((n + q + 1).factorial : ℝ))) := by
      exact_mod_cast Combinatorics.bernoulli_succ_eq_factorial_mul_sum_stirlingSecond n
    have hnf : ((n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [hq, mul_assoc, mul_div_cancel_left₀ _ hnf]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show n + 1 + q = n + q + 1 by omega]

/-- Explicit closed-form formula for the $k$-th derivative of $G_j$ ($j \ge 1$) at $v = 0$ in
terms of Stirling numbers of the second kind: $G_j^{(k)}(0) = 0$ for $k < j - 1$, and for
$k \ge j - 1$,
$$G_j^{(k)}(0) = (-1)^{k + 1 - j} k!\, (k + 2 - j)! \sum_{q = 0}^{k + 1 - j}
  \frac{(-1)^q}{q + 1} \frac{\genfrac{\{}{\}}{0pt}{}{k + 1 - j + q}{q}}{(k + 1 - j - q)!\,
    (k + 1 - j + q)!}.$$ -/
theorem iteratedDeriv_G_zero_eq_stirling {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (G j) 0 =
      if k < j - 1 then 0
      else (-1 : ℝ) ^ (k + 1 - j) * (k.factorial : ℝ) * ((k + 2 - j).factorial : ℝ) *
        ∑ q ∈ Finset.range (k + 2 - j),
          (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
            (Nat.stirlingSecond (k + 1 - j + q) q : ℝ) /
              (((k + 1 - j - q).factorial : ℝ) * ((k + 1 - j + q).factorial : ℝ)) := by
  rw [iteratedDeriv_G_zero_eq_bernoulli hj k]
  split_ifs with hk
  · rfl
  · have hsub : k - (j - 1) = k + 1 - j := by omega
    have hsucc : k + 1 - j + 1 = k + 2 - j := by omega
    rw [hsub, mul_div_assoc ((-1 : ℝ) ^ (k + 1 - j)),
      bernoulli_div_factorial_eq_sum_stirlingSecond (k + 1 - j), hsucc]
    ring

/-- Convergent Maclaurin power series of $f_j(v)$ ($j \ge 1$) on $|v| < 2\pi$ in terms of
Stirling numbers of the second kind:
$$f_j(v) = \sum_{i = 0}^{\infty} (-1)^{i + 1} (i + 1)(i + 2)(j + i)!
  \left[\sum_{q = 0}^{i + 1} \frac{(-1)^q}{q + 1}
    \frac{\genfrac{\{}{\}}{0pt}{}{i + q + 1}{q}}{(i + 1 - q)!\, (i + q + 1)!}\right] v^i.$$ -/
theorem hasSum_f_stirling {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun i : ℕ ↦
      (-1 : ℝ) ^ (i + 1) * ((i : ℝ) + 1) * ((i : ℝ) + 2) * ((j + i).factorial : ℝ) *
        (∑ q ∈ Finset.range (i + 2),
          (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
            (Nat.stirlingSecond (i + q + 1) q : ℝ) /
              (((i + 1 - q).factorial : ℝ) * ((i + q + 1).factorial : ℝ))) *
        v ^ i) (f j v) := by
  refine (hasSum_f_bernoulli_raw hj hv).congr_fun fun i ↦ ?_
  rw [iteratedDeriv_f hj i 0, iteratedDeriv_G_zero_eq_stirling hj (j + i)]
  have hnot : ¬ (j + i < j - 1) := by omega
  have h1 : j + i + 1 - j = i + 1 := by omega
  have h2 : j + i + 2 - j = i + 2 := by omega
  rw [ite_eq_right (fun h ↦ absurd h hnot), h1, h2]
  have hfac : ((i + 2).factorial : ℝ) = ((i : ℝ) + 2) * ((i : ℝ) + 1) * (i.factorial : ℝ) := by
    rw [Nat.factorial_succ (i + 1), Nat.factorial_succ i]
    push_cast
    ring
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [hfac]
  field_simp [hif]
  rw [mul_comm (v ^ i)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show i + 1 + x = i + x + 1 by omega]

/-- Explicit formula for the exponential partial Bell polynomial evaluated at the derivatives of
$F_1$ at $v = 0$:
$$B_{n, q}\bigl(F_1'(0), F_1''(0), \dots, F_1^{(n - q + 1)}(0)\bigr)
  = (-1)^{n + q} \frac{n!}{(n + q)!} \sum_{p = 0}^{q} (-1)^p \binom{n + q}{q - p}
    \genfrac{\{}{\}}{0pt}{}{n + p}{p}.$$ -/
theorem partialBellPoly_iteratedDeriv_F1_zero (n q : ℕ) :
    Combinatorics.incompleteBellPoly n q (fun m ↦ iteratedDeriv m F1 0) =
      (-1 : ℝ) ^ (n + q) * (n.factorial : ℝ) / ((n + q).factorial : ℝ) *
        ∑ p ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ p * (((n + q).choose (q - p) : ℝ) * (Nat.stirlingSecond (n + p) p : ℝ)) := by
  have hfun : (fun m : ℕ ↦ iteratedDeriv m F1 0) =
      fun m : ℕ ↦ (1 : ℝ) * (-1 : ℝ) ^ m * algebraMap ℚ ℝ (1 / ((m : ℚ) + 1)) := by
    ext m
    rw [iteratedDeriv_F1_zero]
    simp only [one_mul, map_div₀, map_one, map_add, map_natCast]
    ring
  rw [hfun, Combinatorics.incompleteBellPoly_mul_pow_mul, one_pow, one_mul,
    Combinatorics.incompleteBellPoly_inv_add_one]
  simp only [map_mul, map_div₀, map_natCast, map_sum, map_pow, map_neg, map_one]
  rw [← mul_assoc ((-1 : ℝ) ^ n), Finset.mul_sum,
    Finset.mul_sum (a := (-1 : ℝ) ^ (n + q) * (n.factorial : ℝ) / ((n + q).factorial : ℝ))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpq : p ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (q - p) = (-1 : ℝ) ^ (n + q) * (-1 : ℝ) ^ p := by
    have hq_eq : q = (q - p) + p := (Nat.sub_add_cancel hpq).symm
    calc
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ (q - p)
          = (-1 : ℝ) ^ n * (-1 : ℝ) ^ (q - p) * ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) := by
            rw [← mul_pow]; norm_num
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (q - p) * (-1 : ℝ) ^ p) * (-1 : ℝ) ^ p := by ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ q * (-1 : ℝ) ^ p := by
            rw [← pow_add, ← hq_eq]
      _ = (-1 : ℝ) ^ (n + q) * (-1 : ℝ) ^ p := by rw [pow_add]
  rw [mul_assoc]
  calc
    (-1 : ℝ) ^ n * ((n.factorial : ℝ) / ((n + q).factorial : ℝ) *
        ((-1 : ℝ) ^ (q - p) * (((n + q).choose (q - p) : ℝ) *
          (Nat.stirlingSecond (n + p) p : ℝ))))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (q - p)) * (n.factorial : ℝ) / ((n + q).factorial : ℝ) *
            (((n + q).choose (q - p) : ℝ) * (Nat.stirlingSecond (n + p) p : ℝ)) := by ring
    _ = (-1 : ℝ) ^ (n + q) * (n.factorial : ℝ) / ((n + q).factorial : ℝ) *
          ((-1 : ℝ) ^ p * (((n + q).choose (q - p) : ℝ) *
            (Nat.stirlingSecond (n + p) p : ℝ))) := by rw [hsign]; ring

end Section3Stirling

section Section4ClosedForm

private lemma one_sub_exp_neg_ne_zero {v : ℝ} (hv : v ≠ 0) : 1 - Real.exp (-v) ≠ 0 := by
  intro h
  have hexp : Real.exp (-v) = 1 := by linarith
  exact hv (neg_eq_zero.mp (Real.exp_injective (hexp.trans Real.exp_zero.symm)))

private lemma hasDerivAt_inv_one_sub_exp_neg {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹)
      ((1 - Real.exp (-v))⁻¹ - ((1 - Real.exp (-v))⁻¹) ^ 2) v := by
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-v)) v := by
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) v := (hasDerivAt_id v).neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-v) * (-1)) v :=
      (Real.hasDerivAt_exp (-v)).comp v hneg
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (0 - Real.exp (-v) * (-1)) v :=
      (hasDerivAt_const v (1 : ℝ)).sub hexp
    refine hsub.congr_deriv ?_
    ring
  have hinv := hden.inv (one_sub_exp_neg_ne_zero hv)
  refine hinv.congr_deriv ?_
  have hne : 1 - Real.exp (-v) ≠ 0 := one_sub_exp_neg_ne_zero hv
  field_simp [hne]
  ring

private lemma contDiffAt_inv_one_sub_exp_neg (k : ℕ) {v : ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ k (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹) v :=
  (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffAt.inv
    (one_sub_exp_neg_ne_zero hv)

/-- For every $j \in \mathbb{N}$ and $v \ne 0$, the $j$-th derivative of $(1 - e^{-v})^{-1}$ is
$$\frac{\mathrm{d}^j}{\mathrm{d}v^j}\left(\frac{1}{1 - e^{-v}}\right)
  = \sum_{\ell = 0}^{j} (-1)^\ell \ell!\, \genfrac{\{}{\}}{0pt}{}{j + 1}{\ell + 1}
    \left(\frac{1}{1 - e^{-v}}\right)^{\ell + 1}.$$ -/
theorem iteratedDeriv_inv_one_sub_exp_neg (j : ℕ) {v : ℝ} (hv : v ≠ 0) :
    iteratedDeriv j (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹) v =
      ∑ l ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
          ((1 - Real.exp (-v))⁻¹) ^ (l + 1) := by
  induction j generalizing v with
  | zero =>
    simp [Nat.stirlingSecond]
  | succ j ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t))⁻¹
    have hev : iteratedDeriv j u =ᶠ[𝓝 v]
        fun t ↦ ∑ l ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
            u t ^ (l + 1) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hv) fun t ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hderiv_sum :
        HasDerivAt
          (fun t ↦ ∑ l ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
              u t ^ (l + 1))
          (∑ l ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
              (((l + 1 : ℕ) : ℝ) * u v ^ l * (u v - u v ^ 2))) v := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hpow : HasDerivAt (fun t ↦ u t ^ (l + 1))
          (((l + 1 : ℕ) : ℝ) * u v ^ l * (u v - u v ^ 2)) v :=
        (hasDerivAt_inv_one_sub_exp_neg hv).pow (l + 1)
      exact hpow.const_mul _
    rw [hderiv_sum.deriv]
    have hsplit :
        (∑ l ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
            (((l + 1 : ℕ) : ℝ) * u v ^ l * (u v - u v ^ 2))) =
          (∑ l ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 1 : ℕ) : ℝ) *
              (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u v ^ (l + 1)) +
          ∑ l ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (l + 1) * ((l + 1).factorial : ℝ) *
              (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u v ^ (l + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Nat.factorial_succ l, pow_succ (-1 : ℝ) l, pow_succ (u v) (l + 1), pow_succ (u v) l]
      push_cast
      ring
    have hrhs_split :
        (∑ l ∈ Finset.range (j + 2),
          (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 2) (l + 1) : ℝ) *
            u v ^ (l + 1)) =
          (∑ l ∈ Finset.range (j + 2),
            (-1 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 1 : ℕ) : ℝ) *
              (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u v ^ (l + 1)) +
          ∑ l ∈ Finset.range (j + 2),
            (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) l : ℝ) *
              u v ^ (l + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show j + 2 = (j + 1) + 1 by omega, Nat.stirlingSecond_succ_succ (j + 1) l]
      push_cast
      ring
    have hrhs1 :
        (∑ l ∈ Finset.range (j + 2),
          (-1 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 1 : ℕ) : ℝ) *
            (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u v ^ (l + 1)) =
          ∑ l ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 1 : ℕ) : ℝ) *
              (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u v ^ (l + 1) := by
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (by omega : j + 1 < j + 2)]
      simp
    have hrhs2 :
        (∑ l ∈ Finset.range (j + 2),
          (-1 : ℝ) ^ l * (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) l : ℝ) *
            u v ^ (l + 1)) =
          ∑ l ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (l + 1) * ((l + 1).factorial : ℝ) *
              (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u v ^ (l + 2) := by
      rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero j]
      simp
    rw [hsplit, hrhs_split, hrhs1, hrhs2]

/-- Closed-form expression for $G_j^{(k)}(v)$ ($j \ge 1$, $k \ge 0$, $v \ne 0$):
$$G_j^{(k)}(v) = v^{j - k - 1} \sum_{q = 0}^{k}
  \left[\sum_{\ell = q}^{k} (-1)^{\ell - q} \binom{k}{\ell} \langle j \rangle_{k - \ell}
    (\ell - q)!\, \genfrac{\{}{\}}{0pt}{}{\ell + 1}{\ell - q + 1}
    \left(\frac{v}{1 - e^{-v}}\right)^{\ell - q + 1}\right] v^q.$$ -/
theorem iteratedDeriv_G_eq_sum_stirling {j : ℕ} (hj : 1 ≤ j) (k : ℕ) {v : ℝ} (hv : v ≠ 0) :
    iteratedDeriv k (G j) v =
      v ^ ((j : ℤ) - (k : ℤ) - 1) *
        ∑ q ∈ Finset.range (k + 1),
          (∑ l ∈ Finset.Icc q k,
            (-1 : ℝ) ^ (l - q) * (k.choose l : ℝ) * (j.descFactorial (k - l) : ℝ) *
              ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
                (v / (1 - Real.exp (-v))) ^ (l - q + 1)) *
            v ^ q := by
  have hev : G j =ᶠ[𝓝 v] fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹ * t ^ j :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hv) fun t ht ↦ by
      rw [G_of_ne_zero hj ht, div_eq_mul_inv, mul_comm]
  rw [hev.iteratedDeriv_eq k]
  have hmul := iteratedDeriv_mul (contDiffAt_inv_one_sub_exp_neg k hv)
    ((contDiff_id.pow j).contDiffAt (x := v) (n := (k : ℕ∞ω)))
  have hleib :
      iteratedDeriv k (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹ * t ^ j) v =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * iteratedDeriv l (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹) v *
            iteratedDeriv (k - l) (fun t : ℝ ↦ t ^ j) v :=
    hmul
  rw [hleib]
  have hrew :
      (∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * iteratedDeriv l (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹) v *
          iteratedDeriv (k - l) (fun t : ℝ ↦ t ^ j) v) =
        ∑ l ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (l + 1),
          v ^ ((j : ℤ) - (k : ℤ) - 1) *
            ((-1 : ℝ) ^ (l - q) * (k.choose l : ℝ) * (j.descFactorial (k - l) : ℝ) *
              ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
                (v / (1 - Real.exp (-v))) ^ (l - q + 1) * v ^ q) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [iteratedDeriv_inv_one_sub_exp_neg l hv, iteratedDeriv_pow j (k - l),
      Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_range_reflect (fun q ↦
      (k.choose l : ℝ) *
        ((-1 : ℝ) ^ q * (q.factorial : ℝ) * (Nat.stirlingSecond (l + 1) (q + 1) : ℝ) *
          ((1 - Real.exp (-v))⁻¹) ^ (q + 1)) *
        ((j.descFactorial (k - l) : ℝ) * v ^ (j - (k - l)))) (l + 1)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show l + 1 - 1 - q = l - q by omega]
    by_cases hjk : j < k - l
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjk]
      simp
    · have hkj : k - l ≤ j := Nat.le_of_not_lt hjk
      have hexp : ((j - (k - l) : ℕ) : ℤ) =
          ((j : ℤ) - (k : ℤ) - 1) + (q : ℤ) + ((l - q + 1 : ℕ) : ℤ) := by
        omega
      have hvpow : v ^ (j - (k - l)) =
          v ^ ((j : ℤ) - (k : ℤ) - 1) * v ^ q * v ^ (l - q + 1) := by
        rw [← zpow_natCast v (j - (k - l)), hexp, zpow_add₀ hv, zpow_add₀ hv,
          zpow_natCast, zpow_natCast]
      have hdivpow : (v / (1 - Real.exp (-v))) ^ (l - q + 1) =
          v ^ (l - q + 1) * ((1 - Real.exp (-v))⁻¹) ^ (l - q + 1) := by
        rw [div_eq_mul_inv, mul_pow]
      rw [hvpow, hdivpow]
      ring
  rw [hrew, Finset.sum_sigma']
  have hswap :
      (∑ p ∈ (Finset.range (k + 1)).sigma (fun l ↦ Finset.range (l + 1)),
        v ^ ((j : ℤ) - (k : ℤ) - 1) *
          ((-1 : ℝ) ^ (p.1 - p.2) * (k.choose p.1 : ℝ) * (j.descFactorial (k - p.1) : ℝ) *
            ((p.1 - p.2).factorial : ℝ) * (Nat.stirlingSecond (p.1 + 1) (p.1 - p.2 + 1) : ℝ) *
              (v / (1 - Real.exp (-v))) ^ (p.1 - p.2 + 1) * v ^ p.2)) =
        ∑ q ∈ (Finset.range (k + 1)).sigma (fun q ↦ Finset.Icc q k),
          v ^ ((j : ℤ) - (k : ℤ) - 1) *
            ((-1 : ℝ) ^ (q.2 - q.1) * (k.choose q.2 : ℝ) * (j.descFactorial (k - q.2) : ℝ) *
              ((q.2 - q.1).factorial : ℝ) * (Nat.stirlingSecond (q.2 + 1) (q.2 - q.1 + 1) : ℝ) *
                (v / (1 - Real.exp (-v))) ^ (q.2 - q.1 + 1) * v ^ q.1) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨h1, h2⟩
      subst h1; subst h2; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro p _; rfl
  have hdesigma :
      (∑ q ∈ (Finset.range (k + 1)).sigma (fun q ↦ Finset.Icc q k),
        v ^ ((j : ℤ) - (k : ℤ) - 1) *
          ((-1 : ℝ) ^ (q.2 - q.1) * (k.choose q.2 : ℝ) * (j.descFactorial (k - q.2) : ℝ) *
            ((q.2 - q.1).factorial : ℝ) * (Nat.stirlingSecond (q.2 + 1) (q.2 - q.1 + 1) : ℝ) *
              (v / (1 - Real.exp (-v))) ^ (q.2 - q.1 + 1) * v ^ q.1)) =
      ∑ q ∈ Finset.range (k + 1), ∑ l ∈ Finset.Icc q k,
        v ^ ((j : ℤ) - (k : ℤ) - 1) *
          ((-1 : ℝ) ^ (l - q) * (k.choose l : ℝ) * (j.descFactorial (k - l) : ℝ) *
            ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
              (v / (1 - Real.exp (-v))) ^ (l - q + 1) * v ^ q) :=
    (Finset.sum_sigma' (Finset.range (k + 1)) (fun q ↦ Finset.Icc q k) fun q l ↦
      v ^ ((j : ℤ) - (k : ℤ) - 1) *
        ((-1 : ℝ) ^ (l - q) * (k.choose l : ℝ) * (j.descFactorial (k - l) : ℝ) *
          ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
            (v / (1 - Real.exp (-v))) ^ (l - q + 1) * v ^ q)).symm
  rw [hswap, hdesigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Closed-form expression for $f_j(v)$ ($j \ge 1$, $v \ne 0$):
$$f_j(v) = \frac{1}{v} \sum_{q = 0}^{j}
  \left[\sum_{\ell = q}^{j} (-1)^{\ell - q} \binom{j}{\ell} \langle j \rangle_{j - \ell}
    (\ell - q)!\, \genfrac{\{}{\}}{0pt}{}{\ell + 1}{\ell - q + 1}
    \left(\frac{v}{1 - e^{-v}}\right)^{\ell - q + 1}\right] v^q.$$ -/
theorem f_eq_sum_stirling {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : v ≠ 0) :
    f j v =
      v⁻¹ *
        ∑ q ∈ Finset.range (j + 1),
          (∑ l ∈ Finset.Icc q j,
            (-1 : ℝ) ^ (l - q) * (j.choose l : ℝ) * (j.descFactorial (j - l) : ℝ) *
              ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
                (v / (1 - Real.exp (-v))) ^ (l - q + 1)) *
            v ^ q := by
  rw [f_def, iteratedDeriv_G_eq_sum_stirling hj j hv,
    show (j : ℤ) - (j : ℤ) - 1 = -1 by omega, zpow_neg_one]

/-- For $j \ge 1$ and $k < j - 1$, $G_j^{(k)}(0) = 0$. -/
theorem iteratedDeriv_G_zero_eq_zero_of_lt {j k : ℕ} (hj : 1 ≤ j) (hk : k < j - 1) :
    iteratedDeriv k (G j) 0 = 0 := by
  simp [iteratedDeriv_G_zero_eq_bernoulli hj k, hk]

/-- Repaired Taylor-extracted formula for $G_j^{(k)}(0)$ ($j \ge 1$, $k \ge j - 1$) from the
closed-form expansion of $G_j^{(k)}(v)$: the $q = k + 1 - j$ constant-level sum is augmented by
the $(k + 1 - j - q)$-th Taylor derivatives at $v = 0$ of the coefficients of $v^q$ for
$0 \le q < k + 1 - j$. -/
theorem iteratedDeriv_G_zero_eq_sum_stirling_repaired {j k : ℕ} (hj : 1 ≤ j) (hk : j - 1 ≤ k) :
    iteratedDeriv k (G j) 0 =
      (∑ q ∈ Finset.range j,
        (-1 : ℝ) ^ q * (q.factorial : ℝ) * (k.choose (q + k + 1 - j) : ℝ) *
          (j.descFactorial (j - q - 1) : ℝ) *
            (Nat.stirlingSecond (q + k + 2 - j) (q + 1) : ℝ)) +
        ∑ q ∈ Finset.range (k + 1 - j),
          iteratedDeriv (k + 1 - j - q)
            (fun v : ℝ ↦ ∑ l ∈ Finset.Icc q k,
              (-1 : ℝ) ^ (l - q) * (k.choose l : ℝ) * (j.descFactorial (k - l) : ℝ) *
                ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
                  G 1 v ^ (l - q + 1)) 0 / ((k + 1 - j - q).factorial : ℝ) := by
  let m : ℕ := k + 1 - j
  let P : ℕ → ℝ → ℝ := fun q v ↦
    ∑ l ∈ Finset.Icc q k,
      (-1 : ℝ) ^ (l - q) * (k.choose l : ℝ) * (j.descFactorial (k - l) : ℝ) *
        ((l - q).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - q + 1) : ℝ) *
          G 1 v ^ (l - q + 1)
  have hP_contDiff : ∀ q : ℕ, ContDiff ℝ ∞ (P q) := fun q ↦ by
    refine ContDiff.sum fun l _ ↦ ?_
    exact contDiff_const.mul ((contDiff_G le_rfl).pow (l - q + 1))
  have hfun_ne : ∀ {v : ℝ}, v ≠ 0 →
      v ^ m * iteratedDeriv k (G j) v = ∑ q ∈ Finset.range (k + 1), P q v * v ^ q := by
    intro v hv
    rw [iteratedDeriv_G_eq_sum_stirling hj k hv, ← zpow_natCast v m, ← mul_assoc,
      ← zpow_add₀ hv, show (m : ℤ) + ((j : ℤ) - (k : ℤ) - 1) = 0 by omega, zpow_zero, one_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [G_of_ne_zero le_rfl hv, pow_one]
  have hcontL : Continuous (fun v : ℝ ↦ v ^ m * iteratedDeriv k (G j) v) := by
    have hGk : ContDiff ℝ ∞ (iteratedDeriv k (G j)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (contDiff_G hj).iterate_deriv k
    exact (continuous_id.pow m).mul hGk.continuous
  have hcontR : Continuous (fun v : ℝ ↦ ∑ q ∈ Finset.range (k + 1), P q v * v ^ q) := by
    classical
    induction Finset.range (k + 1) using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hP_contDiff a).continuous.mul (continuous_id.pow a)).add ih
  have hfun_eq : (fun v : ℝ ↦ v ^ m * iteratedDeriv k (G j) v) =
      fun v : ℝ ↦ ∑ q ∈ Finset.range (k + 1), P q v * v ^ q := by
    ext v
    by_cases hv : v = 0
    · subst hv
      have hu : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht1 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ m *
          iteratedDeriv k (G j) ((1 : ℝ) / ((n : ℝ) + 1))) atTop
          (𝓝 ((0 : ℝ) ^ m * iteratedDeriv k (G j) 0)) :=
        hcontL.continuousAt.tendsto.comp hu
      have ht2 : Tendsto (fun n : ℕ ↦ ∑ q ∈ Finset.range (k + 1),
          P q ((1 : ℝ) / ((n : ℝ) + 1)) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ q) atTop
          (𝓝 (∑ q ∈ Finset.range (k + 1), P q 0 * (0 : ℝ) ^ q)) :=
        hcontR.continuousAt.tendsto.comp hu
      have hcongr_n : (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ m *
          iteratedDeriv k (G j) ((1 : ℝ) / ((n : ℝ) + 1))) =
          fun n : ℕ ↦ ∑ q ∈ Finset.range (k + 1),
            P q ((1 : ℝ) / ((n : ℝ) + 1)) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ q :=
        funext fun n ↦ hfun_ne (by positivity)
      rw [hcongr_n] at ht1
      exact tendsto_nhds_unique ht1 ht2
    · exact hfun_ne hv
  have hderiv_m := congrArg (fun F : ℝ → ℝ ↦ iteratedDeriv m F 0) hfun_eq
  have hGk_cd : ContDiffAt ℝ m (iteratedDeriv k (G j)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact (((contDiff_G hj).iterate_deriv k).contDiffAt).of_le (by simp)
  have hlhs : iteratedDeriv m (fun v : ℝ ↦ v ^ m * iteratedDeriv k (G j) v) 0 =
      (m.factorial : ℝ) * iteratedDeriv k (G j) 0 := by
    change iteratedDeriv m ((fun v : ℝ ↦ v ^ m) * iteratedDeriv k (G j)) 0 = _
    rw [iteratedDeriv_mul ((contDiff_fun_id.pow m).contDiffAt (x := (0 : ℝ)) (n := m)) hGk_cd]
    have hzero : ∀ i ∈ Finset.range (m + 1), i ≠ m →
        (m.choose i : ℝ) * iteratedDeriv i (fun v : ℝ ↦ v ^ m) 0 *
          iteratedDeriv (m - i) (iteratedDeriv k (G j)) 0 = 0 := by
      intro i _ hi
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h hi), Nat.cast_zero,
        mul_zero, zero_mul]
    rw [Finset.sum_eq_single m hzero
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm)]
    simp [Nat.descFactorial_self]
  have hrhs_sum : iteratedDeriv m (fun v : ℝ ↦ ∑ q ∈ Finset.range (k + 1), P q v * v ^ q) 0 =
      ∑ q ∈ Finset.range (k + 1), iteratedDeriv m (fun v : ℝ ↦ P q v * v ^ q) 0 := by
    refine iteratedDeriv_fun_sum fun q _ ↦ ?_
    exact (((hP_contDiff q).contDiffAt).of_le (by simp)).mul
      ((contDiff_fun_id.pow q).contDiffAt (x := (0 : ℝ)) (n := m))
  have hrhs_term : ∀ q : ℕ,
      iteratedDeriv m (fun v : ℝ ↦ P q v * v ^ q) 0 =
        if q ≤ m then (m.factorial : ℝ) * (iteratedDeriv (m - q) (P q) 0 / ((m - q).factorial : ℝ))
        else 0 := by
    intro q
    change iteratedDeriv m (P q * fun v : ℝ ↦ v ^ q) 0 = _
    rw [iteratedDeriv_mul (((hP_contDiff q).contDiffAt).of_le (by simp))
      ((contDiff_fun_id.pow q).contDiffAt (x := (0 : ℝ)) (n := m))]
    split_ifs with hqm
    · have hzero : ∀ i ∈ Finset.range (m + 1), i ≠ m - q →
          (m.choose i : ℝ) * iteratedDeriv i (P q) 0 *
            iteratedDeriv (m - i) (fun v : ℝ ↦ v ^ q) 0 = 0 := by
        intro i hi hne
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ by omega), Nat.cast_zero, mul_zero]
      rw [Finset.sum_eq_single (m - q) hzero
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
      rw [iteratedDeriv_fun_pow_zero, ite_eq_left (by omega : m - (m - q) = q)]
      have hch : (m.choose (m - q) : ℝ) * ((m - q).factorial : ℝ) * (q.factorial : ℝ) =
          (m.factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le m q)
        rw [Nat.sub_sub_self hqm] at hnat
        exact_mod_cast hnat
      have hmqf : ((m - q).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hch]
      field_simp [hmqf]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ by omega), Nat.cast_zero, mul_zero]
  have hm_le_k : m ≤ k := by dsimp [m]; omega
  have hrhs_split :
      (∑ q ∈ Finset.range (k + 1), iteratedDeriv m (fun v : ℝ ↦ P q v * v ^ q) 0) =
        (m.factorial : ℝ) *
          ∑ q ∈ Finset.range (m + 1),
            iteratedDeriv (m - q) (P q) 0 / ((m - q).factorial : ℝ) := by
    have hsub : Finset.range (m + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun q hq hnot ↦ by
      rw [Finset.mem_range] at hq hnot
      rw [hrhs_term q, ite_eq_right (fun h ↦ by omega)])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [hrhs_term q, ite_eq_left hqm]
  rw [hlhs, hrhs_sum, hrhs_split] at hderiv_m
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdiv := mul_left_cancel₀ hmf hderiv_m
  rw [hdiv, Finset.sum_range_succ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
    iteratedDeriv_zero, add_comm]
  congr 1
  dsimp [P]
  simp only [G_one_zero, one_pow, mul_one]
  refine Finset.sum_bij (fun l _ ↦ l - m) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact Finset.mem_range.mpr (by dsimp [m] at hl; omega)
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_Icc] at hl₁ hl₂
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    refine ⟨q + m, Finset.mem_Icc.mpr ⟨by omega, by dsimp [m]; omega⟩, by omega⟩
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [show l - m + k + 1 - j = l by dsimp [m]; omega,
      show k - l = j - (l - m) - 1 by dsimp [m]; omega,
      show l + 1 = l - m + k + 2 - j by dsimp [m]; omega]
    ring

/-- The boundary case $k = j - 1$ ($j \ge 1$) of the Section 4 formula for $G_j^{(k)}(0)$ holds:
$$G_j^{(j - 1)}(0) = \sum_{q = 0}^{j - 1} (-1)^q q! \binom{j - 1}{q}
  \langle j \rangle_{j - q - 1} \genfrac{\{}{\}}{0pt}{}{q + 1}{q + 1}.$$ -/
theorem iteratedDeriv_G_pred_zero_eq_sum_stirling {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv (j - 1) (G j) 0 =
      ∑ q ∈ Finset.range j,
        (-1 : ℝ) ^ q * (q.factorial : ℝ) * ((j - 1).choose q : ℝ) *
          (j.descFactorial (j - q - 1) : ℝ) * (Nat.stirlingSecond (q + 1) (q + 1) : ℝ) := by
  have hrep := iteratedDeriv_G_zero_eq_sum_stirling_repaired hj (le_refl (j - 1))
  rw [show j - 1 + 1 - j = 0 by omega, Finset.range_zero, Finset.sum_empty, add_zero] at hrep
  rw [hrep]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show q + (j - 1) + 1 - j = q by omega, show q + (j - 1) + 2 - j = q + 1 by omega]

/-- Counterexample witnessing that the Section 4 formula for $G_j^{(k)}(0)$ when $k \ge j - 1$
fails for $k \ge j$: at $j = 1, k = 1$, $G_1'(0) = 1/2$, whereas the stated formula evaluates
to $1$. -/
theorem erratum_thm2_G_deriv_zero_counterexample :
    iteratedDeriv 1 (G 1) 0 = 1 / 2 ∧
      (∑ q ∈ Finset.range 1,
        (-1 : ℝ) ^ q * (q.factorial : ℝ) * ((1 : ℕ).choose (q + 1 + 1 - 1) : ℝ) *
          ((1 : ℕ).descFactorial (1 - q - 1) : ℝ) *
            (Nat.stirlingSecond (q + 1 + 2 - 1) (q + 1) : ℝ)) = 1 ∧
      iteratedDeriv 1 (G 1) 0 ≠
        ∑ q ∈ Finset.range 1,
          (-1 : ℝ) ^ q * (q.factorial : ℝ) * ((1 : ℕ).choose (q + 1 + 1 - 1) : ℝ) *
            ((1 : ℕ).descFactorial (1 - q - 1) : ℝ) *
              (Nat.stirlingSecond (q + 1 + 2 - 1) (q + 1) : ℝ) := by
  have hleft : iteratedDeriv 1 (G 1) 0 = 1 / 2 := by
    rw [← f_def 1 0, f_zero le_rfl]
    norm_num
  have hright :
      (∑ q ∈ Finset.range 1,
        (-1 : ℝ) ^ q * (q.factorial : ℝ) * ((1 : ℕ).choose (q + 1 + 1 - 1) : ℝ) *
          ((1 : ℕ).descFactorial (1 - q - 1) : ℝ) *
            (Nat.stirlingSecond (q + 1 + 2 - 1) (q + 1) : ℝ)) = 1 := by
    norm_num [Nat.stirlingSecond]
  refine ⟨hleft, hright, ?_⟩
  rw [hleft, hright]
  norm_num

/-- Counterexample witnessing that the intermediate vanishing claim in the Section 4 proof fails:
at $j = 1, k = 2, q = 1$ (satisfying $0 \le q < k - j + 1 = 2$), the sum evaluates to $-1 \ne 0$. -/
theorem erratum_thm2_intermediate_sum_counterexample :
    (∑ l ∈ Finset.Icc 1 2,
      (-1 : ℝ) ^ (l - 1) * ((2 : ℕ).choose l : ℝ) * ((1 : ℕ).descFactorial (2 - l) : ℝ) *
        ((l - 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - 1 + 1) : ℝ)) = -1 ∧
      (∑ l ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (l - 1) * ((2 : ℕ).choose l : ℝ) * ((1 : ℕ).descFactorial (2 - l) : ℝ) *
          ((l - 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - 1 + 1) : ℝ)) ≠ 0 := by
  have hval :
      (∑ l ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (l - 1) * ((2 : ℕ).choose l : ℝ) * ((1 : ℕ).descFactorial (2 - l) : ℝ) *
          ((l - 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (l - 1 + 1) : ℝ)) = -1 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide]
    norm_num [Nat.stirlingSecond]
  exact ⟨hval, by rw [hval]; norm_num⟩

end Section4ClosedForm

section Section8BernoulliSeries

/-- Explicit Bernoulli-number formula for $G_j^{(k)}(0)$ ($j \ge 1$, $k \ge 0$):
$G_j^{(k)}(0) = 0$ for $k < j - 1$, and
$G_j^{(k)}(0) = k! \frac{(-1)^{k + 1 - j} B_{k + 1 - j}}{(k + 1 - j)!}$ for $k \ge j - 1$. -/
theorem iteratedDeriv_G_zero_bernoulli {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (G j) 0 =
      if k < j - 1 then 0
      else (k.factorial : ℝ) * ((-1 : ℝ) ^ (k + 1 - j) * (bernoulli (k + 1 - j) : ℝ) /
        ((k + 1 - j).factorial : ℝ)) := by
  rw [iteratedDeriv_G_zero_eq_bernoulli hj k]
  split_ifs with hk
  · rfl
  · rw [show k - (j - 1) = k + 1 - j by omega]

/-- Convergent Bernoulli-number Maclaurin expansion for $\frac{f_j(v)}{j!} - \frac{1}{2}$ on
$|v| < 2\pi$ ($j \ge 1$):
$$\sum_{r = 0}^{\infty} \binom{j + 2r + 1}{j} \frac{B_{2r + 2}}{(2r + 2)!} v^{2r + 1}
  = \frac{f_j(v)}{j!} - \frac{1}{2}.$$ -/
theorem hasSum_f_div_factorial_bernoulli {j : ℕ} (hj : 1 ≤ j) {v : ℝ}
    (hv : |v| < 2 * Real.pi) :
    HasSum (fun r : ℕ ↦
      ((j + 2 * r + 1).choose j : ℝ) * (bernoulli (2 * r + 2) : ℝ) /
        ((2 * r + 2).factorial : ℝ) * v ^ (2 * r + 1))
      (f j v / (j.factorial : ℝ) - 1 / 2) := by
  let a : ℕ → ℝ := fun i ↦
    ((j + i).choose j : ℝ) *
      ((-1 : ℝ) ^ (i + 1) * (bernoulli (i + 1) : ℝ) / ((i + 1).factorial : ℝ)) * v ^ i
  have ha0 : a 0 = 1 / 2 := by
    simp only [a, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul, zero_add, pow_one,
      bernoulli_one, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Nat.factorial_one,
      div_one, pow_zero, mul_one]
    norm_num
  have hdiv : HasSum a (f j v / (j.factorial : ℝ)) := by
    refine ((hasSum_f_bernoulli_raw hj hv).div_const (j.factorial : ℝ)).congr_fun fun i ↦ ?_
    rw [iteratedDeriv_f hj i 0, iteratedDeriv_G_zero_bernoulli hj (j + i)]
    have hnot : ¬ (j + i < j - 1) := by omega
    rw [ite_eq_right (fun h ↦ absurd h hnot), show j + i + 1 - j = i + 1 by omega]
    have hch : ((j + i).choose j : ℝ) * (j.factorial : ℝ) * (i.factorial : ℝ) =
        ((j + i).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + i by omega)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    dsimp [a]
    rw [← hch]
    field_simp [hjf, hif]
  have hshift : HasSum (fun i : ℕ ↦ a (i + 1)) (f j v / (j.factorial : ℝ) - 1 / 2) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hdiv
    simpa [Finset.sum_range_one, ha0] using hs
  have hvanish : ∀ m : ℕ, m ∉ Set.range (fun r : ℕ ↦ 2 * r) → a (m + 1) = 0 := by
    intro m hm
    have hodd_m : Odd m := by
      rw [Nat.odd_iff]
      by_contra heven
      have hm2 : m % 2 = 0 := by omega
      exact hm ⟨m / 2, by dsimp; omega⟩
    have hodd_m2 : Odd (m + 2) := hodd_m.add_even (by decide : Even 2)
    have hB : bernoulli (m + 2) = 0 := bernoulli_eq_zero_of_odd hodd_m2 (by omega)
    dsimp [a]
    rw [show m + 1 + 1 = m + 2 by omega, hB]
    simp
  have heven : HasSum (fun r : ℕ ↦ a (2 * r + 1)) (f j v / (j.factorial : ℝ) - 1 / 2) :=
    (Function.Injective.hasSum_iff (fun r₁ r₂ (h : 2 * r₁ = 2 * r₂) ↦ by omega) hvanish).mpr hshift
  refine heven.congr_fun fun r ↦ ?_
  dsimp [a]
  have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul]
    norm_num
  rw [show j + (2 * r + 1) = j + 2 * r + 1 by omega, show 2 * r + 1 + 1 = 2 * r + 2 by omega,
    hpow, one_mul]
  ring

/-- Convergent Bernoulli-number Maclaurin series for $f_j(v) / j!$ on $|v| < 2\pi$ ($j \ge 1$):
$$\frac{f_j(v)}{j!} = \frac{1}{2} + \sum_{r = 1}^{\infty} \binom{j + 2r - 1}{j}
  \frac{B_{2r}}{(2r)!} v^{2r - 1}$$
(written over $r \in \mathbb{N}$ via the shift $r \mapsto r + 1$). -/
theorem f_div_factorial_eq_half_add_tsum_bernoulli {j : ℕ} (hj : 1 ≤ j) {v : ℝ}
    (hv : |v| < 2 * Real.pi) :
    f j v / (j.factorial : ℝ) =
      1 / 2 + ∑' r : ℕ,
        ((j + 2 * (r + 1) - 1).choose j : ℝ) * (bernoulli (2 * (r + 1)) : ℝ) /
          ((2 * (r + 1)).factorial : ℝ) * v ^ (2 * (r + 1) - 1) := by
  have htsum := (hasSum_f_div_factorial_bernoulli hj hv).tsum_eq
  have hcongr :
      (∑' r : ℕ, ((j + 2 * (r + 1) - 1).choose j : ℝ) * (bernoulli (2 * (r + 1)) : ℝ) /
        ((2 * (r + 1)).factorial : ℝ) * v ^ (2 * (r + 1) - 1)) =
        ∑' r : ℕ, ((j + 2 * r + 1).choose j : ℝ) * (bernoulli (2 * r + 2) : ℝ) /
          ((2 * r + 2).factorial : ℝ) * v ^ (2 * r + 1) := by
    refine tsum_congr fun r ↦ ?_
    rw [show j + 2 * (r + 1) - 1 = j + 2 * r + 1 by omega,
      show 2 * (r + 1) = 2 * r + 2 by omega,
      show 2 * r + 2 - 1 = 2 * r + 1 by omega]
  rw [hcongr, htsum]
  ring

end Section8BernoulliSeries

end Papers.arxiv_2310_12697
