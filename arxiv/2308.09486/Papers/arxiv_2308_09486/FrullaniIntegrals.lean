module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae san Kim, Hye Kyung Kim, Taekyun Kim,
   "New approach to $\lambda$-stirling numbers", arXiv:2308.09486,
   https://arxiv.org/abs/2308.09486. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09486.GeneratingFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frullani Integrals and Improper Rising-Factorial Integral Identities

Formalization of Equations (19)–(25), Theorem 6 (`eq26`), and Corollary 7 (`eq27`) of Kim, Kim,
and Kim, *New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`, Section 2): Frullani
integral evaluations, the alternating binomial logarithm limit, the improper integral of
$(x(x + \lambda)\cdots(x + k\lambda))^{-1}$ on $(a, \infty)$, and the resulting logarithmic series
for $(k a^k)^{-1}$ weighted by unsigned $\lambda$-Stirling numbers of the first kind.

## Main declarations

- `frullani_integral_eq`: Equations (19)–(20), Frullani's integral evaluation on $(0, \infty)$.
- `integrableOn_exp_sub_exp_div`, `integral_exp_sub_exp_div_eq_log`: Equation (21), exponential
  Frullani integral yielding $\log b$.
- `integrableOn_exp_div_mul_one_sub_exp_pow`, `sum_choose_neg_one_pow_log_eq_neg_integral`:
  Equation (22), integral representation of
  $\sum_{l=0}^k \binom{k}{l}(-1)^l \log(b + l\lambda)$.
- `one_sub_exp_pow_div_le`, `abs_integral_exp_div_mul_one_sub_exp_pow_le`,
  `tendsto_sum_choose_neg_one_pow_log_zero`: Equations (23)–(24), uniform tail bound and limit as
  $b \to \infty$.
- `integrableOn_inv_lambdaAscFactorial_succ`, `intervalIntegral_inv_lambdaAscFactorial_succ`,
  `integral_Ioi_inv_lambdaAscFactorial_succ`: Equation (25) and Theorem 6 (`eq26`), improper
  integral of $(x(x + \lambda)\cdots(x + k\lambda))^{-1}$ on $(a, \infty)$.
- `inv_mul_pow_hasSum_lambdaStirlingFirst_log`,
  `inv_mul_pow_hasSum_lambdaStirlingFirst_log_shift`,
  `inv_mul_pow_eq_tsum_lambdaStirlingFirst_log`: Corollary 7 (`eq27`), logarithmic series for
  $(k a^k)^{-1}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 2):

- `\label{eq19}`–`\label{eq20}`: `frullani_integral_eq`.
- `\label{eq21}`: `integrableOn_exp_sub_exp_div`, `integral_exp_sub_exp_div_eq_log`.
- `\label{eq22}`: `integrableOn_exp_div_mul_one_sub_exp_pow`,
  `sum_choose_neg_one_pow_log_eq_neg_integral`.
- `\label{eq23}`–`\label{eq24}`: `one_sub_exp_pow_div_le`,
  `abs_integral_exp_div_mul_one_sub_exp_pow_le`, `tendsto_sum_choose_neg_one_pow_log_zero`.
- `\label{eq25}` and Theorem 6: `integrableOn_inv_lambdaAscFactorial_succ`,
  `intervalIntegral_inv_lambdaAscFactorial_succ`, `integral_Ioi_inv_lambdaAscFactorial_succ`.
- Corollary 7: `inv_mul_pow_hasSum_lambdaStirlingFirst_log`,
  `inv_mul_pow_hasSum_lambdaStirlingFirst_log_shift`,
  `inv_mul_pow_eq_tsum_lambdaStirlingFirst_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09486

open Finset Filter MeasureTheory Topology

section FrullaniAndLimits

/-- **Equations (19)–(20)**: Frullani's integral evaluation on $(0, \infty)$:
for a locally integrable function $f$ on $(0, \infty)$ with limits $f(x) \to L$ as $x \to 0^+$
and $f(x) \to R$ as $x \to \infty$, and $a, b > 0$,
$\int_0^\infty \frac{f(ax) - f(bx)}{x}\,dx = (R - L)\log\frac{a}{b}$. -/
theorem frullani_integral_eq {f : ℝ → ℝ} {a b L R : ℝ}
    (hf : LocallyIntegrableOn f (Set.Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    (hint : IntegrableOn (fun x ↦ (f (a * x) - f (b * x)) / x) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), (f (a * x) - f (b * x)) / x = (R - L) * Real.log (a / b) := by
  have hfun : (fun x : ℝ ↦ (f (a * x) - f (b * x)) / x) =
      fun x : ℝ ↦ x⁻¹ • (f (a * x) - f (b * x)) := by
    ext x
    simp [div_eq_inv_mul]
  rw [hfun] at hint ⊢
  rw [Frullani.integral_Ioi_eq hf ha hb hL hR hint]
  have hlog : Real.log (b / a) = -Real.log (a / b) := by
    rw [← Real.log_inv, inv_div]
  simp only [smul_eq_mul, hlog]
  ring

/-- **Equation (21)** (integrability): For $b > 0$, the Frullani integrand
$x \mapsto \frac{e^{-x} - e^{-bx}}{x}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_sub_exp_div {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) - Real.exp (-b * x)) / x) (Set.Ioi 0) := by
  have h := ProbabilityTheory.frullani_integrableOn hb one_pos
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [mul_one]
  rw [show -x * b = -b * x by ring]

/-- **Equation (21)**: For $b > 0$,
$\int_0^\infty \frac{e^{-x} - e^{-bx}}{x}\,dx = \log b$. -/
theorem integral_exp_sub_exp_div_eq_log {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Real.exp (-b * x)) / x = Real.log b := by
  have hf : LocallyIntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hL : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hint : IntegrableOn (fun x : ℝ ↦ (Real.exp (-(1 * x)) - Real.exp (-(b * x))) / x)
      (Set.Ioi 0) := by
    simpa [one_mul, neg_mul] using integrableOn_exp_sub_exp_div hb
  have h := frullani_integral_eq hf one_pos hb hL hR hint
  simp only [one_mul, ← neg_mul, zero_sub, one_div, Real.log_inv, neg_one_mul, neg_neg] at h
  exact h

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x : ℝ ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
        fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ x in S, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
        fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_choose_neg_one_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * (-1 : ℝ) ^ l = 0 := by
  have h := add_pow (-1 : ℝ) 1 k
  have hk0 : k ≠ 0 := by omega
  rw [neg_add_cancel, zero_pow hk0] at h
  symm
  calc (0 : ℝ)
    _ = ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l * (1 : ℝ) ^ (k - l) * (k.choose l : ℝ) := h
    _ = ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * (-1 : ℝ) ^ l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [mul_comm]

private lemma sum_choose_neg_one_pow_frullani_eq (b lam x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ l *
          ((Real.exp (-x) - Real.exp (-(b + (l : ℝ) * lam) * x)) / x) =
      -((Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k) := by
  have hsplit : ∀ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ l *
        ((Real.exp (-x) - Real.exp (-(b + (l : ℝ) * lam) * x)) / x) =
      (k.choose l : ℝ) * (-1 : ℝ) ^ l * (Real.exp (-x) / x) -
        (Real.exp (-b * x) / x) *
          ((-Real.exp (-lam * x)) ^ l * (1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) := by
    intro l _
    have hexp : Real.exp (-(b + (l : ℝ) * lam) * x) =
        Real.exp (-b * x) * (Real.exp (-lam * x)) ^ l := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hexp, sub_div, mul_sub, one_pow, mul_one, neg_pow]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_choose_neg_one_pow_eq_zero hk, zero_mul, zero_sub, ← Finset.mul_sum,
    ← add_pow (-Real.exp (-lam * x)) 1 k]
  ring_nf

/-- **Equation (22)** (integrability): For $b, \lambda > 0$ and $k \ge 1$, the function
$x \mapsto \frac{e^{-bx}}{x}(1 - e^{-\lambda x})^k$ is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_div_mul_one_sub_exp_pow
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k)
      (Set.Ioi 0) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ l *
          ((Real.exp (-x) - Real.exp (-(b + (l : ℝ) * lam) * x)) / x))
      (Set.Ioi 0) := by
    refine integrableOn_finset_sum_aux (Finset.range (k + 1)) fun l _ ↦ ?_
    have hbl : 0 < b + (l : ℝ) * lam := by positivity
    exact (integrableOn_exp_sub_exp_div hbl).const_mul _
  have hneg := hsum.neg
  refine hneg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.neg_apply]
  rw [sum_choose_neg_one_pow_frullani_eq b lam x hk, neg_neg]

/-- **Equation (22)**: For $b, \lambda > 0$ and $k \ge 1$,
$\sum_{l=0}^k \binom{k}{l}(-1)^l \log(b + l\lambda) =
-\int_0^\infty \frac{e^{-bx}}{x}(1 - e^{-\lambda x})^k\,dx$. -/
theorem sum_choose_neg_one_pow_log_eq_neg_integral
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ l * Real.log (b + (l : ℝ) * lam) =
      -(∫ x in Set.Ioi (0 : ℝ), (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k) := by
  have hlog : ∀ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ l * Real.log (b + (l : ℝ) * lam) =
        ∫ x in Set.Ioi (0 : ℝ),
          (k.choose l : ℝ) * (-1 : ℝ) ^ l *
            ((Real.exp (-x) - Real.exp (-(b + (l : ℝ) * lam) * x)) / x) := by
    intro l _
    have hbl : 0 < b + (l : ℝ) * lam := by positivity
    rw [← integral_exp_sub_exp_div_eq_log hbl, integral_const_mul]
  rw [Finset.sum_congr rfl hlog]
  rw [← setIntegral_finset_sum_aux (Finset.range (k + 1)) fun l _ ↦ by
    have hbl : 0 < b + (l : ℝ) * lam := by positivity
    exact (integrableOn_exp_sub_exp_div hbl).const_mul _]
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  exact sum_choose_neg_one_pow_frullani_eq b lam x hk

/-- **Equation (23)** (pointwise bound): For $\lambda, x > 0$ and $k \ge 1$,
$\frac{(1 - e^{-\lambda x})^k}{x} \le \lambda$. -/
theorem one_sub_exp_pow_div_le {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    (1 - Real.exp (-lam * x)) ^ k / x ≤ lam := by
  have hexp_le : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-lam * x) := Real.exp_pos _
  have hbase_nn : 0 ≤ 1 - Real.exp (-lam * x) := sub_nonneg.mpr hexp_le
  have hbase_le : 1 - Real.exp (-lam * x) ≤ 1 := by linarith
  have hpow_le : (1 - Real.exp (-lam * x)) ^ k ≤ 1 - Real.exp (-lam * x) := by
    simpa only [pow_one] using pow_le_pow_of_le_one hbase_nn hbase_le hk
  have hexp_ge : -lam * x + 1 ≤ Real.exp (-lam * x) := Real.add_one_le_exp (-lam * x)
  have hnum_le : (1 - Real.exp (-lam * x)) ^ k ≤ lam * x := by linarith
  exact (div_le_iff₀ hx).mpr hnum_le

/-- **Equation (23)**: For $b, \lambda > 0$, $k \ge 1$, and any upper bound $M$ on
$\frac{(1 - e^{-\lambda x})^k}{x}$ for $x > 0$,
$\left|\int_0^\infty \frac{e^{-bx}}{x}(1 - e^{-\lambda x})^k\,dx\right| \le \frac{M}{b}$. -/
theorem abs_integral_exp_div_mul_one_sub_exp_pow_le
    {b lam M : ℝ} (hb : 0 < b) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k)
    (hM : ∀ x > 0, (1 - Real.exp (-lam * x)) ^ k / x ≤ M) :
    |∫ x in Set.Ioi (0 : ℝ), (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k| ≤ M / b := by
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k := by
    intro x hx
    have hx0 : 0 < x := hx
    have hexp_le : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbase_nn : 0 ≤ 1 - Real.exp (-lam * x) := sub_nonneg.mpr hexp_le
    positivity
  have hint_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k :=
    setIntegral_nonneg measurableSet_Ioi hnn
  rw [abs_of_nonneg hint_nn]
  have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * x)) (Set.Ioi 0) := by
    have h := ProbabilityTheory.integrableOn_rpow_mul_exp_neg_Ioi one_pos hb
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [mul_comm]
  have hexp_val : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x) = 1 / b := by
    have h := ProbabilityTheory.integral_rpow_mul_exp_neg_Ioi one_pos hb
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 : ℝ) - 1) * Real.exp (-x * b) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [mul_comm]
    rw [hcongr, Real.Gamma_one, mul_one, Real.rpow_neg_one, ← one_div] at h
    exact h
  have hle : ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k ≤
      ∫ x in Set.Ioi (0 : ℝ), M * Real.exp (-b * x) := by
    refine setIntegral_mono_on (integrableOn_exp_div_mul_one_sub_exp_pow hb hlam hk)
      (hexp_int.const_mul M) measurableSet_Ioi fun x hx ↦ ?_
    have hMx : (1 - Real.exp (-lam * x)) ^ k / x ≤ M := hM x hx
    have heq : (Real.exp (-b * x) / x) * (1 - Real.exp (-lam * x)) ^ k =
        ((1 - Real.exp (-lam * x)) ^ k / x) * Real.exp (-b * x) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hMx (Real.exp_pos _).le
  rw [integral_const_mul, hexp_val, mul_one_div] at hle
  exact hle

/-- **Equation (24)**: For $\lambda > 0$ and $k \ge 1$,
$\lim_{b \to \infty} \sum_{l=0}^k \binom{k}{l}(-1)^l \log(b + l\lambda) = 0$. -/
theorem tendsto_sum_choose_neg_one_pow_log_zero
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun b : ℝ ↦
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ l * Real.log (b + (l : ℝ) * lam))
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ b : ℝ in atTop,
      ‖∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ l * Real.log (b + (l : ℝ) * lam)‖ ≤ lam / b := by
    refine eventually_atTop.mpr ⟨1, fun b hb1 ↦ ?_⟩
    have hb : 0 < b := lt_of_lt_of_le one_pos hb1
    rw [Real.norm_eq_abs, sum_choose_neg_one_pow_log_eq_neg_integral hb hlam hk, abs_neg]
    exact abs_integral_exp_div_mul_one_sub_exp_pow_le hb hlam hk
      fun x hx ↦ one_sub_exp_pow_div_le hlam hx hk
  have hlim : Tendsto (fun b : ℝ ↦ lam / b) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero_norm' hbound hlim

end FrullaniAndLimits

section TheoremSixAndCorollarySeven

private lemma integrableOn_inv_pow_succ {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ 1 / x ^ (k + 1)) (Set.Ioi a) := by
  have hlt : -((k + 1 : ℕ) : ℝ) < -1 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    linarith
  have h := integrableOn_Ioi_rpow_of_lt hlt ha
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := lt_trans ha hx
  dsimp only
  rw [Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]

private lemma integral_Ioi_inv_pow_succ {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.Ioi a, 1 / x ^ (k + 1) = 1 / ((k : ℝ) * a ^ k) := by
  have hlt : -((k + 1 : ℕ) : ℝ) < -1 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    linarith
  have h := integral_Ioi_rpow_of_lt hlt ha
  have hcongr : ∫ x in Set.Ioi a, 1 / x ^ (k + 1) =
      ∫ x in Set.Ioi a, x ^ (-((k + 1 : ℕ) : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans ha hx
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
  rw [hcongr, h]
  have hexp : -((k + 1 : ℕ) : ℝ) + 1 = -(k : ℝ) := by push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hexp, Real.rpow_neg ha.le, Real.rpow_natCast]
  field_simp [hk_ne, ha.ne']

private lemma continuous_finset_prod_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x : ℝ ↦ ∏ i ∈ insert a s, f i x) =
        fun x : ℝ ↦ f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x : ℝ ↦ ∑ i ∈ insert c s, f i x) =
        fun x : ℝ ↦ f c x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert hc
    rw [hfun]
    exact (hf c (Finset.mem_insert_self c s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x : ℝ ↦ ∑ i ∈ insert c s, f i x) =
        fun x : ℝ ↦ f c x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert hc
    rw [hfun, Finset.sum_insert hc, intervalIntegral.integral_add
      (hf c (Finset.mem_insert_self c s))
      (intervalIntegrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Equation (25) / Theorem 6** (integrability): For $\lambda, a > 0$ and $k \ge 1$,
$x \mapsto \frac{1}{x(x + \lambda)\cdots(x + k\lambda)}$ is integrable on $(a, \infty)$. -/
theorem integrableOn_inv_lambdaAscFactorial_succ
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ 1 / lambdaAscFactorial lam x (k + 1)) (Set.Ioi a) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / lambdaAscFactorial lam x (k + 1)) (Set.Ioi a) := by
    have hprod : Continuous (fun x : ℝ ↦ lambdaAscFactorial lam x (k + 1)) := by
      have heq : (fun x : ℝ ↦ lambdaAscFactorial lam x (k + 1)) =
          fun x : ℝ ↦ ∏ j ∈ Finset.range (k + 1), (x + (j : ℝ) * lam) := by
        ext x; exact lambdaAscFactorial_def lam x (k + 1)
      rw [heq]
      exact continuous_finset_prod_aux _ fun j _ ↦ continuous_id.add continuous_const
    refine ContinuousOn.div continuousOn_const hprod.continuousOn fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans ha hx
    rw [lambdaAscFactorial_def]
    exact (Finset.prod_pos fun j _ ↦ by positivity).ne'
  refine (integrableOn_inv_pow_succ ha hk).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans ha hx
  have hprod_ge : x ^ (k + 1) ≤ lambdaAscFactorial lam x (k + 1) := by
    rw [lambdaAscFactorial_def]
    have hpow : x ^ (k + 1) = ∏ _j ∈ Finset.range (k + 1), x := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hx0.le) fun j _ ↦ by
      have hj : 0 ≤ (j : ℝ) * lam := by positivity
      linarith
  have hasc_pos : 0 < lambdaAscFactorial lam x (k + 1) :=
    lt_of_lt_of_le (pow_pos hx0 _) hprod_ge
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (pow_pos hx0 _) hprod_ge

/-- **Equation (25)** (finite-interval evaluation): For $\lambda, a > 0$, $a \le b$, and $k \ge 0$,
$\int_a^b \frac{1}{x(x + \lambda)\cdots(x + k\lambda)}\,dx =
\frac{\lambda^{-k}}{k!}\sum_{l=0}^k \binom{k}{l}(-1)^l(\log(b + l\lambda) - \log(a + l\lambda))$. -/
theorem intervalIntegral_inv_lambdaAscFactorial_succ
    {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∫ x in a..b, 1 / lambdaAscFactorial lam x (k + 1) =
      (lam ^ k)⁻¹ / (k.factorial : ℝ) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * (-1 : ℝ) ^ l *
            (Real.log (b + (l : ℝ) * lam) - Real.log (a + (l : ℝ) * lam)) := by
  have hcongr : ∫ x in a..b, 1 / lambdaAscFactorial lam x (k + 1) =
      ∫ x in a..b, ∑ l ∈ Finset.range (k + 1),
        partialFractionCoeff lam k l * (1 / (x + (l : ℝ) * lam)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    exact inv_lambdaAscFactorial_succ_eq_sum_partialFraction hlam.ne' k fun l _ ↦ by positivity
  rw [hcongr]
  have hint_term : ∀ l ∈ Finset.range (k + 1),
      IntervalIntegrable (fun x : ℝ ↦ partialFractionCoeff lam k l * (1 / (x + (l : ℝ) * lam)))
        volume a b := by
    intro l _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul (continuousOn_const.div
      (continuous_id.add continuous_const).continuousOn fun x hx ↦ ?_)
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    positivity
  rw [intervalIntegral_finset_sum_aux (Finset.range (k + 1)) hint_term]
  have hterm : ∀ l ∈ Finset.range (k + 1),
      ∫ x in a..b, partialFractionCoeff lam k l * (1 / (x + (l : ℝ) * lam)) =
        (lam ^ k)⁻¹ / (k.factorial : ℝ) *
          ((k.choose l : ℝ) * (-1 : ℝ) ^ l *
            (Real.log (b + (l : ℝ) * lam) - Real.log (a + (l : ℝ) * lam))) := by
    intro l _
    rw [intervalIntegral.integral_const_mul]
    have hlog : ∫ x in a..b, 1 / (x + (l : ℝ) * lam) =
        Real.log (b + (l : ℝ) * lam) - Real.log (a + (l : ℝ) * lam) := by
      have hderiv : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ ↦ Real.log (t + (l : ℝ) * lam)) (1 / (x + (l : ℝ) * lam)) x := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
        have hpos : x + (l : ℝ) * lam ≠ 0 := by positivity
        have h1 : HasDerivAt (fun t : ℝ ↦ t + (l : ℝ) * lam) 1 x :=
          (hasDerivAt_id x).add_const _
        simpa [one_div] using h1.log hpos
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ 1 / (x + (l : ℝ) * lam)) volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        refine continuousOn_const.div
          (continuous_id.add continuous_const).continuousOn fun x hx ↦ ?_
        have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
        positivity
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
    rw [hlog, partialFractionCoeff_def]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Theorem 6** (`eq26`): For $\lambda, a > 0$ and $k \ge 1$,
$\int_a^\infty \frac{1}{x(x + \lambda)\cdots(x + k\lambda)}\,dx =
\frac{\lambda^{-k}}{k!}\sum_{l=0}^k \binom{k}{l}(-1)^{l+1}\log(a + l\lambda)$. -/
theorem integral_Ioi_inv_lambdaAscFactorial_succ
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam x (k + 1) =
      (lam ^ k)⁻¹ / (k.factorial : ℝ) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (l : ℝ) * lam) := by
  have ht1 : Tendsto (fun b : ℝ ↦ ∫ x in a..b, 1 / lambdaAscFactorial lam x (k + 1)) atTop
      (𝓝 (∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam x (k + 1))) :=
    intervalIntegral_tendsto_integral_Ioi a
      (integrableOn_inv_lambdaAscFactorial_succ hlam ha hk) tendsto_id
  have hcongr : (fun b : ℝ ↦ ∫ x in a..b, 1 / lambdaAscFactorial lam x (k + 1)) =ᶠ[atTop]
      fun b : ℝ ↦ (lam ^ k)⁻¹ / (k.factorial : ℝ) *
        ((∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * (-1 : ℝ) ^ l * Real.log (b + (l : ℝ) * lam)) +
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (l : ℝ) * lam)) := by
    refine eventually_atTop.mpr ⟨a, fun b hab ↦ ?_⟩
    dsimp only
    rw [intervalIntegral_inv_lambdaAscFactorial_succ hlam ha hab k, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_succ]
    ring
  have ht2 : Tendsto (fun b : ℝ ↦ ∫ x in a..b, 1 / lambdaAscFactorial lam x (k + 1)) atTop
      (𝓝 ((lam ^ k)⁻¹ / (k.factorial : ℝ) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (l : ℝ) * lam))) := by
    rw [tendsto_congr' hcongr]
    simpa using tendsto_const_nhds.mul
      ((tendsto_sum_choose_neg_one_pow_log_zero hlam hk).add tendsto_const_nhds)
  exact tendsto_nhds_unique ht1 ht2

/-- **Corollary 7** (`eq27`): For $\lambda, a > 0$ and $k \ge 1$,
$\frac{1}{k a^k} = \sum_{n=k}^{\infty} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\frac{1}{n! \lambda^n} \sum_{l=0}^n \binom{n}{l}(-1)^{l+1}\log(a + l\lambda)$. -/
theorem inv_mul_pow_hasSum_lambdaStirlingFirst_log
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦
      lambdaStirlingFirst lam n k * (1 / ((n.factorial : ℝ) * lam ^ n)) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (l : ℝ) * lam))
      (1 / ((k : ℝ) * a ^ k)) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦
    lambdaStirlingFirst lam n k / lambdaAscFactorial lam x (n + 1)
  have hf_nn : ∀ n : ℕ, ∀ x ∈ Set.Ioi a, 0 ≤ f n x := by
    intro n x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hnum : 0 ≤ lambdaStirlingFirst lam n k := by
      rw [lambdaStirlingFirst_def]; positivity
    have hden : 0 < lambdaAscFactorial lam x (n + 1) := by
      rw [lambdaAscFactorial_def]; exact Finset.prod_pos fun j _ ↦ by positivity
    exact div_nonneg hnum hden.le
  have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Set.Ioi a) := by
    intro n
    by_cases hnk : n < k
    · have hzero : f n = 0 := by
        ext x
        simp [f, lambdaStirlingFirst_eq_zero_of_lt lam hnk]
      rw [hzero]
      exact integrableOn_zero
    · have hn1 : 1 ≤ n := by omega
      have hrew : f n = fun x : ℝ ↦
          lambdaStirlingFirst lam n k * (1 / lambdaAscFactorial lam x (n + 1)) := by
        ext x
        dsimp only [f]
        rw [div_eq_mul_one_div]
      rw [hrew]
      exact (integrableOn_inv_lambdaAscFactorial_succ hlam ha hn1).const_mul _
  have hf_meas : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (f n x))
      (volume.restrict (Set.Ioi a)) := fun n ↦
    (hf_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpoint : ∀ x ∈ Set.Ioi a,
      ENNReal.ofReal (1 / x ^ (k + 1)) = ∑' n : ℕ, ENNReal.ofReal (f n x) := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hhs := inv_pow_succ_hasSum_lambdaStirlingFirst hlam hx0 k
    rw [one_div_pow] at hhs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n x hx) hhs.summable, hhs.tsum_eq]
  have hlint_eq : ENNReal.ofReal (1 / ((k : ℝ) * a ^ k)) =
      ∑' n : ℕ, ENNReal.ofReal (∫ x in Set.Ioi a, f n x) := by
    have hlhs : ENNReal.ofReal (1 / ((k : ℝ) * a ^ k)) =
        ∫⁻ x in Set.Ioi a, ENNReal.ofReal (1 / x ^ (k + 1)) := by
      rw [← integral_Ioi_inv_pow_succ ha hk]
      refine ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_pow_succ ha hk) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans ha hx
      positivity
    have hcongr : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (1 / x ^ (k + 1)) =
        ∫⁻ x in Set.Ioi a, ∑' n : ℕ, ENNReal.ofReal (f n x) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hpoint x hx
    rw [hlhs, hcongr, lintegral_tsum hf_meas]
    refine tsum_congr fun n ↦ ?_
    symm
    refine ofReal_integral_eq_lintegral_ofReal (hf_int n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hf_nn n x hx
  have hI_nn : ∀ n : ℕ, 0 ≤ ∫ x in Set.Ioi a, f n x := fun n ↦
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hf_nn n x hx
  have hI_summable : Summable (fun n : ℕ ↦ ∫ x in Set.Ioi a, f n x) := by
    refine summable_of_sum_le (c := 1 / ((k : ℝ) * a ^ k)) hI_nn fun s ↦ ?_
    have hle : ENNReal.ofReal (∑ n ∈ s, ∫ x in Set.Ioi a, f n x) ≤
        ENNReal.ofReal (1 / ((k : ℝ) * a ^ k)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hI_nn n, hlint_eq]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hI_tsum : ∑' n : ℕ, ∫ x in Set.Ioi a, f n x = 1 / ((k : ℝ) * a ^ k) := by
    have heq : ENNReal.ofReal (∑' n : ℕ, ∫ x in Set.Ioi a, f n x) =
        ENNReal.ofReal (1 / ((k : ℝ) * a ^ k)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hI_nn hI_summable, ← hlint_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hI_nn) (by positivity)).mp heq
  have hI_hasSum : HasSum (fun n : ℕ ↦ ∫ x in Set.Ioi a, f n x) (1 / ((k : ℝ) * a ^ k)) :=
    hI_tsum ▸ hI_summable.hasSum
  refine hI_hasSum.congr_fun fun n ↦ ?_
  by_cases hnk : n < k
  · have hzero : lambdaStirlingFirst lam n k = 0 := lambdaStirlingFirst_eq_zero_of_lt lam hnk
    simp [f, hzero]
  · have hn1 : 1 ≤ n := by omega
    have hrew : (∫ x in Set.Ioi a, f n x) =
        lambdaStirlingFirst lam n k * ∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam x (n + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [f]
      rw [div_eq_mul_one_div]
    rw [hrew, integral_Ioi_inv_lambdaAscFactorial_succ hlam ha hn1]
    simp only [mul_inv, div_eq_mul_inv]
    ring

/-- **Corollary 7** (`eq27`, shifted form $\sum_{m=0}^\infty$ starting at $n = k$). -/
theorem inv_mul_pow_hasSum_lambdaStirlingFirst_log_shift
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦
      lambdaStirlingFirst lam (m + k) k * (1 / (((m + k).factorial : ℝ) * lam ^ (m + k))) *
        ∑ l ∈ Finset.range (m + k + 1),
          ((m + k).choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (l : ℝ) * lam))
      (1 / ((k : ℝ) * a ^ k)) := by
  refine (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_mul_pow_hasSum_lambdaStirlingFirst_log hlam ha hk)
  have hnk : n < k := by
    by_contra hge
    push Not at hge
    exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
  simp [lambdaStirlingFirst_eq_zero_of_lt lam hnk]

/-- **Corollary 7** (`eq27`, `tsum` form). -/
theorem inv_mul_pow_eq_tsum_lambdaStirlingFirst_log
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) * a ^ k) =
      ∑' n : ℕ, lambdaStirlingFirst lam n k * (1 / ((n.factorial : ℝ) * lam ^ n)) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (l : ℝ) * lam) :=
  (inv_mul_pow_hasSum_lambdaStirlingFirst_log hlam ha hk).tsum_eq.symm

end TheoremSixAndCorollarySeven

end Papers.arxiv_2308_09486
