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

public import Papers.arxiv_2308_09486.FrullaniIntegrals
public import Papers.arxiv_2308_09486.RStirlingSeries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Improper Integrals and $\lambda$-$r$-Stirling Series (`arXiv:2308.09486v1`, Section 3)

This file formalizes Equations (35)–(36) and Theorem 11 of Dae San Kim, Hye Kyung Kim, and
Taekyun Kim, *New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`).

## Main results

- `integrableOn_inv_lambdaAscFactorial_add_succ`,
  `integral_Ioi_inv_lambdaAscFactorial_add_succ` (Equation `(35)` and Theorem 11, first
  identity): for $\lambda, a > 0$, $r \in \mathbb{N}$, and $k \ge 1$,
  $$\int_a^\infty \frac{1}{(x+r)(x+r+\lambda)\cdots(x+r+k\lambda)}\,dx
    = \frac{1}{k!\lambda^k}\sum_{l=0}^k \binom{k}{l}(-1)^{l+1}\log(a + r + l\lambda).$$
- `inv_mul_pow_hasSum_lambdaRStirlingFirst_log`,
  `inv_mul_pow_hasSum_lambdaRStirlingFirst_log_shift`,
  `inv_mul_pow_eq_tsum_lambdaRStirlingFirst_log` (Equation `(36)` and Theorem 11, second
  identity): term-by-term integration of Corollary 9 via Tonelli's theorem gives
  $$\frac{1}{k a^k} = \sum_{n=k}^\infty \genfrac{[}{]}{0pt}{}{n+r}{k+r}_{r,\lambda}
    \frac{1}{n!\lambda^n}\sum_{l=0}^n \binom{n}{l}(-1)^{l+1}\log(a + r + l\lambda).$$

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 3):

- `\label{eq35}` and Theorem 11 (first identity): `integrableOn_inv_lambdaAscFactorial_add_succ`,
  `integral_Ioi_inv_lambdaAscFactorial_add_succ`.
- `\label{eq36}` and Theorem 11 (second identity): `inv_mul_pow_hasSum_lambdaRStirlingFirst_log`,
  `inv_mul_pow_hasSum_lambdaRStirlingFirst_log_shift`,
  `inv_mul_pow_eq_tsum_lambdaRStirlingFirst_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09486

open Finset Filter MeasureTheory Topology

section TheoremEleven

private lemma integrableOn_inv_pow_succ_aux {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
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

private lemma integral_Ioi_inv_pow_succ_aux {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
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

/-- **Equation (35) / Theorem 11** (integrability): For $\lambda, a > 0$, $r \in \mathbb{N}$,
and $k \ge 1$, the shifted reciprocal rising factorial
$x \mapsto \frac{1}{(x + r)(x + r + \lambda)\cdots(x + r + k\lambda)}$ is integrable on
$(a, \infty)$. -/
theorem integrableOn_inv_lambdaAscFactorial_add_succ
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1)) (Set.Ioi a) := by
  have hcont :
      ContinuousOn (fun x : ℝ ↦ 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1)) (Set.Ioi a) := by
    have hprod : Continuous (fun x : ℝ ↦ lambdaAscFactorial lam (x + (r : ℝ)) (k + 1)) := by
      have heq : (fun x : ℝ ↦ lambdaAscFactorial lam (x + (r : ℝ)) (k + 1)) =
          fun x : ℝ ↦ ∏ j ∈ Finset.range (k + 1), (x + (r : ℝ) + (j : ℝ) * lam) := by
        ext x; exact lambdaAscFactorial_def lam (x + (r : ℝ)) (k + 1)
      rw [heq]
      fun_prop
    refine ContinuousOn.div continuousOn_const hprod.continuousOn fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans ha hx
    rw [lambdaAscFactorial_def]
    exact (Finset.prod_pos fun j _ ↦ by positivity).ne'
  refine (integrableOn_inv_pow_succ_aux ha hk).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans ha hx
  have hprod_ge : x ^ (k + 1) ≤ lambdaAscFactorial lam (x + (r : ℝ)) (k + 1) := by
    rw [lambdaAscFactorial_def]
    have hpow : x ^ (k + 1) = ∏ _j ∈ Finset.range (k + 1), x := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hx0.le) fun j _ ↦ by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hj : 0 ≤ (j : ℝ) * lam := by positivity
      linarith
  have hasc_pos : 0 < lambdaAscFactorial lam (x + (r : ℝ)) (k + 1) :=
    lt_of_lt_of_le (pow_pos hx0 _) hprod_ge
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (pow_pos hx0 _) hprod_ge

/-- **Equation (35) and Theorem 11** (first identity): For $\lambda, a > 0$, $r \in \mathbb{N}$,
and $k \ge 1$,
$\int_a^\infty \frac{1}{(x + r)(x + r + \lambda)\cdots(x + r + k\lambda)}\,dx =
\frac{1}{k! \lambda^k}\sum_{l=0}^k \binom{k}{l}(-1)^{l+1}\log(a + r + l\lambda)$. -/
theorem integral_Ioi_inv_lambdaAscFactorial_add_succ
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1) =
      (1 / (k.factorial : ℝ)) * (1 / lam ^ k) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (r : ℝ) + (l : ℝ) * lam) := by
  have har : 0 < a + (r : ℝ) := by positivity
  have ht1 : Tendsto (fun b : ℝ ↦ ∫ x in a..b, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1))
      atTop (𝓝 (∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1))) :=
    intervalIntegral_tendsto_integral_Ioi a
      (integrableOn_inv_lambdaAscFactorial_add_succ hlam ha r hk) tendsto_id
  have ht2 : Tendsto (fun b : ℝ ↦ ∫ x in a..b, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1))
      atTop (𝓝 (∫ y in Set.Ioi (a + (r : ℝ)), 1 / lambdaAscFactorial lam y (k + 1))) := by
    have heq : (fun b : ℝ ↦ ∫ x in a..b, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1)) =
        fun b : ℝ ↦ ∫ y in (a + (r : ℝ))..(b + (r : ℝ)), 1 / lambdaAscFactorial lam y (k + 1) := by
      ext b
      exact intervalIntegral.integral_comp_add_right
        (fun y : ℝ ↦ 1 / lambdaAscFactorial lam y (k + 1)) (r : ℝ)
    rw [heq]
    exact intervalIntegral_tendsto_integral_Ioi (a + (r : ℝ))
      (integrableOn_inv_lambdaAscFactorial_succ hlam har hk)
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hshift :
      ∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (k + 1) =
        ∫ y in Set.Ioi (a + (r : ℝ)), 1 / lambdaAscFactorial lam y (k + 1) :=
    tendsto_nhds_unique ht1 ht2
  rw [hshift, integral_Ioi_inv_lambdaAscFactorial_succ hlam har hk]
  simp only [div_eq_mul_inv]
  ring

/-- **Equation (36) and Theorem 11** (second identity): For $\lambda, a > 0$, $r \in \mathbb{N}$,
and $k \ge 1$,
$\frac{1}{k a^k} = \sum_{n=k}^{\infty} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}
\frac{1}{n! \lambda^n} \sum_{l=0}^n \binom{n}{l}(-1)^{l+1}\log(a + r + l\lambda)$. -/
theorem inv_mul_pow_hasSum_lambdaRStirlingFirst_log
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦
      lambdaRStirlingFirst lam r n k * (1 / ((n.factorial : ℝ) * lam ^ n)) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (r : ℝ) + (l : ℝ) * lam))
      (1 / ((k : ℝ) * a ^ k)) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦
    lambdaRStirlingFirst lam r n k / lambdaAscFactorial lam (x + (r : ℝ)) (n + 1)
  have hf_nn : ∀ n : ℕ, ∀ x ∈ Set.Ioi a, 0 ≤ f n x := by
    intro n x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hnum : 0 ≤ lambdaRStirlingFirst lam r n k := lambdaRStirlingFirst_nonneg hlam.le r n k
    have hden : 0 < lambdaAscFactorial lam (x + (r : ℝ)) (n + 1) := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_pos fun j _ ↦ by positivity
    exact div_nonneg hnum hden.le
  have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Set.Ioi a) := by
    intro n
    by_cases hnk : n < k
    · have hzero : f n = 0 := by
        ext x
        simp [f, lambdaRStirlingFirst_eq_zero_of_lt lam r hnk]
      rw [hzero]
      exact integrableOn_zero
    · have hn1 : 1 ≤ n := by omega
      have hrew : f n = fun x : ℝ ↦
          lambdaRStirlingFirst lam r n k * (1 / lambdaAscFactorial lam (x + (r : ℝ)) (n + 1)) := by
        ext x
        dsimp only [f]
        rw [div_eq_mul_one_div]
      rw [hrew]
      exact (integrableOn_inv_lambdaAscFactorial_add_succ hlam ha r hn1).const_mul _
  have hf_meas : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (f n x))
      (volume.restrict (Set.Ioi a)) := fun n ↦
    (hf_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpoint : ∀ x ∈ Set.Ioi a,
      ENNReal.ofReal (1 / x ^ (k + 1)) = ∑' n : ℕ, ENNReal.ofReal (f n x) := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hhs := inv_pow_succ_hasSum_lambdaRStirlingFirst hlam hx0 r k
    rw [one_div_pow] at hhs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n x hx) hhs.summable, hhs.tsum_eq]
  have hlint_eq : ENNReal.ofReal (1 / ((k : ℝ) * a ^ k)) =
      ∑' n : ℕ, ENNReal.ofReal (∫ x in Set.Ioi a, f n x) := by
    have hlhs : ENNReal.ofReal (1 / ((k : ℝ) * a ^ k)) =
        ∫⁻ x in Set.Ioi a, ENNReal.ofReal (1 / x ^ (k + 1)) := by
      rw [← integral_Ioi_inv_pow_succ_aux ha hk]
      refine ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_pow_succ_aux ha hk) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans ha hx
      positivity
    have hcongr : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (1 / x ^ (k + 1)) =
        ∫⁻ x in Set.Ioi a, ∑' n : ℕ, ENNReal.ofReal (f n x) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hpoint x hx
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
  · have hzero : lambdaRStirlingFirst lam r n k = 0 :=
      lambdaRStirlingFirst_eq_zero_of_lt lam r hnk
    simp [f, hzero]
  · have hn1 : 1 ≤ n := by omega
    have hrew : (∫ x in Set.Ioi a, f n x) =
        lambdaRStirlingFirst lam r n k *
          ∫ x in Set.Ioi a, 1 / lambdaAscFactorial lam (x + (r : ℝ)) (n + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [f]
      rw [div_eq_mul_one_div]
    rw [hrew, integral_Ioi_inv_lambdaAscFactorial_add_succ hlam ha r hn1]
    simp only [mul_inv, div_eq_mul_inv]
    ring

/-- **Equation (36) and Theorem 11** (second identity, shifted form $\sum_{m=0}^\infty$
starting at $n = k$). -/
theorem inv_mul_pow_hasSum_lambdaRStirlingFirst_log_shift
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦
      lambdaRStirlingFirst lam r (m + k) k * (1 / (((m + k).factorial : ℝ) * lam ^ (m + k))) *
        ∑ l ∈ Finset.range (m + k + 1),
          ((m + k).choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (r : ℝ) + (l : ℝ) * lam))
      (1 / ((k : ℝ) * a ^ k)) := by
  refine (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_mul_pow_hasSum_lambdaRStirlingFirst_log hlam ha r hk)
  have hnk : n < k := by
    by_contra hge
    push Not at hge
    exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
  simp [lambdaRStirlingFirst_eq_zero_of_lt lam r hnk]

/-- **Equation (36) and Theorem 11** (second identity, `tsum` form). -/
theorem inv_mul_pow_eq_tsum_lambdaRStirlingFirst_log
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) * a ^ k) =
      ∑' n : ℕ, lambdaRStirlingFirst lam r n k * (1 / ((n.factorial : ℝ) * lam ^ n)) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * Real.log (a + (r : ℝ) + (l : ℝ) * lam) :=
  (inv_mul_pow_hasSum_lambdaRStirlingFirst_log hlam ha r hk).tsum_eq.symm

end TheoremEleven

end Papers.arxiv_2308_09486
