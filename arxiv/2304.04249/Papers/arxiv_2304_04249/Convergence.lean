module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2304_04249.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.SubGaussian

/-!
# Convergent Estimators of Variance of a Spatial Mean: Convergence Analysis

This module formalizes Section 2.1 of Ashwin K Seshadri, *"Convergent estimators of variance of a
spatial mean in the presence of missing observations"* (`arXiv:2304.04249v1`), establishing the
analytic, probabilistic, and measure-theoretic convergence theory for the Taylor expansion of the
spatial mean $r = R / S$.

## Main declarations

- **Bivariate Taylor expansion of `ratioMap`**:
  `iteratedDeriv_directional_ratioMap`, `iteratedFDeriv_ratioMap_apply`,
  `iteratedDeriv_partial_ratioMap`, `taylor_binomial_sum_ratioMap`,
  `hasSum_taylorTermA`, `hasSum_taylorTermB`, `hasSum_taylorTermC`,
  `tsum_taylorTermA_add_taylorTermB`, `summable_abs_taylorTermA`, `tsum_abs_taylorTermA`,
  `summable_abs_taylorTermB`, `tsum_abs_taylorTermB`, `summable_abs_taylorTermC`, and
  `tsum_abs_taylorTermC_le`.
- **Ratio test and the $\alpha > 1/2$ condition**:
  `ratio_abs_taylorTermA`, `ratio_abs_taylorTermB`, `one_sub_div_lt_one_iff`,
  `abs_sub_div_lt_one_of_one_half_lt`, and `abs_sub_div_le_uniform_bound`.
- **Cauchy product and Mertens' theorem**:
  `cauchyTerm`, `tendsto_sum_range_cauchyTerm_of_summable_abs_left`,
  `hasSum_cauchyTerm_of_summable_abs_left`, `summable_abs_cauchyTerm_self`, and
  `hasSum_cauchyTerm_taylorTermC`.
- **Hoeffding tail bounds and binomial concentration**:
  `measureReal_sum_sub_ge_le_hoeffding`, `measureReal_weightedDenominator_ge_two_mul_integral`,
  `measureReal_weightedDenominator_sub_ge`, `measureReal_weightedDenominator_uniformWeight_ge`,
  `integral_weightedDenominator_uniformWeight`, `variance_weightedDenominator`,
  `variance_weightedDenominator_uniformWeight`, and `standardized_deviation_uniformWeight`.
- **Dominated convergence for $\mathbf{E}[f]$, $\mathbf{E}[f^2]$, and $\mathrm{Var}(f)$**:
  `tendsto_integral_taylor_partialSum_of_ae_bound`, `memLp_weightedNumerator`,
  `memLp_spatialMean`, `tendsto_integral_taylor_spatialMean`,
  `tendsto_integral_sq_taylor_spatialMean`, `tendsto_integral_cauchy_spatialMean`,
  `tendsto_variance_taylor_spatialMean`, `variance_spatialMean_eq_sub`,
  `variance_spatialMean_le_integral_sq`, `tendsto_integral_taylor_of_pos_bound`,
  `tendsto_integral_taylor_of_Ioc_one_half_lt`, and `tendsto_taylor_spatialMean_cond`.

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`), Section 2.1:
  - Eqs. (2)–(4) (lines 171–188): bivariate Taylor expansion and `hasSum_*`.
  - Eq. (5) (lines 189–196): `cauchyTerm`, Mertens' theorem, and square expansion.
  - Eqs. (6)–(9), Eqs. (11)–(12) (lines 197–223, 262–273):
    triangle bound, geometric majorants, ratio test, and $\alpha > 1/2$ criterion.
  - Eq. (10) (lines 225–260): Hoeffding inequality for `weightedDenominator`, uniform
    weights bound, binomial mean/variance, and standardized deviation.
  - Eq. (13) (lines 275–288): dominated convergence of partial sums for
    $\mathbf{E}[f]$, $\mathbf{E}[f^2]$, Cauchy product partial sums, and $\sigma_f^2$.

## Formalization Notes

- Under the unconditional product measure $\mu$ with $\alpha < 1$, the zero-denominator event
  $\{S = 0\}$ has positive probability $(1 - \alpha)^N$, on which Lean's totalization sets
  `spatialMean = 0 / 0 = 0` (matching `taylorTermC = 0`). The manuscript (line 217) precludes
  $S = 0$ by conditioning on at least one reported observation; `tendsto_taylor_spatialMean_cond`
  and `tendsto_integral_taylor_of_Ioc_one_half_lt` establish the full convergence package in that
  strictly positive denominator regime.
-/

public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Finset NNReal Topology Nat

/-! ### Bivariate Taylor derivatives and series of the ratio map -/

section RatioMapTaylor

private theorem contDiffOn_ratioMap :
    ContDiffOn ℝ ⊤ ratioMap {p : ℝ × ℝ | p.2 ≠ 0} := by
  simp_rw [ratioMap_def]
  exact contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn fun _ hp ↦ hp

private theorem iteratedDeriv_inv_linear (mS dS : ℝ) (k : ℕ) :
    ∀ t : ℝ, mS + dS * t ≠ 0 →
      iteratedDeriv k (fun u ↦ (mS + dS * u)⁻¹) t =
        (-1 : ℝ) ^ k * (k ! : ℝ) * dS ^ k / (mS + dS * t) ^ (k + 1) := by
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    have hopen : IsOpen {u : ℝ | mS + dS * u ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hev : (iteratedDeriv k fun u ↦ (mS + dS * u)⁻¹) =ᶠ[𝓝 t]
        (fun u ↦ (-1 : ℝ) ^ k * (k ! : ℝ) * dS ^ k / (mS + dS * u) ^ (k + 1)) := by
      filter_upwards [hopen.mem_nhds ht] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hlin : HasDerivAt (fun u ↦ mS + dS * u) dS t := by
      simpa using ((hasDerivAt_id t).const_mul dS).const_add mS
    have hpow : HasDerivAt (fun u ↦ (mS + dS * u) ^ (k + 1))
        ((k + 1 : ℝ) * (mS + dS * t) ^ k * dS) t := by
      simpa using hlin.fun_pow (k + 1)
    have hinv : HasDerivAt (fun u ↦ ((mS + dS * u) ^ (k + 1))⁻¹)
        (-((k + 1 : ℝ) * (mS + dS * t) ^ k * dS) / ((mS + dS * t) ^ (k + 1)) ^ 2) t :=
      hpow.inv (pow_ne_zero (k + 1) ht)
    have hderiv := hinv.const_mul ((-1 : ℝ) ^ k * (k ! : ℝ) * dS ^ k)
    have hfun : (fun u ↦ (-1 : ℝ) ^ k * (k ! : ℝ) * dS ^ k / (mS + dS * u) ^ (k + 1)) =
        (fun u ↦ ((-1 : ℝ) ^ k * (k ! : ℝ) * dS ^ k) * ((mS + dS * u) ^ (k + 1))⁻¹) := by
      ext u; rw [div_eq_mul_inv]
    rw [hfun, hderiv.deriv]
    have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow_ne : mS + dS * t ≠ 0 := ht
    field_simp [hpow_ne]
    rw [hfac]
    ring

private theorem iteratedDeriv_inv_at {S : ℝ} (hS : S ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ ↦ y⁻¹) S = (-1 : ℝ) ^ k * (k ! : ℝ) / S ^ (k + 1) := by
  have h := iteratedDeriv_inv_linear 0 1 k S (by simpa using hS)
  simpa using h

/-- Directional $n$-th derivative of `ratioMap` along $t \mapsto (m_R + t (R - m_R),
m_S + t (S - m_S))$ at $t = 0$, matching the $n$-th Taylor term $a_{n-1} + b_n$ for $n \ge 1$. -/
theorem iteratedDeriv_directional_ratioMap {mR mS R S : ℝ} (hmS : mS ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ)⁻¹ *
        iteratedDeriv n (fun t : ℝ ↦ ratioMap (mR + t * (R - mR), mS + t * (S - mS))) 0 =
      taylorTermA mR mS R S (n - 1) + taylorTermB mR mS S n := by
  set dR : ℝ := R - mR
  set dS : ℝ := S - mS
  set h : ℝ → ℝ := fun t ↦ (mS + dS * t)⁻¹
  have hopen : IsOpen {t : ℝ | mS + dS * t ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hh_cont : ContDiffAt ℝ ⊤ h 0 := by
    refine ContDiffAt.inv ?_ (by simpa using hmS)
    exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hev : (fun t : ℝ ↦ ratioMap (mR + t * dR, mS + t * dS)) =ᶠ[𝓝 0]
      (fun t ↦ mR * h t + dR * (t * h t)) := by
    filter_upwards [hopen.mem_nhds (by simpa using hmS)] with t ht
    simp only [ratioMap_apply, h]
    rw [mul_comm t dS]
    field_simp [ht]
  rw [hev.iteratedDeriv_eq n]
  have hh_n : ContDiffAt ℝ n h 0 := hh_cont.of_le le_top
  have hterm1 : ContDiffAt ℝ n (fun t ↦ mR * h t) 0 := contDiffAt_const.mul hh_n
  have hterm2 : ContDiffAt ℝ n (fun t ↦ dR * (t * h t)) 0 :=
    contDiffAt_const.mul (contDiffAt_id.mul hh_n)
  rw [iteratedDeriv_fun_add hterm1 hterm2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]
  have hid_mul : iteratedDeriv n (fun t ↦ t * h t) 0 =
      (n : ℝ) * iteratedDeriv (n - 1) h 0 := by
    rw [iteratedDeriv_fun_mul (f := fun t : ℝ ↦ t) (g := h) contDiffAt_id hh_n]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t) 0 * iteratedDeriv (n - i) h 0 =
        (n.choose 1 : ℝ) * iteratedDeriv 1 (fun t : ℝ ↦ t) 0 * iteratedDeriv (n - 1) h 0 := by
      refine Finset.sum_eq_single 1 ?_ ?_
      · intro i _ hi
        rw [iteratedDeriv_fun_id_zero, ite_eq_right_iff.mpr fun h1 ↦ (hi h1).elim]
        ring
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by lia))
    simpa [Nat.choose_one_right, iteratedDeriv_fun_id_zero] using hsum
  rw [hid_mul, iteratedDeriv_inv_linear mS dS n 0 (by simpa using hmS),
    iteratedDeriv_inv_linear mS dS (n - 1) 0 (by simpa using hmS)]
  simp only [mul_zero, add_zero]
  have hnp : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hfac : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    rw [← Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hn), Nat.cast_mul]
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [taylorTermA_apply, taylorTermB_apply, hnp, one_div, inv_pow, mul_add]
  have hpart1 : (n ! : ℝ)⁻¹ * (mR * ((-1 : ℝ) ^ n * (n ! : ℝ) * dS ^ n / mS ^ (n + 1))) =
      (-1 : ℝ) ^ n * (mR / mS ^ (n + 1)) * dS ^ n := by
    field_simp [hfac_ne]
  have hpart2 : (n ! : ℝ)⁻¹ *
      (dR * ((n : ℝ) * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) * dS ^ (n - 1) / mS ^ n))) =
      (-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * dR * dS ^ (n - 1) := by
    have hrhs : (n : ℝ) * ((n - 1)! : ℝ) = (n ! : ℝ) := hfac.symm
    calc
      (n ! : ℝ)⁻¹ *
          (dR * ((n : ℝ) * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) * dS ^ (n - 1) / mS ^ n)))
          = (n ! : ℝ)⁻¹ * ((n : ℝ) * ((n - 1)! : ℝ)) *
              ((-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * dR * dS ^ (n - 1)) := by ring
      _ = (n ! : ℝ)⁻¹ * (n ! : ℝ) *
              ((-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * dR * dS ^ (n - 1)) := by rw [hrhs]
      _ = (-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * dR * dS ^ (n - 1) := by
          rw [inv_mul_cancel₀ hfac_ne, one_mul]
  rw [hpart1, hpart2, add_comm]

/-- Iterated Fréchet Taylor term of `ratioMap` at $(m_R, m_S)$ evaluated along the increment
$(R - m_R, S - m_S)$, matching $a_{n-1} + b_n$ for every $n \ge 1$. -/
theorem iteratedFDeriv_ratioMap_apply {mR mS R S : ℝ} (hmS : mS ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ)⁻¹ *
        iteratedFDeriv ℝ n ratioMap (mR, mS) (fun _ : Fin n ↦ (R - mR, S - mS)) =
      taylorTermA mR mS R S (n - 1) + taylorTermB mR mS S n := by
  let v : ℝ × ℝ := (R - mR, S - mS)
  let g : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let f : ℝ × ℝ → ℝ := fun y ↦ ratioMap ((mR, mS) + y)
  let s : Set (ℝ × ℝ) := {y | ((mR, mS) + y).2 ≠ 0}
  have hs_open : IsOpen s :=
    isOpen_ne.preimage (continuous_snd.comp (continuous_const.add continuous_id))
  have hgs_open : IsOpen (g ⁻¹' s) := hs_open.preimage g.continuous
  have hf_cd : ContDiffOn ℝ n f s :=
    (contDiffOn_ratioMap.of_le le_top).comp (contDiff_const.add contDiff_id).contDiffOn
      fun _ hy ↦ hy
  have hcomp := g.iteratedFDerivWithin_comp_right hf_cd hs_open.uniqueDiffOn
    hgs_open.uniqueDiffOn (x := (0 : ℝ)) (by simp [s, g, hmS]) le_rfl
  have h_eval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ ↦
    M (fun _ : Fin n ↦ (1 : ℝ))) hcomp
  have hg1 : g 1 = v := by simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  have hfg_eq : (f ∘ g) =
      fun t : ℝ ↦ ratioMap (mR + t * (R - mR), mS + t * (S - mS)) := by
    ext t
    simp [f, g, v, Prod.smul_mk]
  have hlhs : iteratedFDerivWithin ℝ n (f ∘ g) (g ⁻¹' s) 0 (fun _ : Fin n ↦ (1 : ℝ)) =
      iteratedDeriv n (fun t : ℝ ↦ ratioMap (mR + t * (R - mR), mS + t * (S - mS))) 0 := by
    have hfg_cd : ContDiffAt ℝ n (f ∘ g) 0 :=
      (hf_cd.comp_continuousLinearMap g).contDiffAt (hgs_open.mem_nhds (by simp [s, g, hmS]))
    rw [← iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv hgs_open.uniqueDiffOn hfg_cd (by simp [s, g, hmS]),
      hfg_eq]
  have hrhs : (iteratedFDerivWithin ℝ n f s (g 0)).compContinuousLinearMap (fun _ ↦ g)
      (fun _ : Fin n ↦ (1 : ℝ)) =
      iteratedFDeriv ℝ n ratioMap (mR, mS) (fun _ : Fin n ↦ v) := by
    have hf_at : ContDiffAt ℝ n f 0 := hf_cd.contDiffAt (hs_open.mem_nhds (by simp [s, hmS]))
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hg1, hg0]
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs_open.uniqueDiffOn hf_at (by simp [s, hmS])]
    have hshift : iteratedFDeriv ℝ n (fun y ↦ ratioMap ((mR, mS) + y)) 0 =
        iteratedFDeriv ℝ n ratioMap ((mR, mS) + 0) :=
      iteratedFDeriv_comp_add_left n (mR, mS) 0
    simp only [add_zero] at hshift
    rw [hshift]
  rw [hlhs, hrhs] at h_eval
  rw [← h_eval]
  exact iteratedDeriv_directional_ratioMap hmS hn

/-- Mixed partial derivative $\frac{\partial^n f}{\partial R^{n-k} \partial S^k}(R, S)$ of
`ratioMap` at any point $(R, S)$ with $S \neq 0$: it vanishes for $k < n - 1$, equals
$(-1)^{n-1} (n-1)! / S^n$ when $k = n - 1$, and equals $(-1)^n n! R / S^{n+1}$ when $k = n$. -/
theorem iteratedDeriv_partial_ratioMap {n k : ℕ} (hk : k ≤ n) (R : ℝ) {S : ℝ} (hS : S ≠ 0) :
    iteratedDeriv (n - k) (fun R' ↦ iteratedDeriv k (fun S' ↦ ratioMap (R', S')) S) R =
      if k = n then (-1 : ℝ) ^ n * (n ! : ℝ) * R / S ^ (n + 1)
      else if k = n - 1 then (-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) / S ^ n
      else 0 := by
  have hk_inner : ∀ R' : ℝ, iteratedDeriv k (fun S' ↦ ratioMap (R', S')) S =
      R' * ((-1 : ℝ) ^ k * (k ! : ℝ) / S ^ (k + 1)) := by
    intro R'
    simp_rw [ratioMap_apply, div_eq_mul_inv]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_at hS k]
    ring
  simp_rw [hk_inner, iteratedDeriv_mul_const_field, iteratedDeriv_fun_id]
  by_cases hkn : k = n
  · subst hkn
    simp only [Nat.sub_self, ↓reduceIte]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
    by_cases hk1 : k = n - 1
    · have hsub : n - k = 1 := by lia
      have hns : n - 1 + 1 = n := by lia
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk1).elim, hsub]
      simp [hk1, hns]
    · have hsub0 : n - k ≠ 0 := by lia
      have hsub1 : n - k ≠ 1 := by lia
      rw [ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hsub0 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hsub1 h).elim]
      ring

/-- Explicit binomial partial-derivative sum for the $n$-th Taylor term ($n \ge 1$) of
`ratioMap` around $(m_R, m_S)$ with $m_S \neq 0$. -/
theorem taylor_binomial_sum_ratioMap {mR mS R S : ℝ} (hmS : mS ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        iteratedDeriv (n - k) (fun R' ↦ iteratedDeriv k (fun S' ↦ ratioMap (R', S')) mS) mR *
          (R - mR) ^ (n - k) * (S - mS) ^ k =
      taylorTermA mR mS R S (n - 1) + taylorTermB mR mS S n := by
  have hsum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      iteratedDeriv (n - k) (fun R' ↦ iteratedDeriv k (fun S' ↦ ratioMap (R', S')) mS) mR *
        (R - mR) ^ (n - k) * (S - mS) ^ k =
      (n.choose (n - 1) : ℝ) * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) / mS ^ n) *
          (R - mR) ^ 1 * (S - mS) ^ (n - 1) +
        (n.choose n : ℝ) * ((-1 : ℝ) ^ n * (n ! : ℝ) * mR / mS ^ (n + 1)) *
          (R - mR) ^ 0 * (S - mS) ^ n := by
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.range (n + 1), f k =
          (∑ k ∈ Finset.range (n - 1), f k) + f (n - 1) + f n := by
      intro f
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [Finset.sum_range_succ]
      nth_rw 1 [← h1]
      rw [Finset.sum_range_succ]
    rw [hsplit]
    have hzero : ∑ k ∈ Finset.range (n - 1), (n.choose k : ℝ) *
        iteratedDeriv (n - k) (fun R' ↦ iteratedDeriv k (fun S' ↦ ratioMap (R', S')) mS) mR *
          (R - mR) ^ (n - k) * (S - mS) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < n - 1 := Finset.mem_range.mp hk
      have hk_le : k ≤ n := by lia
      rw [iteratedDeriv_partial_ratioMap hk_le mR hmS,
        ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
      ring
    have hkm1 : n - (n - 1) = 1 := by lia
    have hk_n1 : n - 1 ≤ n := Nat.sub_le n 1
    rw [hzero, zero_add, iteratedDeriv_partial_ratioMap hk_n1 mR hmS,
      ite_eq_right_iff.mpr (by lia), ite_eq_left_iff.mpr (by lia), hkm1,
      iteratedDeriv_partial_ratioMap (le_refl n) mR hmS,
      ite_eq_left_iff.mpr (by lia), Nat.sub_self]
  have hcho_n1 : (n.choose (n - 1) : ℝ) = (n : ℝ) := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hc : n.choose (n - 1) = n := by
      nth_rw 1 [← h1]
      rw [Nat.choose_succ_self_right, h1]
    rw [hc]
  have hfac : (n : ℝ) * ((n - 1)! : ℝ) = (n ! : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hn)]
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hsum, hcho_n1, Nat.choose_self, Nat.cast_one, pow_one, pow_zero, mul_one, one_mul,
    taylorTermA_apply, taylorTermB_apply, one_div, inv_pow, mul_add]
  have hp1 : (n ! : ℝ)⁻¹ *
      ((n : ℝ) * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) / mS ^ n) * (R - mR) *
        (S - mS) ^ (n - 1)) =
      (-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * (R - mR) * (S - mS) ^ (n - 1) := by
    calc
      (n ! : ℝ)⁻¹ *
          ((n : ℝ) * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) / mS ^ n) * (R - mR) *
            (S - mS) ^ (n - 1))
          = (n ! : ℝ)⁻¹ * ((n : ℝ) * ((n - 1)! : ℝ)) *
              ((-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * (R - mR) * (S - mS) ^ (n - 1)) := by ring
      _ = (n ! : ℝ)⁻¹ * (n ! : ℝ) *
              ((-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * (R - mR) * (S - mS) ^ (n - 1)) := by rw [hfac]
      _ = (-1 : ℝ) ^ (n - 1) * (mS ^ n)⁻¹ * (R - mR) * (S - mS) ^ (n - 1) := by
          rw [inv_mul_cancel₀ hfac_ne, one_mul]
  have hp2 : (n ! : ℝ)⁻¹ *
      ((-1 : ℝ) ^ n * (n ! : ℝ) * mR / mS ^ (n + 1) * (S - mS) ^ n) =
      (-1 : ℝ) ^ n * (mR / mS ^ (n + 1)) * (S - mS) ^ n := by
    field_simp [hfac_ne]
  rw [hp1, hp2, Nat.sub_add_cancel hn]

private lemma taylorTermA_eq_mul_pow (mR mS R S : ℝ) (n : ℕ) :
    taylorTermA mR mS R S n = ((R - mR) / mS) * (-(S - mS) / mS) ^ n := by
  rw [taylorTermA_apply, one_div, inv_pow, pow_succ]
  have hneg : (-(S - mS) / mS) ^ n = (-1 : ℝ) ^ n * (S - mS) ^ n / mS ^ n := by
    rw [div_pow, neg_eq_neg_one_mul (S - mS), mul_pow]
  rw [hneg]
  ring

private lemma taylorTermB_eq_mul_pow (mR mS S : ℝ) (n : ℕ) :
    taylorTermB mR mS S n = (mR / mS) * (-(S - mS) / mS) ^ n := by
  rw [taylorTermB_apply, pow_succ]
  have hneg : (-(S - mS) / mS) ^ n = (-1 : ℝ) ^ n * (S - mS) ^ n / mS ^ n := by
    rw [div_pow, neg_eq_neg_one_mul (S - mS), mul_pow]
  rw [hneg]
  ring

private lemma abs_taylorTermA_eq (mR mS R S : ℝ) (hmS : 0 < mS) (n : ℕ) :
    |taylorTermA mR mS R S n| = (|R - mR| / mS) * (|S - mS| / mS) ^ n := by
  rw [taylorTermA_eq_mul_pow]
  simp only [abs_mul, abs_pow, abs_div, abs_neg, abs_of_pos hmS]

private lemma abs_taylorTermB_eq (mR mS S : ℝ) (hmS : 0 < mS) (n : ℕ) :
    |taylorTermB mR mS S n| = (|mR| / mS) * (|S - mS| / mS) ^ n := by
  rw [taylorTermB_eq_mul_pow]
  simp only [abs_mul, abs_pow, abs_div, abs_neg, abs_of_pos hmS]

private lemma pos_of_abs_sub_lt {mS S : ℝ} (hS : |S - mS| < mS) : 0 < S := by
  linarith [(abs_sub_lt_iff.mp hS).2]

private lemma ratio_abs_lt_one {mS S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    |(-(S - mS) / mS)| < 1 := by
  rw [abs_div, abs_neg, abs_of_pos hmS, div_lt_one hmS]
  exact hS

/-- Exact geometric convergence of the first Taylor series component $\sum_{n=0}^{\infty} a_n =
(R - m_R) / S$ whenever $m_S > 0$ and $|S - m_S| < m_S$. -/
theorem hasSum_taylorTermA {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    HasSum (taylorTermA mR mS R S) ((R - mR) / S) := by
  have hS_pos : 0 < S := pos_of_abs_sub_lt hS
  have hr : |-(S - mS) / mS| < 1 := ratio_abs_lt_one hmS hS
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left ((R - mR) / mS)
  have hsum_eq : (R - mR) / mS * (1 - -(S - mS) / mS)⁻¹ = (R - mR) / S := by
    have hmS_ne : mS ≠ 0 := hmS.ne'
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have h1 : 1 - -(S - mS) / mS = S / mS := by
      field_simp [hmS_ne]
      ring
    rw [h1, inv_div]
    field_simp [hmS_ne, hS_ne]
  rw [hsum_eq] at hgeom
  exact hgeom.congr_fun fun n ↦ taylorTermA_eq_mul_pow mR mS R S n

/-- Exact geometric convergence of the second Taylor series component $\sum_{n=0}^{\infty} b_n =
m_R / S$ whenever $m_S > 0$ and $|S - m_S| < m_S$. -/
theorem hasSum_taylorTermB {mR mS S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    HasSum (taylorTermB mR mS S) (mR / S) := by
  have hS_pos : 0 < S := pos_of_abs_sub_lt hS
  have hr : |-(S - mS) / mS| < 1 := ratio_abs_lt_one hmS hS
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (mR / mS)
  have hsum_eq : mR / mS * (1 - -(S - mS) / mS)⁻¹ = mR / S := by
    have hmS_ne : mS ≠ 0 := hmS.ne'
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have h1 : 1 - -(S - mS) / mS = S / mS := by
      field_simp [hmS_ne]
      ring
    rw [h1, inv_div]
    field_simp [hmS_ne, hS_ne]
  rw [hsum_eq] at hgeom
  exact hgeom.congr_fun fun n ↦ taylorTermB_eq_mul_pow mR mS S n

/-- Exact convergence of the combined bivariate Taylor series $\sum_{n=0}^{\infty} c_n = R / S$
whenever $m_S > 0$ and $|S - m_S| < m_S$. -/
theorem hasSum_taylorTermC {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    HasSum (taylorTermC mR mS R S) (ratioMap (R, S)) := by
  have hsum : (R - mR) / S + mR / S = ratioMap (R, S) := by
    rw [ratioMap_apply, ← add_div, sub_add_cancel]
  rw [← hsum]
  exact ((hasSum_taylorTermA hmS hS).add (hasSum_taylorTermB hmS hS)).congr_fun fun n ↦
    taylorTermC_apply mR mS R S n

/-- Identity $\sum_{n=0}^{\infty} a_n + \sum_{n=0}^{\infty} b_n = \sum_{n=0}^{\infty} c_n =
R / S$ when $m_S > 0$ and $|S - m_S| < m_S$. -/
theorem tsum_taylorTermA_add_taylorTermB {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    (∑' n, taylorTermA mR mS R S n) + (∑' n, taylorTermB mR mS S n) =
      ∑' n, taylorTermC mR mS R S n ∧ ∑' n, taylorTermC mR mS R S n = R / S := by
  have hA := (hasSum_taylorTermA (mR := mR) (R := R) hmS hS).tsum_eq
  have hB := (hasSum_taylorTermB (mR := mR) hmS hS).tsum_eq
  have hC := (hasSum_taylorTermC (mR := mR) (R := R) hmS hS).tsum_eq
  rw [hA, hB, hC, ratioMap_apply]
  exact ⟨by ring, rfl⟩

/-- Absolute summability of the first Taylor series component when $m_S > 0$ and
$|S - m_S| < m_S$. -/
theorem summable_abs_taylorTermA {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    Summable fun n ↦ |taylorTermA mR mS R S n| := by
  have hr : |S - mS| / mS < 1 := (div_lt_one hmS).mpr hS
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hr).summable.mul_left
    (|R - mR| / mS)
  exact hgeom.congr fun n ↦ (abs_taylorTermA_eq mR mS R S hmS n).symm

/-- Closed form $\sum_{n=0}^{\infty} |a_n| = |R - m_R| \sum_{n=0}^{\infty} (1/m_S)^{n+1}
|S - m_S|^n = |R - m_R| / (m_S - |S - m_S|)$. -/
theorem tsum_abs_taylorTermA {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    ∑' n, |taylorTermA mR mS R S n| =
      |R - mR| * ∑' n, (1 / mS) ^ (n + 1) * |S - mS| ^ n ∧
      |R - mR| * ∑' n, (1 / mS) ^ (n + 1) * |S - mS| ^ n = |R - mR| / (mS - |S - mS|) := by
  have hr : |S - mS| / mS < 1 := (div_lt_one hmS).mpr hS
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hr).tsum_eq
  have hfactor : ∑' n, (1 / mS) ^ (n + 1) * |S - mS| ^ n =
      (1 / mS) * ∑' n, (|S - mS| / mS) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', one_div, div_pow, inv_pow]
    ring
  have hclosed : (1 / mS) * ∑' n, (|S - mS| / mS) ^ n = (mS - |S - mS|)⁻¹ := by
    rw [hgeom]
    have hmS_ne : mS ≠ 0 := hmS.ne'
    have hsub_ne : mS - |S - mS| ≠ 0 := (sub_pos.mpr hS).ne'
    field_simp [hmS_ne, hsub_ne]
  have hsumA : ∑' n, |taylorTermA mR mS R S n| =
      (|R - mR| * (1 / mS)) * ∑' n, (|S - mS| / mS) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [abs_taylorTermA_eq mR mS R S hmS n]
    ring
  rw [hfactor, hsumA, mul_assoc, hclosed, div_eq_mul_inv]
  exact ⟨rfl, rfl⟩

/-- Absolute summability of the second Taylor series component when $m_S > 0$ and
$|S - m_S| < m_S$. -/
theorem summable_abs_taylorTermB {mR mS S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    Summable fun n ↦ |taylorTermB mR mS S n| := by
  have hr : |S - mS| / mS < 1 := (div_lt_one hmS).mpr hS
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hr).summable.mul_left (|mR| / mS)
  exact hgeom.congr fun n ↦ (abs_taylorTermB_eq mR mS S hmS n).symm

/-- Closed form $\sum_{n=0}^{\infty} |b_n| = |m_R| \sum_{n=0}^{\infty} (1 / m_S^{n+1})
|S - m_S|^n = |m_R| / (m_S - |S - m_S|)$. -/
theorem tsum_abs_taylorTermB {mR mS S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    ∑' n, |taylorTermB mR mS S n| =
      |mR| * ∑' n, (1 / mS ^ (n + 1)) * |S - mS| ^ n ∧
      |mR| * ∑' n, (1 / mS ^ (n + 1)) * |S - mS| ^ n = |mR| / (mS - |S - mS|) := by
  have hr : |S - mS| / mS < 1 := (div_lt_one hmS).mpr hS
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hr).tsum_eq
  have hfactor : ∑' n, (1 / mS ^ (n + 1)) * |S - mS| ^ n =
      (1 / mS) * ∑' n, (|S - mS| / mS) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [one_div, div_pow, pow_succ]
    field_simp [hmS.ne']
  have hclosed : (1 / mS) * ∑' n, (|S - mS| / mS) ^ n = (mS - |S - mS|)⁻¹ := by
    rw [hgeom]
    have hmS_ne : mS ≠ 0 := hmS.ne'
    have hsub_ne : mS - |S - mS| ≠ 0 := (sub_pos.mpr hS).ne'
    field_simp [hmS_ne, hsub_ne]
  have hsumB : ∑' n, |taylorTermB mR mS S n| =
      (|mR| * (1 / mS)) * ∑' n, (|S - mS| / mS) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [abs_taylorTermB_eq mR mS S hmS n]
    ring
  rw [hfactor, hsumB, mul_assoc, hclosed, div_eq_mul_inv]
  exact ⟨rfl, rfl⟩

/-- Absolute summability of the combined Taylor series $\sum |c_n|$ when $m_S > 0$ and
$|S - m_S| < m_S$. -/
theorem summable_abs_taylorTermC {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    Summable fun n ↦ |taylorTermC mR mS R S n| := by
  refine ((summable_abs_taylorTermA (mR := mR) (R := R) hmS hS).add
    (summable_abs_taylorTermB (mR := mR) hmS hS)).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  rw [taylorTermC_apply]
  exact abs_add_le _ _

/-- Triangle-inequality bound $\sum_{n=0}^{\infty} |c_n| \le \sum_{n=0}^{\infty} |a_n| +
\sum_{n=0}^{\infty} |b_n|$. -/
theorem tsum_abs_taylorTermC_le {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    ∑' n, |taylorTermC mR mS R S n| ≤
      (∑' n, |taylorTermA mR mS R S n|) + ∑' n, |taylorTermB mR mS S n| := by
  have hA := summable_abs_taylorTermA (mR := mR) (R := R) hmS hS
  have hB := summable_abs_taylorTermB (mR := mR) hmS hS
  have hC := summable_abs_taylorTermC (mR := mR) (R := R) hmS hS
  rw [← hA.tsum_add hB]
  exact hC.tsum_le_tsum (fun n ↦ by rw [taylorTermC_apply]; exact abs_add_le _ _) (hA.add hB)

end RatioMapTaylor

/-! ### Ratio test and the $\alpha > 1/2$ condition -/

section RatioTest

/-- Ratio of consecutive absolute terms $|a_{n+1}| / |a_n| = |S - m_S| / m_S$ when $m_S > 0$,
$R \neq m_R$, and $S \neq m_S$. -/
theorem ratio_abs_taylorTermA {mR mS R S : ℝ} (hmS : 0 < mS) (hR : R ≠ mR) (hS : S ≠ mS)
    (n : ℕ) :
    |taylorTermA mR mS R S (n + 1)| / |taylorTermA mR mS R S n| = |S - mS| / mS := by
  rw [abs_taylorTermA_eq mR mS R S hmS (n + 1), abs_taylorTermA_eq mR mS R S hmS n, pow_succ]
  have hR' : |R - mR| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hR)
  have hS' : |S - mS| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hS)
  have hmS' : mS ≠ 0 := hmS.ne'
  field_simp [hR', hS', hmS']

/-- Ratio of consecutive absolute terms $|b_{n+1}| / |b_n| = |S - m_S| / m_S$ when $m_S > 0$,
$m_R \neq 0$, and $S \neq m_S$. -/
theorem ratio_abs_taylorTermB {mR mS S : ℝ} (hmS : 0 < mS) (hmR : mR ≠ 0) (hS : S ≠ mS)
    (n : ℕ) :
    |taylorTermB mR mS S (n + 1)| / |taylorTermB mR mS S n| = |S - mS| / mS := by
  rw [abs_taylorTermB_eq mR mS S hmS (n + 1), abs_taylorTermB_eq mR mS S hmS n, pow_succ]
  have hmR' : |mR| ≠ 0 := abs_ne_zero.mpr hmR
  have hS' : |S - mS| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hS)
  have hmS' : mS ≠ 0 := hmS.ne'
  field_simp [hmR', hS', hmS']

/-- Equivalence $(1 - \alpha) / \alpha < 1 \iff 1 / 2 < \alpha$ for positive $\alpha$. -/
theorem one_sub_div_lt_one_iff {α : ℝ} (hα : 0 < α) : (1 - α) / α < 1 ↔ 1 / 2 < α := by
  rw [div_lt_one hα]
  constructor <;> intro h <;> linarith

/-- When $1 / 2 < \alpha$ and $0 < S \le 1$, the convergence ratio satisfies
$|S - \alpha| / \alpha < 1$. -/
theorem abs_sub_div_lt_one_of_one_half_lt {α S : ℝ} (hα : 1 / 2 < α) (hS0 : 0 < S)
    (hS1 : S ≤ 1) : |S - α| / α < 1 := by
  have hα0 : 0 < α := by linarith
  rw [div_lt_one hα0, abs_sub_lt_iff]
  constructor <;> linarith

/-- Uniform convergence ratio bound for $\beta_{\min} \le S \le 1$ with $\beta_{\min} > 0$ and
$\alpha > 1/2$. -/
theorem abs_sub_div_le_uniform_bound {α βmin S : ℝ} (hα : 1 / 2 < α) (hβ : 0 < βmin)
    (hS_lo : βmin ≤ S) (hS_hi : S ≤ 1) :
    |S - α| / α ≤ max (1 - βmin / α) ((1 - α) / α) ∧
      max (1 - βmin / α) ((1 - α) / α) < 1 := by
  have hα0 : 0 < α := by linarith
  have h1 : |S - α| / α ≤ max (1 - βmin / α) ((1 - α) / α) := by
    by_cases hSα : S ≤ α
    · rw [abs_of_nonpos (sub_nonpos.mpr hSα), neg_sub]
      have hle : (α - S) / α ≤ 1 - βmin / α := by
        rw [sub_div, div_self hα0.ne']
        exact sub_le_sub_left (div_le_div_of_nonneg_right hS_lo hα0.le) 1
      exact hle.trans (le_max_left _ _)
    · push Not at hSα
      rw [abs_of_pos (sub_pos.mpr hSα)]
      have hle : (S - α) / α ≤ (1 - α) / α :=
        div_le_div_of_nonneg_right (sub_le_sub_right hS_hi α) hα0.le
      exact hle.trans (le_max_right _ _)
  have h2 : max (1 - βmin / α) ((1 - α) / α) < 1 := by
    refine max_lt ?_ ((one_sub_div_lt_one_iff hα0).mpr hα)
    linarith [div_pos hβ hα0]
  exact ⟨h1, h2⟩

end RatioTest

/-! ### Cauchy product and Mertens' theorem -/

section CauchyProduct

/-- $n$-th term $\sum_{k=0}^{n} u_k v_{n - k}$ of the Cauchy product of two sequences
$u, v : \mathbb{N} \to \mathbb{R}$. -/
def cauchyTerm (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), u k * v (n - k)

/-- Definitional equation for `cauchyTerm`. -/
theorem cauchyTerm_def (u v : ℕ → ℝ) (n : ℕ) :
    cauchyTerm u v n = ∑ k ∈ Finset.range (n + 1), u k * v (n - k) := by rfl

/-- Evaluation of `cauchyTerm` at index $n$. -/
@[simp, grind =]
theorem cauchyTerm_apply (u v : ℕ → ℝ) (n : ℕ) :
    cauchyTerm u v n = ∑ k ∈ Finset.range (n + 1), u k * v (n - k) := by rfl

private theorem sum_range_cauchyTerm_eq (u v : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), cauchyTerm u v n =
      ∑ k ∈ Finset.range (N + 1), u k * ∑ j ∈ Finset.range (N - k + 1), v j := by
  induction N with
  | zero => simp [cauchyTerm_apply]
  | succ N ih =>
    have hstep : ∑ k ∈ Finset.range (N + 1), u k * ∑ j ∈ Finset.range (N + 1 - k + 1), v j =
        (∑ k ∈ Finset.range (N + 1), u k * ∑ j ∈ Finset.range (N - k + 1), v j) +
          ∑ k ∈ Finset.range (N + 1), u k * v (N + 1 - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : N + 1 - k = N - k + 1 := by lia
      rw [hsub, Finset.sum_range_succ, mul_add]
    have hrhs : ∑ k ∈ Finset.range (N + 2), u k * ∑ j ∈ Finset.range (N + 1 - k + 1), v j =
        (∑ k ∈ Finset.range (N + 1), u k * ∑ j ∈ Finset.range (N + 1 - k + 1), v j) +
          u (N + 1) * v 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self, zero_add, Finset.sum_range_one]
    have hlhs : ∑ n ∈ Finset.range (N + 2), cauchyTerm u v n =
        (∑ k ∈ Finset.range (N + 1), u k * ∑ j ∈ Finset.range (N - k + 1), v j) +
          ((∑ k ∈ Finset.range (N + 1), u k * v (N + 1 - k)) + u (N + 1) * v 0) := by
      rw [Finset.sum_range_succ, ih, cauchyTerm_apply]
      congr 1
      rw [Finset.sum_range_succ, Nat.sub_self]
    rw [hlhs, hrhs, hstep]
    ring

private theorem sum_range_cauchyTerm_abs_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ Finset.range N, cauchyTerm a a n ≤ (∑ k ∈ Finset.range N, a k) ^ 2 := by
  rcases N with _ | N
  · simp
  · rw [sum_range_cauchyTerm_eq, sq]
    calc
      ∑ k ∈ Finset.range (N + 1), a k * ∑ j ∈ Finset.range (N - k + 1), a j
          ≤ ∑ k ∈ Finset.range (N + 1), a k * ∑ j ∈ Finset.range (N + 1), a j := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (ha k)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by lia)) (fun _ _ _ ↦ ha _)
      _ = (∑ k ∈ Finset.range (N + 1), a k) * ∑ j ∈ Finset.range (N + 1), a j := by
            rw [← Finset.sum_mul]

/-- **Mertens' theorem** (partial-sum formulation): if $\sum u_n = U$ converges absolutely and
the partial sums $\sum_{k=0}^{N-1} v_k$ converge to $V$ (possibly only conditionally), then the
partial sums of the Cauchy product converge to $U \cdot V$. -/
theorem tendsto_sum_range_cauchyTerm_of_summable_abs_left {u v : ℕ → ℝ} {U V : ℝ}
    (hu : HasSum u U) (hu_abs : Summable fun n ↦ |u n|)
    (hv : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, v j) atTop (𝓝 V)) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, cauchyTerm u v n) atTop (𝓝 (U * V)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let P : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), v j
  let R : ℕ → ℝ := fun m ↦ P m - V
  have hP_lim : Tendsto P atTop (𝓝 V) := (tendsto_add_atTop_iff_nat 1).mpr hv
  have hR_lim : Tendsto R atTop (𝓝 0) := by simpa [R] using hP_lim.sub_const V
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hR_lim 1 one_pos
  let B : ℝ := 1 + ∑ m ∈ Finset.range M₀, |R m|
  have hB_pos : 0 < B := by
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range M₀, |R m| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hR_bdd : ∀ m, |R m| ≤ B := fun m ↦ by
    by_cases hm : m < M₀
    · have hsingle : |R m| ≤ ∑ k ∈ Finset.range M₀, |R k| :=
        Finset.single_le_sum (f := fun k ↦ |R k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hm)
      linarith
    · have hm' : m ≥ M₀ := Nat.not_lt.mp hm
      have h1 : |R m| < 1 := by simpa [Real.dist_eq] using hM₀ m hm'
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range M₀, |R k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  have hmain_id : ∀ N, ∑ n ∈ Finset.range (N + 1), cauchyTerm u v n =
      (∑ k ∈ Finset.range (N + 1), u k) * V +
        ∑ k ∈ Finset.range (N + 1), u k * R (N - k) := fun N ↦ by
    rw [sum_range_cauchyTerm_eq]
    have hR_eq : ∀ k, P (N - k) = V + R (N - k) := fun k ↦ by simp [R]
    calc
      ∑ k ∈ Finset.range (N + 1), u k * P (N - k)
          = ∑ k ∈ Finset.range (N + 1), (u k * V + u k * R (N - k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hR_eq, mul_add]
      _ = (∑ k ∈ Finset.range (N + 1), u k) * V +
            ∑ k ∈ Finset.range (N + 1), u k * R (N - k) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp_rw [hmain_id]
  have hfirst : Tendsto (fun N ↦ (∑ k ∈ Finset.range (N + 1), u k) * V) atTop (𝓝 (U * V)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hu.tendsto_sum_nat).mul_const V
  have hrem : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), u k * R (N - k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu_lim : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, |u k|) atTop (𝓝 (∑' k, |u k|)) :=
      hu_abs.hasSum.tendsto_sum_nat
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_lim (ε / (2 * B)) (div_pos hε (by positivity))
    have hK_tail : (∑' k, |u k|) - ∑ k ∈ Finset.range K, |u k| < ε / (2 * B) := by
      have hdist := hK K le_rfl
      rw [Real.dist_eq, abs_of_nonpos] at hdist
      · linarith
      · exact sub_nonpos.mpr (hu_abs.sum_le_tsum (Finset.range K) fun _ _ ↦ abs_nonneg _)
    have hlow : Tendsto (fun N ↦ ∑ k ∈ Finset.range K, |u k| * |R (N - k)|) atTop (𝓝 0) := by
      have h0 : ∑ _k ∈ Finset.range K, (0 : ℝ) = 0 := Finset.sum_const_zero
      rw [← h0]
      refine tendsto_finsetSum (Finset.range K) fun k _ ↦ ?_
      have hsub : Tendsto (fun N ↦ N - k) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun N hN ↦ by lia⟩
      have hRk : Tendsto (fun N ↦ |R (N - k)|) atTop (𝓝 0) := by
        simpa using (hR_lim.comp hsub).abs
      simpa using hRk.const_mul |u k|
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hlow (ε / 2) (half_pos hε)
    refine ⟨max K M₁, fun N hN ↦ ?_⟩
    have hNK : K ≤ N := le_trans (le_max_left K M₁) hN
    have hNM₁ : M₁ ≤ N := le_trans (le_max_right K M₁) hN
    have hsplit : ∑ k ∈ Finset.range (N + 1), u k * R (N - k) =
        (∑ k ∈ Finset.range K, u k * R (N - k)) +
          ∑ k ∈ Finset.Ico K (N + 1), u k * R (N - k) :=
      (Finset.sum_range_add_sum_Ico (fun k ↦ u k * R (N - k)) (by lia)).symm
    rw [Real.dist_eq, sub_zero, hsplit]
    have htail_sum : ∑ k ∈ Finset.Ico K (N + 1), |u k| ≤
        (∑' k, |u k|) - ∑ k ∈ Finset.range K, |u k| := by
      have hsplit_abs : ∑ k ∈ Finset.range K, |u k| + ∑ k ∈ Finset.Ico K (N + 1), |u k| =
          ∑ k ∈ Finset.range (N + 1), |u k| :=
        Finset.sum_range_add_sum_Ico (fun k ↦ |u k|) (by lia)
      have hle_tsum := hu_abs.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ abs_nonneg _
      linarith
    have h1 : |∑ k ∈ Finset.range K, u k * R (N - k)| < ε / 2 := by
      calc
        |∑ k ∈ Finset.range K, u k * R (N - k)|
            ≤ ∑ k ∈ Finset.range K, |u k * R (N - k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range K, |u k| * |R (N - k)| := by simp_rw [abs_mul]
        _ < ε / 2 := by
            have hnonneg : 0 ≤ ∑ k ∈ Finset.range K, |u k| * |R (N - k)| :=
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
            simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hM₁ N hNM₁
    have h2 : |∑ k ∈ Finset.Ico K (N + 1), u k * R (N - k)| < ε / 2 := by
      calc
        |∑ k ∈ Finset.Ico K (N + 1), u k * R (N - k)|
            ≤ ∑ k ∈ Finset.Ico K (N + 1), |u k * R (N - k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.Ico K (N + 1), |u k| * |R (N - k)| := by simp_rw [abs_mul]
        _ ≤ ∑ k ∈ Finset.Ico K (N + 1), |u k| * B := by
            refine Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hR_bdd (N - k)) (abs_nonneg _)
        _ = (∑ k ∈ Finset.Ico K (N + 1), |u k|) * B := by rw [← Finset.sum_mul]
        _ ≤ ((∑' k, |u k|) - ∑ k ∈ Finset.range K, |u k|) * B :=
            mul_le_mul_of_nonneg_right htail_sum hB_pos.le
        _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hK_tail hB_pos
        _ = ε / 2 := by field_simp [hB_pos.ne']
    linarith [abs_add_le (∑ k ∈ Finset.range K, u k * R (N - k))
      (∑ k ∈ Finset.Ico K (N + 1), u k * R (N - k))]
  simpa using hfirst.add hrem

/-- **Mertens' theorem** (`HasSum` form): if `HasSum u U`, `Summable fun n ↦ |u n|`, and
`HasSum v V`, then `HasSum (cauchyTerm u v) (U * V)`. -/
theorem hasSum_cauchyTerm_of_summable_abs_left {u v : ℕ → ℝ} {U V : ℝ}
    (hu : HasSum u U) (hu_abs : Summable fun n ↦ |u n|) (hv : HasSum v V) :
    HasSum (cauchyTerm u v) (U * V) := by
  have hu_norm : Summable fun n ↦ ‖u n‖ := by
    simpa [Real.norm_eq_abs] using hu_abs
  have hv_norm : Summable fun n ↦ ‖v n‖ := by
    simpa [Real.norm_eq_abs] using hv.summable.abs
  have hnorm_sum : Summable fun n ↦ ‖cauchyTerm u v n‖ := by
    simpa [Real.norm_eq_abs, cauchyTerm_def] using
      summable_norm_sum_mul_range_of_summable_norm hu_norm hv_norm
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr
    (tendsto_sum_range_cauchyTerm_of_summable_abs_left hu hu_abs hv.tendsto_sum_nat)

/-- Absolute summability of the Cauchy self-product of `taylorTermC` whenever $m_S > 0$ and
$|S - m_S| < m_S$. -/
theorem summable_abs_cauchyTerm_self {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    Summable fun n ↦ |cauchyTerm (taylorTermC mR mS R S) (taylorTermC mR mS R S) n| := by
  have hc : Summable fun n ↦ ‖taylorTermC mR mS R S n‖ := by
    simpa [Real.norm_eq_abs] using summable_abs_taylorTermC (mR := mR) (R := R) hmS hS
  simpa [Real.norm_eq_abs, cauchyTerm_def] using summable_norm_sum_mul_range_of_summable_norm hc hc

/-- Convergence of the Cauchy square of `taylorTermC` to `ratioMap (R, S) ^ 2` whenever $m_S > 0$
and $|S - m_S| < m_S$. -/
theorem hasSum_cauchyTerm_taylorTermC {mR mS R S : ℝ} (hmS : 0 < mS) (hS : |S - mS| < mS) :
    HasSum (cauchyTerm (taylorTermC mR mS R S) (taylorTermC mR mS R S)) (ratioMap (R, S) ^ 2) := by
  have hc := hasSum_taylorTermC (mR := mR) (R := R) hmS hS
  have hc_abs := summable_abs_taylorTermC (mR := mR) (R := R) hmS hS
  rw [sq]
  exact hasSum_cauchyTerm_of_summable_abs_left hc hc_abs hc

end CauchyProduct

/-! ### Hoeffding tail bounds and binomial concentration -/

section HoeffdingAndBinomial

/-- General Hoeffding upper-tail inequality for independent bounded random variables on a
probability space. -/
theorem measureReal_sum_sub_ge_le_hoeffding {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : ι → Ω → ℝ} {m M : ι → ℝ} {c : ℝ}
    (hx_indep : iIndepFun x μ) (hx_meas : ∀ i, AEMeasurable (x i) μ)
    (hx_mem : ∀ i, ∀ᵐ ω ∂μ, x i ω ∈ Set.Icc (m i) (M i)) (hc : 0 ≤ c) :
    μ.real {ω | c ≤ ∑ i, (x i ω - ∫ ω', x i ω' ∂μ)} ≤
      Real.exp (-2 * c ^ 2 / ∑ i, (M i - m i) ^ 2) := by
  let y : ι → Ω → ℝ := fun i ω ↦ x i ω - ∫ ω', x i ω' ∂μ
  let p : ι → ℝ≥0 := fun i ↦ (‖M i - m i‖₊ / 2) ^ 2
  have hy_indep : iIndepFun y μ :=
    hx_indep.comp (fun i z ↦ z - ∫ ω', x i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hy_subG : ∀ i ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (y i) (p i) μ := fun i _ ↦
    hasSubgaussianMGF_of_mem_Icc (hx_meas i) (hx_mem i)
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hy_indep hy_subG hc
  have hsum_eq : (2 * ∑ i ∈ (Finset.univ : Finset ι), (p i : ℝ)) =
      (∑ i : ι, (M i - m i) ^ 2) / 2 := by
    simp only [p, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      div_pow, sq_abs]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hexp_eq : -c ^ 2 / (2 * ∑ i ∈ (Finset.univ : Finset ι), (p i : ℝ)) =
      -2 * c ^ 2 / ∑ i, (M i - m i) ^ 2 := by
    rw [hsum_eq, div_div_eq_mul_div]
    ring
  simpa [y, hexp_eq] using hhoeff

/-- Hoeffding upper-tail bound for the weighted denominator $S = \sum_i \beta_i s_i$:
$\mathbb{P}(S \ge 2 \mathbf{E}[S]) \le \exp(-2 \alpha^2 / \sum_i \beta_i^2)$. -/
theorem measureReal_weightedDenominator_ge_two_mul_integral {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s : ι → Ω → ℝ} (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i, β i = 1) :
    μ.real {ω | 2 * ∫ ω', weightedDenominator β s ω' ∂μ ≤ weightedDenominator β s ω} ≤
      Real.exp (-2 * α ^ 2 / ∑ i, β i ^ 2) := by
  have hne : Nonempty ι := by
    by_contra hempty
    have h0 : ∑ i : ι, β i = 0 := Finset.sum_eq_zero fun i _ ↦ (hempty ⟨i⟩).elim
    linarith
  have hα : 0 ≤ α := (hs (Classical.arbitrary ι)).alpha_nonneg
  let x : ι → Ω → ℝ := fun i ω ↦ β i * s i ω
  have hx_indep : iIndepFun x μ :=
    hs_indep.comp (fun i z ↦ β i * z) fun _ ↦ measurable_const_mul _
  have hx_meas : ∀ i, AEMeasurable (x i) μ := fun i ↦ (hs i).aemeasurable.const_mul (β i)
  have hx_mem : ∀ i, ∀ᵐ ω ∂μ, x i ω ∈ Set.Icc (0 : ℝ) (β i) := fun i ↦ by
    filter_upwards [(hs i).mem_Icc_ae] with ω hω
    refine ⟨mul_nonneg (hβ_nonneg i) hω.1, ?_⟩
    simpa using mul_le_mul_of_nonneg_left hω.2 (hβ_nonneg i)
  have hhoeff := measureReal_sum_sub_ge_le_hoeffding hx_indep hx_meas hx_mem hα
  have hmean : ∫ ω', weightedDenominator β s ω' ∂μ = α :=
    integral_weightedDenominator_eq_alpha hβ_sum hs
  have hsum_sub : ∀ ω, ∑ i : ι, (x i ω - ∫ ω', x i ω' ∂μ) =
      weightedDenominator β s ω - α := fun ω ↦ by
    have hterm : ∀ i : ι, ∫ ω', x i ω' ∂μ = β i * α := fun i ↦ by
      simp only [x, integral_const_mul, (hs i).integral_eq]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum1 : ∑ i : ι, x i ω = weightedDenominator β s ω := by
      simp [x, weightedDenominator_apply]
    have hsum2 : ∑ i : ι, β i * α = α := by
      rw [← Finset.sum_mul, hβ_sum, one_mul]
    rw [hsum1, hsum2]
  have hset : {ω | 2 * ∫ ω', weightedDenominator β s ω' ∂μ ≤ weightedDenominator β s ω} =
      {ω | α ≤ ∑ i : ι, (x i ω - ∫ ω', x i ω' ∂μ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean, hsum_sub]
    constructor <;> intro h <;> linarith
  rw [hset]
  simpa using hhoeff

/-- Deviation form of the Hoeffding bound for $S$:
$\mathbb{P}(S - \alpha \ge \alpha) \le \exp(-2 \alpha^2 / \sum_i \beta_i^2)$. -/
theorem measureReal_weightedDenominator_sub_ge {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i, β i = 1) :
    μ.real {ω | α ≤ weightedDenominator β s ω - α} ≤
      Real.exp (-2 * α ^ 2 / ∑ i, β i ^ 2) := by
  have hmean : ∫ ω', weightedDenominator β s ω' ∂μ = α :=
    integral_weightedDenominator_eq_alpha hβ_sum hs
  have hset : {ω | α ≤ weightedDenominator β s ω - α} =
      {ω | 2 * ∫ ω', weightedDenominator β s ω' ∂μ ≤ weightedDenominator β s ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_weightedDenominator_ge_two_mul_integral hs_indep hs hβ_nonneg hβ_sum

/-- Uniform-weight Hoeffding bound $\mathbb{P}(S \ge 2\alpha) \le \exp(-2 |\iota| \alpha^2)$
and the corresponding strict-inequality bound $\mathbb{P}(S > 2\alpha) \le
\exp(-2 |\iota| \alpha^2)$. -/
theorem measureReal_weightedDenominator_uniformWeight_ge {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    μ.real {ω | 2 * α ≤ weightedDenominator (uniformWeight ι) s ω} ≤
        Real.exp (-2 * (Fintype.card ι : ℝ) * α ^ 2) ∧
      μ.real {ω | 2 * α < weightedDenominator (uniformWeight ι) s ω} ≤
        Real.exp (-2 * (Fintype.card ι : ℝ) * α ^ 2) := by
  have hmain := measureReal_weightedDenominator_ge_two_mul_integral hs_indep hs
    (uniformWeight_nonneg ι) (sum_uniformWeight ι)
  have hmean : ∫ ω', weightedDenominator (uniformWeight ι) s ω' ∂μ = α :=
    integral_weightedDenominator_eq_alpha (sum_uniformWeight ι) hs
  have hset_le : {ω | 2 * α ≤ weightedDenominator (uniformWeight ι) s ω} =
      {ω | 2 * ∫ ω', weightedDenominator (uniformWeight ι) s ω' ∂μ ≤
        weightedDenominator (uniformWeight ι) s ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean]
  have hexp : -2 * α ^ 2 / ∑ i : ι, uniformWeight ι i ^ 2 =
      -2 * (Fintype.card ι : ℝ) * α ^ 2 := by
    rw [sum_sq_uniformWeight, div_inv_eq_mul]
    ring
  rw [← hset_le, hexp] at hmain
  have hlt : μ.real {ω | 2 * α < weightedDenominator (uniformWeight ι) s ω} ≤
      μ.real {ω | 2 * α ≤ weightedDenominator (uniformWeight ι) s ω} :=
    measureReal_mono fun _ (hω : 2 * α < weightedDenominator (uniformWeight ι) s _) ↦ hω.le
  exact ⟨hmain, hlt.trans hmain⟩

/-- Mean of the uniform-weight denominator $S = |\iota|^{-1} \sum_i s_i$. -/
theorem integral_weightedDenominator_uniformWeight {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ∂μ = α :=
  integral_weightedDenominator_eq_alpha (sum_uniformWeight ι) hs

/-- Variance of the weighted denominator $S = \sum_i \beta_i s_i$ for independent Bernoulli
indicators. -/
theorem variance_weightedDenominator {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    variance (weightedDenominator β s) μ = (∑ i, β i ^ 2) * (α * (1 - α)) := by
  let x : ι → Ω → ℝ := fun i ω ↦ β i * s i ω
  have hfun : weightedDenominator β s = ∑ i, x i := by
    ext ω
    simp [weightedDenominator_apply, x]
  have hx_mem : ∀ i ∈ (Finset.univ : Finset ι), MemLp (x i) 2 μ := fun i _ ↦
    ((hs i).memLp 2).const_mul (β i)
  have hx_indep : iIndepFun x μ :=
    hs_indep.comp (fun i z ↦ β i * z) fun _ ↦ measurable_const_mul _
  have hx_pair : Set.Pairwise (↑(Finset.univ : Finset ι)) fun i j ↦ x i ⟂ᵢ[μ] x j :=
    fun _ _ _ _ hij ↦ hx_indep.indepFun hij
  rw [hfun, IndepFun.variance_sum hx_mem hx_pair]
  have hterm : ∀ i : ι, variance (x i) μ = β i ^ 2 * (α * (1 - α)) := fun i ↦ by
    simp only [x, variance_const_mul, (hs i).variance_eq]
  simp_rw [hterm, ← Finset.sum_mul]

/-- Binomial variance $\mathrm{Var}(S) = \alpha (1 - \alpha) / |\iota|$ under uniform weights. -/
theorem variance_weightedDenominator_uniformWeight {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    variance (weightedDenominator (uniformWeight ι) s) μ =
      α * (1 - α) / (Fintype.card ι : ℝ) := by
  rw [variance_weightedDenominator hs_indep hs, sum_sq_uniformWeight, inv_mul_eq_div]

/-- Number of standard deviations separating $2\alpha$ from the mean $\alpha$ under uniform
weights: $(2\alpha - \alpha) / \sqrt{\mathrm{Var}(S)} = \sqrt{|\iota| \alpha / (1 - \alpha)}$. -/
theorem standardized_deviation_uniformWeight {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hα0 : 0 < α) (hα1 : α < 1) :
    (2 * α - α) / Real.sqrt (variance (weightedDenominator (uniformWeight ι) s) μ) =
      Real.sqrt ((Fintype.card ι : ℝ) * (α / (1 - α))) := by
  rw [variance_weightedDenominator_uniformWeight hs_indep hs]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsub : 2 * α - α = α := by ring
  rw [hsub, eq_comm]
  refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_
  have hpos : 0 < α * (1 - α) / (Fintype.card ι : ℝ) := by positivity
  rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]
  field_simp [hα0.ne', h1α.ne', hcard.ne']

end HoeffdingAndBinomial

/-! ### Dominated convergence for $\mathbf{E}[f]$, $\mathbf{E}[f^2]$, and $\mathrm{Var}(f)$ -/

section DominatedConvergence

private lemma aemeasurable_taylorTermC {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R S : Ω → ℝ} (hR : AEMeasurable R μ) (hS : AEMeasurable S μ) (mR mS : ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ taylorTermC mR mS (R ω) (S ω) n) μ := by
  have hfun : (fun ω ↦ taylorTermC mR mS (R ω) (S ω) n) =
      fun ω ↦ (-1 : ℝ) ^ n * (R ω / mS ^ (n + 1)) * (S ω - mS) ^ n := by
    ext ω
    exact taylorTermC_eq mR mS (R ω) (S ω) n
  rw [hfun]
  exact ((hR.div_const _).const_mul _).mul ((hS.sub_const _).pow_const _)

private lemma aemeasurable_cauchyTerm_taylorTermC {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R S : Ω → ℝ} (hR : AEMeasurable R μ) (hS : AEMeasurable S μ) (mR mS : ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦
      cauchyTerm (taylorTermC mR mS (R ω) (S ω)) (taylorTermC mR mS (R ω) (S ω)) n) μ := by
  simp_rw [cauchyTerm_apply]
  exact Finset.aemeasurable_fun_sum (Finset.range (n + 1)) fun k _ ↦
    (aemeasurable_taylorTermC hR hS mR mS k).mul (aemeasurable_taylorTermC hR hS mR mS (n - k))

private lemma taylorTermC_abs_le_of_dom {mR mS R S q : ℝ} (hmS : 0 < mS)
    (hdom : (S = 0 → R = 0) ∧ (S ≠ 0 → |S - mS| / mS ≤ q)) (n : ℕ) :
    |taylorTermC mR mS R S n| ≤ (|R| / mS) * q ^ n := by
  rw [taylorTermC_eq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_div, abs_pow, abs_of_pos hmS, abs_pow]
  by_cases hS0 : S = 0
  · have hR0 : R = 0 := hdom.1 hS0
    simp [hR0]
  · have hqS : |S - mS| / mS ≤ q := hdom.2 hS0
    have hpow : (|S - mS| / mS) ^ n ≤ q ^ n :=
      pow_le_pow_left₀ (by positivity) hqS n
    have hident : |R| / mS ^ (n + 1) * |S - mS| ^ n = (|R| / mS) * (|S - mS| / mS) ^ n := by
      rw [pow_succ', div_pow]
      ring
    rw [hident]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma hasSum_taylorTermC_of_dom {mR mS R S q : ℝ} (hmS : 0 < mS) (hq1 : q < 1)
    (hdom : (S = 0 → R = 0) ∧ (S ≠ 0 → |S - mS| / mS ≤ q)) :
    HasSum (taylorTermC mR mS R S) (ratioMap (R, S)) := by
  by_cases hS0 : S = 0
  · have hR0 : R = 0 := hdom.1 hS0
    simp only [hS0, hR0, ratioMap_apply, zero_div]
    have hzero : taylorTermC mR mS 0 0 = fun _ ↦ 0 := by
      ext n
      exact taylorTermC_zero_left mR mS 0 n
    rw [hzero]
    exact hasSum_zero
  · have hlt : |S - mS| < mS := (div_lt_one hmS).mp ((hdom.2 hS0).trans_lt hq1)
    exact hasSum_taylorTermC hmS hlt

private lemma hasSum_cauchyTerm_of_dom {mR mS R S q : ℝ} (hmS : 0 < mS) (hq1 : q < 1)
    (hdom : (S = 0 → R = 0) ∧ (S ≠ 0 → |S - mS| / mS ≤ q)) :
    HasSum (cauchyTerm (taylorTermC mR mS R S) (taylorTermC mR mS R S))
      (ratioMap (R, S) ^ 2) := by
  by_cases hS0 : S = 0
  · have hR0 : R = 0 := hdom.1 hS0
    simp only [hS0, hR0, ratioMap_apply, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    have hzero : cauchyTerm (taylorTermC mR mS 0 0) (taylorTermC mR mS 0 0) = fun _ ↦ 0 := by
      ext n
      simp only [cauchyTerm_apply, taylorTermC_zero_left, mul_zero, Finset.sum_const_zero]
    rw [hzero]
    exact hasSum_zero
  · have hlt : |S - mS| < mS := (div_lt_one hmS).mp ((hdom.2 hS0).trans_lt hq1)
    exact hasSum_cauchyTerm_taylorTermC hmS hlt

/-- Dominated convergence for the Taylor partial sums of `ratioMap (R, S)`, covering both the
strictly positive denominator regime and zero-denominator cancellation ($S = 0 \implies R = 0$). -/
theorem tendsto_integral_taylor_partialSum_of_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R S : Ω → ℝ} {mR mS q : ℝ}
    (hR : MemLp R 2 μ) (hS : AEMeasurable S μ) (hmS : 0 < mS) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdom : ∀ᵐ ω ∂μ, (S ω = 0 → R ω = 0) ∧ (S ω ≠ 0 → |S ω - mS| / mS ≤ q)) :
    MemLp (fun ω ↦ ratioMap (R ω, S ω)) 2 μ ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, (∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n) ^ 2 ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            cauchyTerm (taylorTermC mR mS (R ω) (S ω))
              (taylorTermC mR mS (R ω) (S ω)) n ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          variance (fun ω ↦ ∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n) μ)
        atTop (𝓝 (variance (fun ω ↦ ratioMap (R ω, S ω)) μ)) := by
  let fN : ℕ → Ω → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n
  let gN : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range N,
      cauchyTerm (taylorTermC mR mS (R ω) (S ω)) (taylorTermC mR mS (R ω) (S ω)) n
  let f : Ω → ℝ := fun ω ↦ ratioMap (R ω, S ω)
  let C1 : ℝ := (mS * (1 - q))⁻¹
  let bound1 : Ω → ℝ := fun ω ↦ C1 * |R ω|
  let bound2 : Ω → ℝ := fun ω ↦ C1 ^ 2 * R ω ^ 2
  have hC1_pos : 0 < C1 := inv_pos.mpr (mul_pos hmS (sub_pos.mpr hq1))
  have hfN_meas : ∀ N, AEStronglyMeasurable (fN N) μ := fun N ↦
    (Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦
      aemeasurable_taylorTermC hR.aemeasurable hS mR mS n).aestronglyMeasurable
  have hgN_meas : ∀ N, AEStronglyMeasurable (gN N) μ := fun N ↦
    (Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦
      aemeasurable_cauchyTerm_taylorTermC hR.aemeasurable hS mR mS n).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f μ := by
    have hdiv : f = R / S := funext fun ω ↦ ratioMap_apply (R ω, S ω)
    rw [hdiv]
    exact (hR.aemeasurable.div hS).aestronglyMeasurable
  have hsum_abs_le : ∀ N ω, ((S ω = 0 → R ω = 0) ∧ (S ω ≠ 0 → |S ω - mS| / mS ≤ q)) →
      ∑ n ∈ Finset.range N, |taylorTermC mR mS (R ω) (S ω) n| ≤ bound1 ω := fun N ω hω ↦ by
    calc
      ∑ n ∈ Finset.range N, |taylorTermC mR mS (R ω) (S ω) n|
          ≤ ∑ n ∈ Finset.range N, (|R ω| / mS) * q ^ n :=
            Finset.sum_le_sum fun n _ ↦ taylorTermC_abs_le_of_dom hmS hω n
      _ = (|R ω| / mS) * ∑ n ∈ Finset.range N, q ^ n := by rw [← Finset.mul_sum]
      _ ≤ (|R ω| / mS) * (1 - q)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg hq0 _).trans_eq (tsum_geometric_of_lt_one hq0 hq1)
      _ = bound1 ω := by simp only [bound1, C1]; rw [mul_inv, div_eq_mul_inv]; ring
  have hfN_bound : ∀ N, ∀ᵐ ω ∂μ, ‖fN N ω‖ ≤ bound1 ω := fun N ↦ by
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum_abs_le N ω hω)
  have hfN_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ fN N ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hdom] with ω hω
    exact (hasSum_taylorTermC_of_dom hmS hq1 hω).tendsto_sum_nat
  have hgN_bound : ∀ N, ∀ᵐ ω ∂μ, ‖gN N ω‖ ≤ bound2 ω := fun N ↦ by
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs]
    have h1 : |gN N ω| ≤ ∑ n ∈ Finset.range N,
        cauchyTerm (fun k ↦ |taylorTermC mR mS (R ω) (S ω) k|)
          (fun k ↦ |taylorTermC mR mS (R ω) (S ω) k|) n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul]; rfl)
    have h2 : ∑ n ∈ Finset.range N,
        cauchyTerm (fun k ↦ |taylorTermC mR mS (R ω) (S ω) k|)
          (fun k ↦ |taylorTermC mR mS (R ω) (S ω) k|) n ≤
        (∑ k ∈ Finset.range N, |taylorTermC mR mS (R ω) (S ω) k|) ^ 2 :=
      sum_range_cauchyTerm_abs_le _ (fun _ ↦ abs_nonneg _) N
    have h4 : (∑ k ∈ Finset.range N, |taylorTermC mR mS (R ω) (S ω) k|) ^ 2 ≤
        (bound1 ω) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hsum_abs_le N ω hω) 2
    exact h1.trans (h2.trans (h4.trans_eq (by simp only [bound1, bound2, mul_pow, sq_abs])))
  have hgN_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ gN N ω) atTop (𝓝 (f ω ^ 2)) := by
    filter_upwards [hdom] with ω hω
    exact (hasSum_cauchyTerm_of_dom hmS hq1 hω).tendsto_sum_nat
  have hbound1_memLp : MemLp bound1 2 μ := by
    simpa [bound1] using hR.abs.const_mul C1
  have hbound1_int : Integrable bound1 μ := hbound1_memLp.integrable one_le_two
  have hbound2_int : Integrable bound2 μ := by
    simpa [bound2] using hR.integrable_sq.const_mul (C1 ^ 2)
  have hf_memLp : MemLp f 2 μ := by
    refine hbound1_memLp.mono hf_meas ?_
    filter_upwards [hdom] with ω hω
    by_cases hS0 : S ω = 0
    · have hR0 : R ω = 0 := hω.1 hS0
      simp [f, ratioMap_apply, hS0, hR0, bound1]
    · have hlt : |S ω - mS| < mS := (div_lt_one hmS).mp ((hω.2 hS0).trans_lt hq1)
      have hS_pos : 0 < S ω := pos_of_abs_sub_lt hlt
      have hlo : mS * (1 - q) ≤ S ω := by
        have hq' : |S ω - mS| ≤ q * mS := (div_le_iff₀ hmS).mp (hω.2 hS0)
        linarith [(abs_le.mp hq').1]
      have hdiv : |R ω| / S ω ≤ |R ω| / (mS * (1 - q)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hmS (sub_pos.mpr hq1)) hlo
      have hnorm_f : ‖f ω‖ = |R ω| / S ω := by
        simp only [f, ratioMap_apply, Real.norm_eq_abs, abs_div, abs_of_pos hS_pos]
      have hnorm_b : ‖bound1 ω‖ = |R ω| / (mS * (1 - q)) := by
        simp only [bound1, C1, Real.norm_eq_abs, abs_mul, abs_abs,
          abs_of_pos hC1_pos, div_eq_mul_inv]
        ring
      rw [hnorm_f, hnorm_b]
      exact hdiv
  have hfN_memLp : ∀ N, MemLp (fN N) 2 μ := fun N ↦
    hbound1_memLp.mono (hfN_meas N) (by
      filter_upwards [hfN_bound N] with ω hω
      exact hω.trans (le_abs_self _))
  have ht1 : Tendsto (fun N ↦ ∫ ω, fN N ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound1 hfN_meas hbound1_int hfN_bound hfN_lim
  have ht2 : Tendsto (fun N ↦ ∫ ω, fN N ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, f ω ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bound2
      (fun N ↦ (hfN_meas N).pow 2) hbound2_int (fun N ↦ ?_) ?_
    · filter_upwards [hfN_bound N] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      have hle : |fN N ω| ^ 2 ≤ bound1 ω ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hω) 2
      simpa [bound1, bound2, mul_pow, sq_abs] using hle
    · filter_upwards [hfN_lim] with ω hω
      exact hω.pow 2
  have ht3 : Tendsto (fun N ↦ ∫ ω, gN N ω ∂μ) atTop (𝓝 (∫ ω, f ω ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound2 hgN_meas hbound2_int hgN_bound hgN_lim
  have ht_var : Tendsto (fun N ↦ variance (fN N) μ) atTop (𝓝 (variance f μ)) := by
    have hvarN : ∀ N, variance (fN N) μ =
        (∫ ω, fN N ω ^ 2 ∂μ) - (∫ ω, fN N ω ∂μ) ^ 2 := fun N ↦ by
      rw [variance_eq_sub (hfN_memLp N)]
      rfl
    have hvarf : variance f μ = (∫ ω, f ω ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 := by
      rw [variance_eq_sub hf_memLp]
      rfl
    simp_rw [hvarN, hvarf]
    exact ht2.sub (ht1.pow 2)
  exact ⟨hf_memLp, ht1, ht2, ht3, ht_var⟩

/-- If each reporting indicator $s_i$ is an `IsBernoulliIndicator` and each observation field
$r_i$ belongs to $L^2(\mu)$, then `weightedNumerator β s r` belongs to $L^2(\mu)$. -/
theorem memLp_weightedNumerator {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) :
    MemLp (weightedNumerator β s r) 2 μ := by
  simp_rw [weightedNumerator_def]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have hmul : MemLp (fun ω ↦ s i ω * r i ω) 2 μ := ((hs i).memLp ⊤).mul (hr i)
  have hconst := hmul.const_mul (β i)
  simpa [mul_assoc] using hconst

private lemma spatialMean_ae_dom {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i) (hβ_sum : ∑ i, β i = 1)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    let βmin := Finset.inf' Finset.univ Finset.univ_nonempty β
    let q := max (1 - βmin / α) ((1 - α) / α)
    0 ≤ q ∧ q < 1 ∧
      ∀ᵐ ω ∂μ, (weightedDenominator β s ω = 0 → weightedNumerator β s r ω = 0) ∧
        (weightedDenominator β s ω ≠ 0 → |weightedDenominator β s ω - α| / α ≤ q) := by
  let βmin : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty β
  let q : ℝ := max (1 - βmin / α) ((1 - α) / α)
  have hβmin_pos : 0 < βmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ_pos i
  have hβmin_le : βmin ≤ 1 := by
    let i0 : ι := Classical.arbitrary ι
    have hi0 : βmin ≤ β i0 := Finset.inf'_le β (Finset.mem_univ i0)
    have hsum : β i0 ≤ ∑ i, β i :=
      Finset.single_le_sum (fun i _ ↦ (hβ_pos i).le) (Finset.mem_univ i0)
    linarith
  have hα_pos : 0 < α := by linarith
  have hα_le : α ≤ 1 := (hs (Classical.arbitrary ι)).alpha_le_one
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα_le) hα_pos.le
    exact h1.trans (le_max_right _ _)
  have hq1 : q < 1 := by
    refine max_lt ?_ ((one_sub_div_lt_one_iff hα_pos).mpr hα)
    linarith [div_pos hβmin_pos hα_pos]
  have hae_bool : ∀ᵐ ω ∂μ, ∀ i : ι, s i ω = 0 ∨ s i ω = 1 :=
    ae_all_iff.mpr fun i ↦ (hs i).ae_eq_zero_or_one
  have hae_le1 : ∀ᵐ ω ∂μ, weightedDenominator β s ω ≤ 1 := by
    filter_upwards [weightedDenominator_le_sum_ae (fun i ↦ (hβ_pos i).le) hs] with ω hω
    linarith
  refine ⟨hq0, hq1, ?_⟩
  filter_upwards [hae_bool, hae_le1] with ω hω_bool hω_le1
  refine ⟨fun hS0 ↦ weightedNumerator_eq_zero_of_weightedDenominator_eq_zero hβ_pos hω_bool hS0,
    fun hSne ↦ ?_⟩
  have hlo : βmin ≤ weightedDenominator β s ω :=
    inf'_le_weightedDenominator_of_ne_zero hβ_pos hω_bool hSne
  exact (abs_sub_div_le_uniform_bound hα hβmin_pos hlo hω_le1).1

private lemma spatialMean_taylor_summary {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (mR : ℝ) (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i)
    (hβ_sum : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) :
    MemLp (spatialMean β s r) 2 μ ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n ∂μ)
        atTop (𝓝 (∫ ω, spatialMean β s r ω ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, (∑ n ∈ Finset.range N,
            taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n) ^ 2 ∂μ)
        atTop (𝓝 (∫ ω, spatialMean β s r ω ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            cauchyTerm
              (taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω))
              (taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω)) n ∂μ)
        atTop (𝓝 (∫ ω, spatialMean β s r ω ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          variance (fun ω ↦ ∑ n ∈ Finset.range N,
            taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n) μ)
        atTop (𝓝 (variance (spatialMean β s r) μ)) := by
  obtain ⟨hq0, hq1, hdom⟩ := spatialMean_ae_dom (r := r) hα hβ_pos hβ_sum hs
  have hR : MemLp (weightedNumerator β s r) 2 μ := memLp_weightedNumerator hs hr
  have hS : AEMeasurable (weightedDenominator β s) μ :=
    aemeasurable_weightedDenominator fun i ↦ (hs i).aemeasurable
  have hmain := tendsto_integral_taylor_partialSum_of_ae_bound (mR := mR)
    hR hS (by linarith) hq0 hq1 hdom
  simp_rw [← spatialMean_eq_ratioMap] at hmain
  exact hmain

/-- Under $\alpha > 1/2$, strictly positive weights summing to $1$, Bernoulli indicators $s_i$,
and $r_i \in L^2(\mu)$, `spatialMean β s r` belongs to $L^2(\mu)$. -/
theorem memLp_spatialMean {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i) (hβ_sum : ∑ i, β i = 1)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) :
    MemLp (spatialMean β s r) 2 μ :=
  (spatialMean_taylor_summary 0 hα hβ_pos hβ_sum hs hr).1

/-- Convergence of the Taylor partial-sum expectations $\mathbf{E}[f_N] \to \mathbf{E}[r]$ for
`spatialMean β s r` whenever $\alpha > 1/2$, weights are strictly positive with sum $1$, and each
$r_i \in L^2(\mu)$. -/
theorem tendsto_integral_taylor_spatialMean {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (mR : ℝ) (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i)
    (hβ_sum : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) :
    Tendsto (fun N ↦
        ∫ ω, ∑ n ∈ Finset.range N,
          taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n ∂μ)
      atTop (𝓝 (∫ ω, spatialMean β s r ω ∂μ)) :=
  (spatialMean_taylor_summary mR hα hβ_pos hβ_sum hs hr).2.1

/-- Convergence of the second moments $\mathbf{E}[f_N^2] \to \mathbf{E}[r^2]$ of the Taylor
partial sums of `spatialMean β s r` when $\alpha > 1/2$ and $r_i \in L^2(\mu)$. -/
theorem tendsto_integral_sq_taylor_spatialMean {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (mR : ℝ) (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i)
    (hβ_sum : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) :
    Tendsto (fun N ↦
        ∫ ω, (∑ n ∈ Finset.range N,
          taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n) ^ 2 ∂μ)
      atTop (𝓝 (∫ ω, spatialMean β s r ω ^ 2 ∂μ)) :=
  (spatialMean_taylor_summary mR hα hβ_pos hβ_sum hs hr).2.2.1

/-- Convergence of the expectations of the Cauchy-product partial sums $\mathbf{E}[g_N] \to
\mathbf{E}[r^2]$ for `spatialMean β s r` when $\alpha > 1/2$ and $r_i \in L^2(\mu)$. -/
theorem tendsto_integral_cauchy_spatialMean {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (mR : ℝ) (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i)
    (hβ_sum : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) :
    Tendsto (fun N ↦
        ∫ ω, ∑ n ∈ Finset.range N,
          cauchyTerm
            (taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω))
            (taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω)) n ∂μ)
      atTop (𝓝 (∫ ω, spatialMean β s r ω ^ 2 ∂μ)) :=
  (spatialMean_taylor_summary mR hα hβ_pos hβ_sum hs hr).2.2.2.1

/-- Convergence of the Taylor partial-sum variances $\mathrm{Var}(f_N) \to \mathrm{Var}(r)$
for `spatialMean β s r` when $\alpha > 1/2$ and $r_i \in L^2(\mu)$. -/
theorem tendsto_variance_taylor_spatialMean {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (mR : ℝ) (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i)
    (hβ_sum : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) :
    Tendsto (fun N ↦
        variance (fun ω ↦ ∑ n ∈ Finset.range N,
          taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n) μ)
      atTop (𝓝 (variance (spatialMean β s r) μ)) :=
  (spatialMean_taylor_summary mR hα hβ_pos hβ_sum hs hr).2.2.2.2

/-- Equation (13) variance identity $\sigma_f^2 = \mathbf{E}[f^2] - (\mathbf{E}[f])^2$ for
`spatialMean β s r ∈ L²(μ)`. -/
theorem variance_spatialMean_eq_sub {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {s r : ι → Ω → ℝ}
    (hmem : MemLp (spatialMean β s r) 2 μ) :
    variance (spatialMean β s r) μ =
      (∫ ω, spatialMean β s r ω ^ 2 ∂μ) - (∫ ω, spatialMean β s r ω ∂μ) ^ 2 :=
  variance_eq_sub hmem

/-- Equation (13) variance bound $\sigma_f^2 = \mathbf{E}[f^2] - (\mathbf{E}[f])^2 \le
\mathbf{E}[f^2]$ for `spatialMean β s r ∈ L²(μ)`. -/
theorem variance_spatialMean_le_integral_sq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {s r : ι → Ω → ℝ}
    (hmem : MemLp (spatialMean β s r) 2 μ) :
    variance (spatialMean β s r) μ ≤ ∫ ω, spatialMean β s r ω ^ 2 ∂μ :=
  variance_le_expectation_sq hmem.aestronglyMeasurable

/-- General dominated convergence theorem in the strictly positive denominator regime
($S(\omega) > 0$ and $|S(\omega) - m_S| / m_S \le q < 1$ a.e.). -/
theorem tendsto_integral_taylor_of_pos_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R S : Ω → ℝ} (mR : ℝ) {mS : ℝ}
    (hR : MemLp R 2 μ) (hS : AEMeasurable S μ) (hmS : 0 < mS)
    (hq : ∃ q < 1, ∀ᵐ ω ∂μ, 0 < S ω ∧ |S ω - mS| / mS ≤ q) :
    MemLp (fun ω ↦ ratioMap (R ω, S ω)) 2 μ ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, (∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n) ^ 2 ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            cauchyTerm (taylorTermC mR mS (R ω) (S ω))
              (taylorTermC mR mS (R ω) (S ω)) n ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          variance (fun ω ↦ ∑ n ∈ Finset.range N, taylorTermC mR mS (R ω) (S ω) n) μ)
        atTop (𝓝 (variance (fun ω ↦ ratioMap (R ω, S ω)) μ)) ∧
      variance (fun ω ↦ ratioMap (R ω, S ω)) μ ≤ ∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ := by
  obtain ⟨q, hq1, hω_ae⟩ := hq
  obtain ⟨ω₀, _, hω₀_le⟩ := hω_ae.exists
  have hq0 : 0 ≤ q := (div_nonneg (abs_nonneg _) hmS.le).trans hω₀_le
  have hdom : ∀ᵐ ω ∂μ, (S ω = 0 → R ω = 0) ∧ (S ω ≠ 0 → |S ω - mS| / mS ≤ q) := by
    filter_upwards [hω_ae] with ω hω
    exact ⟨fun h0 ↦ (hω.1.ne' h0).elim, fun _ ↦ hω.2⟩
  have hmain := tendsto_integral_taylor_partialSum_of_ae_bound (mR := mR)
    hR hS hmS hq0 hq1 hdom
  have hle : variance (fun ω ↦ ratioMap (R ω, S ω)) μ ≤ ∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ :=
    variance_le_expectation_sq hmain.1.aestronglyMeasurable
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, hle⟩

/-- Dominated convergence in the conditional positive-bounded denominator regime
$\beta_{\min} \le S(\omega) \le 1$ a.e. with $\beta_{\min} > 0$ and $\alpha > 1/2$. -/
theorem tendsto_integral_taylor_of_Ioc_one_half_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R S : Ω → ℝ} (mR : ℝ) {α : ℝ}
    (hR : MemLp R 2 μ) (hS : AEMeasurable S μ) (hα : 1 / 2 < α)
    (hS_bound : ∃ βmin > 0, ∀ᵐ ω ∂μ, βmin ≤ S ω ∧ S ω ≤ 1) :
    MemLp (fun ω ↦ ratioMap (R ω, S ω)) 2 μ ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N, taylorTermC mR α (R ω) (S ω) n ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, (∑ n ∈ Finset.range N, taylorTermC mR α (R ω) (S ω) n) ^ 2 ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            cauchyTerm (taylorTermC mR α (R ω) (S ω))
              (taylorTermC mR α (R ω) (S ω)) n ∂μ)
        atTop (𝓝 (∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ)) ∧
      Tendsto (fun N ↦
          variance (fun ω ↦ ∑ n ∈ Finset.range N, taylorTermC mR α (R ω) (S ω) n) μ)
        atTop (𝓝 (variance (fun ω ↦ ratioMap (R ω, S ω)) μ)) ∧
      variance (fun ω ↦ ratioMap (R ω, S ω)) μ ≤ ∫ ω, ratioMap (R ω, S ω) ^ 2 ∂μ := by
  obtain ⟨βmin, hβmin, hω_ae⟩ := hS_bound
  let q : ℝ := max (1 - βmin / α) ((1 - α) / α)
  have hα_pos : 0 < α := by linarith
  have hq1 : q < 1 := by
    refine max_lt ?_ ((one_sub_div_lt_one_iff hα_pos).mpr hα)
    linarith [div_pos hβmin hα_pos]
  refine tendsto_integral_taylor_of_pos_bound mR hR hS hα_pos ⟨q, hq1, ?_⟩
  filter_upwards [hω_ae] with ω hω
  exact ⟨lt_of_lt_of_le hβmin hω.1,
    (abs_sub_div_le_uniform_bound hα hβmin hω.1 hω.2).1⟩

/-- Conditional Taylor convergence on the strictly positive denominator event $\{S > 0\}$:
in the setting of Section 2.1 (`manuscript_arXiv.tex`, lines 216–218) where $S = 0$ is precluded,
conditioning $\mu$ on $\{\omega \mid 0 < S(\omega)\}$ gives a probability measure $\mu'$ with
$0 < S(\omega)$ a.e., `spatialMean β s r ∈ L²(μ')`, convergence of all Taylor and Cauchy partial-sum
moments and variances, and $\mathrm{Var}_{\mu'}(r) \le \mathbf{E}_{\mu'}[r^2]$. -/
theorem tendsto_taylor_spatialMean_cond {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (mR : ℝ) (hα : 1 / 2 < α) (hβ_pos : ∀ i, 0 < β i)
    (hβ_sum : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) :
    let μ' : Measure Ω := μ[| {ω | 0 < weightedDenominator β s ω}]
    IsProbabilityMeasure μ' ∧
      (∀ᵐ ω ∂μ', 0 < weightedDenominator β s ω) ∧
      MemLp (spatialMean β s r) 2 μ' ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n ∂μ')
        atTop (𝓝 (∫ ω, spatialMean β s r ω ∂μ')) ∧
      Tendsto (fun N ↦
          ∫ ω, (∑ n ∈ Finset.range N,
            taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n) ^ 2 ∂μ')
        atTop (𝓝 (∫ ω, spatialMean β s r ω ^ 2 ∂μ')) ∧
      Tendsto (fun N ↦
          ∫ ω, ∑ n ∈ Finset.range N,
            cauchyTerm
              (taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω))
              (taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω)) n ∂μ')
        atTop (𝓝 (∫ ω, spatialMean β s r ω ^ 2 ∂μ')) ∧
      Tendsto (fun N ↦
          variance (fun ω ↦ ∑ n ∈ Finset.range N,
            taylorTermC mR α (weightedNumerator β s r ω) (weightedDenominator β s ω) n) μ')
        atTop (𝓝 (variance (spatialMean β s r) μ')) ∧
      variance (spatialMean β s r) μ' ≤ ∫ ω, spatialMean β s r ω ^ 2 ∂μ' := by
  intro μ'
  let A : Set Ω := {ω | 0 < weightedDenominator β s ω}
  have hS_meas : AEMeasurable (weightedDenominator β s) μ :=
    aemeasurable_weightedDenominator fun i ↦ (hs i).aemeasurable
  have hA_ne0 : μ A ≠ 0 := fun hA0 ↦ by
    have hnonpos : ∀ᵐ ω ∂μ, weightedDenominator β s ω ≤ 0 := by
      rw [ae_iff]; simpa [A, not_le] using hA0
    have hzero : ∀ᵐ ω ∂μ, weightedDenominator β s ω = 0 := by
      filter_upwards [hnonpos,
        weightedDenominator_nonneg_ae (fun i ↦ (hβ_pos i).le) hs] with ω h1 h2
      exact le_antisymm h1 h2
    have hint0 := integral_eq_zero_of_ae hzero
    rw [integral_weightedDenominator_eq_alpha hβ_sum hs] at hint0
    linarith
  have : IsProbabilityMeasure μ' := cond_isProbabilityMeasure hA_ne0
  have hA_ae : ∀ᵐ ω ∂μ', 0 < weightedDenominator β s ω :=
    ae_cond_mem₀ (hS_meas.nullMeasurable measurableSet_Ioi)
  have hR_mem : MemLp (weightedNumerator β s r) 2 μ' :=
    ((memLp_weightedNumerator hs hr).restrict A).smul_measure (ENNReal.inv_ne_top.mpr hA_ne0)
  let βmin : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty β
  have hle1 : ∀ᵐ ω ∂μ', weightedDenominator β s ω ≤ 1 := by
    have h1 := weightedDenominator_le_sum_ae (fun i ↦ (hβ_pos i).le) hs
    rw [hβ_sum] at h1
    exact h1.filter_mono cond_absolutelyContinuous.ae_le
  have hbool : ∀ᵐ ω ∂μ', ∀ i, s i ω = 0 ∨ s i ω = 1 :=
    (ae_all_iff.mpr fun i ↦ (hs i).ae_eq_zero_or_one).filter_mono cond_absolutelyContinuous.ae_le
  have hbound' : ∀ᵐ ω ∂μ', βmin ≤ weightedDenominator β s ω ∧ weightedDenominator β s ω ≤ 1 := by
    filter_upwards [hA_ae, hle1, hbool] with ω hpos hhi hω_bool
    exact ⟨inf'_le_weightedDenominator_of_ne_zero hβ_pos hω_bool hpos.ne', hhi⟩
  have hmain := tendsto_integral_taylor_of_Ioc_one_half_lt (mR := mR) hR_mem
    (hS_meas.mono_ac cond_absolutelyContinuous) hα
    ⟨βmin, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ_pos i, hbound'⟩
  simp_rw [← spatialMean_eq_ratioMap] at hmain
  exact ⟨inferInstance, hA_ae, hmain⟩

end DominatedConvergence

end Papers.arxiv_2304_04249
