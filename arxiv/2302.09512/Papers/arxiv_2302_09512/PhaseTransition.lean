module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs
public import Papers.arxiv_2302_09512.Moments
public import Papers.arxiv_2302_09512.SecondMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase Transition, Critical-Density Bounds, and Exponential Domains (`arXiv:2302.09512v9`)

This module proves the main Section 2 satisfiability results for standard Model RB:

* **Theorem 2.1** (`theorem_phase_transition_xu2000`, `Hard-examples-exist.tex:119-126`):
  sharp satisfiability phase transition at $r_{cr} = -1 / \ln(1 - p)$ for $\alpha > 1/k$ and
  $k \ge 1/(1-p)$.
* **Lemma 2.2** (`lemma_onethird`, `Hard-examples-exist.tex:137-164`): at critical density
  $\mathbf{E}[X] \to 1/2$ with $\mathbf{E}[X] \le 1/2$, eventually
  $1/3 \le \mathbf{Pr}(I \text{ is SAT}) \le 1/2$ (proved via Bonferroni's inequality giving
  $3/8 - o(1) \ge 1/3$, bypassing the finite-$n$ slack in the paper's Cauchy–Schwarz step at
  line 163).
* **Corollary 2.3** (`corollary_solutionpair`, `Hard-examples-exist.tex:166-176`): eventually
  $1/6 \le \mathbf{Pr}(X = 1)$.
* **Unconditional non-vacuity** (`exists_critical_seq`): for every `P : ModelRBParams`, integer
  sequences $(d_n, m_n, t_n)$ exist satisfying all critical-density hypotheses.
* **Remark** (`remark_exponential_domain`, `Hard-examples-exist.tex:220-227`): critical-density
  bounds hold for exponential domain sizes $d_n = \lceil \beta^n \rceil$ ($\beta > 1$).
* **Formalization note** (`block_diagonal_second_moment_diverges`, `Hard-examples-exist.tex:111`):
  for $k = 2$, $p = 1/2$, a block-diagonal permitted set permuted only on the first coordinate
  has $\mathbf{E}[X^2] = \Omega(n d^{1 - 1/(2\ln 2)}) \to \infty$.

## Main results

* `theorem_phase_transition_xu2000`, `lemma_onethird`, `corollary_solutionpair`,
  `exists_critical_seq`, `remark_exponential_domain`, `block_diagonal_second_moment_diverges`.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-! ### Finite-Support Probabilistic Inequalities -/

/-- Bonferroni lower bound for any `ℕ`-valued random variable on a finite probability space:
$\mathbf{Pr}(X > 0) \ge \frac{3}{2} \mathbf{E}[X] - \frac{1}{2} \mathbf{E}[X^2]$. -/
theorem prob_pos_ge_bonferroni {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℕ) :
    (3 / 2 : ℝ) * (∑ a : α, (μ a).toReal * (X a : ℝ)) -
      (1 / 2 : ℝ) * (∑ a : α, (μ a).toReal * (X a : ℝ) ^ 2) ≤
      (μ.toOuterMeasure {a | 0 < X a}).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun a _ => by by_cases h : 0 < X a <;> simp [Set.indicator, h,
      PMF.apply_ne_top])]
  have hrew :
      (3 / 2 : ℝ) * (∑ a : α, (μ a).toReal * (X a : ℝ)) -
        (1 / 2 : ℝ) * (∑ a : α, (μ a).toReal * (X a : ℝ) ^ 2) =
        ∑ a : α, (μ a).toReal * ((3 / 2 : ℝ) * (X a : ℝ) - (1 / 2 : ℝ) * (X a : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hrew]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
  by_cases h0 : 0 < X a
  · rw [Set.indicator_of_mem (show a ∈ {a | 0 < X a} from h0)]
    have hpt : (3 / 2 : ℝ) * (X a : ℝ) - (1 / 2 : ℝ) * (X a : ℝ) ^ 2 ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (X a : ℝ) := by exact_mod_cast h0
      have hcase : X a = 1 ∨ 2 ≤ X a := by omega
      rcases hcase with hx1 | hx2
      · rw [hx1]; norm_num
      · have h2 : (2 : ℝ) ≤ (X a : ℝ) := by exact_mod_cast hx2
        nlinarith
    nlinarith
  · have hx0 : X a = 0 := by omega
    rw [Set.indicator_of_notMem (show a ∉ {a | 0 < X a} from h0), ENNReal.toReal_zero, hx0]
    norm_num

/-- Pointwise inequality for unique solutions:
$\mathbf{Pr}(X = 1) \ge 2 \mathbf{Pr}(X > 0) - \mathbf{E}[X]$. -/
theorem prob_eq_one_ge_two_mul_pos_sub_expected {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℕ) :
    2 * (μ.toOuterMeasure {a | 0 < X a}).toReal -
      (∑ a : α, (μ a).toReal * (X a : ℝ)) ≤
      (μ.toOuterMeasure {a | X a = 1}).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun a _ => by by_cases h : 0 < X a <;> simp [Set.indicator, h,
      PMF.apply_ne_top]),
    ENNReal.toReal_sum (fun a _ => by by_cases h : X a = 1 <;> simp [Set.indicator, h,
      PMF.apply_ne_top])]
  have hrew :
      2 * (∑ a : α, (Set.indicator {a | 0 < X a} μ a).toReal) -
        (∑ a : α, (μ a).toReal * (X a : ℝ)) =
        ∑ a : α, (2 * (Set.indicator {a | 0 < X a} μ a).toReal - (μ a).toReal * (X a : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrew]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
  by_cases hx0 : X a = 0
  · simp [Set.indicator_of_notMem, hx0]
  · by_cases hx1 : X a = 1
    · simp only [Set.indicator_of_mem (show a ∈ {a | 0 < X a} by simp [hx1]),
        Set.indicator_of_mem (show a ∈ {a | X a = 1} from hx1), hx1, Nat.cast_one, mul_one]
      linarith
    · have hge2 : (2 : ℝ) ≤ (X a : ℝ) := by exact_mod_cast (show 2 ≤ X a by omega)
      simp only [Set.indicator_of_mem (show a ∈ {a | 0 < X a} by simp; omega),
        Set.indicator_of_notMem (show a ∉ {a | X a = 1} from hx1), ENNReal.toReal_zero]
      nlinarith

/-- Paley–Zygmund (Cauchy–Schwarz) second-moment inequality:
$\mathbf{E}[X]^2 \le \mathbf{Pr}(X > 0) \cdot \mathbf{E}[X^2]$. -/
theorem expected_sq_le_prob_pos_mul_secondMoment {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℕ) :
    (∑ a : α, (μ a).toReal * (X a : ℝ)) ^ 2 ≤
      (μ.toOuterMeasure {a | 0 < X a}).toReal *
        (∑ a : α, (μ a).toReal * (X a : ℝ) ^ 2) := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun a _ => by by_cases h : 0 < X a <;> simp [Set.indicator, h,
      PMF.apply_ne_top])]
  let f : α → ℝ := fun a => if 0 < X a then Real.sqrt (μ a).toReal else 0
  let g : α → ℝ := fun a => Real.sqrt (μ a).toReal * (X a : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  have hfg : ∑ a : α, f a * g a = ∑ a : α, (μ a).toReal * (X a : ℝ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [f, g]
    by_cases h0 : 0 < X a
    · rw [ite_eq_left h0, ← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    · have hx0 : X a = 0 := by omega
      simp [hx0]
  have hf2 : ∑ a : α, f a ^ 2 = ∑ a : α, (Set.indicator {a | 0 < X a} μ a).toReal := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [f]
    by_cases h0 : 0 < X a
    · rw [ite_eq_left h0, Real.sq_sqrt ENNReal.toReal_nonneg,
        Set.indicator_of_mem (show a ∈ {a | 0 < X a} from h0)]
    · rw [ite_eq_right h0, zero_pow two_ne_zero,
        Set.indicator_of_notMem (show a ∉ {a | 0 < X a} from h0), ENNReal.toReal_zero]
  have hg2 : ∑ a : α, g a ^ 2 = ∑ a : α, (μ a).toReal * (X a : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [g, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hfg, hf2, hg2] at hcs
  exact hcs

/-! ### Theorem 2.1 (Xu–Li 2000 Sharp Phase Transition, `Hard-examples-exist.tex:119-126`) -/

/-- **Theorem 2.1** (`Hard-examples-exist.tex:119-126`, Xu–Li 2000):
For $k \ge 2$, $0 < p < 1$, $k \ge 1/(1-p)$, $\alpha > 1/k$, and standard Model RB sequences
$(d_n, m_n, t_n)$ with $d_n \ge n^\alpha$, $\ln d_n \le n^{(\alpha k - 1)/4}$,
$p_n = 1 - t_n / d_n^k \to p$, and $m_n / (n \ln d_n) \to r > 0$:
* if $r > r_{cr}(p)$, then $\mathbf{Pr}(I_n \text{ is SAT}) \to 0$;
* if $r < r_{cr}(p)$, then $\mathbf{Pr}(I_n \text{ is SAT}) \to 1$. -/
theorem theorem_phase_transition_xu2000 {k : ℕ} {p α r : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp1 : p < 1) (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hα : 1 / (k : ℝ) < α) (hr0 : 0 < r)
    {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ (d n : ℝ))
    (hd_le : ∀ᶠ n : ℕ in atTop, Real.log (d n : ℝ) ≤ (n : ℝ) ^ ((α * (k : ℝ) - 1) / 4))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)) atTop (𝓝 p))
    (hm_lim : Tendsto (fun n => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) atTop (𝓝 r)) :
    (rCr p < r →
      ∀ (prob : ℕ → ℝ),
        (∀ᶠ n : ℕ in atTop, ∃ (h1 : k ≤ n) (h2 : t n ≤ (d n) ^ k),
          prob n = ((modelRBPMF n (d n) k (m n) (t n) h1 h2).toOuterMeasure
            {I | I.IsSatisfiable}).toReal) →
        Tendsto prob atTop (𝓝 0)) ∧
    (r < rCr p →
      ∀ (prob : ℕ → ℝ),
        (∀ᶠ n : ℕ in atTop, ∃ (h1 : k ≤ n) (h2 : t n ≤ (d n) ^ k),
          prob n = ((modelRBPMF n (d n) k (m n) (t n) h1 h2).toOuterMeasure
            {I | I.IsSatisfiable}).toReal) →
        Tendsto prob atTop (𝓝 1)) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)
  have h1mp : 0 < 1 - p := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hα_pos : 0 < α := lt_trans (div_pos zero_lt_one hk_pos) hα
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hlogd_atTop : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlogd_ge
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hα_pos)
  constructor
  · -- Supercritical direction: r > rCr p ⟹ Pr[SAT] ≤ E[X] → 0
    intro hr_gt prob hprob
    have hneg_log_pos : 0 < -Real.log (1 - p) := by
      have := Real.log_neg h1mp (by linarith); linarith
    have hgap : 0 < r * (-Real.log (1 - p)) - 1 := by
      rw [rCr_eq] at hr_gt
      have := (div_lt_iff₀ hneg_log_pos).mp hr_gt
      linarith
    have hprod_lim : Tendsto (fun n : ℕ =>
        ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (-Real.log (1 - pn n)) - 1)
        atTop (𝓝 (r * (-Real.log (1 - p)) - 1)) := by
      have hlog1mp : Tendsto (fun n : ℕ => -Real.log (1 - pn n)) atTop (𝓝 (-Real.log (1 - p))) :=
        ((Real.continuousAt_log h1mp.ne').tendsto.comp (tendsto_const_nhds.sub hp_lim)).neg
      exact (hm_lim.mul hlog1mp).sub tendsto_const_nhds
    have hexp_lim : Tendsto (fun n : ℕ =>
        (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n)) atTop (𝓝 0) := by
      have hlog_atBot : Tendsto (fun n : ℕ =>
          Real.log ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n))) atTop atBot := by
        have hupper : ∀ᶠ n : ℕ in atTop,
            Real.log ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n)) ≤
              -((r * (-Real.log (1 - p)) - 1) / 2) * ((n : ℝ) * Real.log (d n : ℝ)) := by
          filter_upwards [hd_ge, ht_pos, ht_lt,
            hprod_lim.eventually (lt_mem_nhds (by linarith : (r * (-Real.log (1 - p)) - 1) / 2 <
              r * (-Real.log (1 - p)) - 1)),
            eventually_ge_atTop 2] with n hdn ht0 htl hprod hn2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
          have hu_pos : 0 < (t n : ℝ) / ((d n : ℝ) ^ k) :=
            div_pos (by exact_mod_cast ht0) (pow_pos hd_pos k)
          have h1mpn : 1 - pn n = (t n : ℝ) / ((d n : ℝ) ^ k) := by simp only [pn]; ring
          rw [Real.log_mul (pow_pos hd_pos n).ne' (pow_pos hu_pos (m n)).ne',
            Real.log_pow, Real.log_pow, ← h1mpn]
          have hld_pos : 0 < Real.log (d n : ℝ) := by
            have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
            rw [Real.log_rpow hn_pos] at h1; linarith [mul_pos hα_pos hln]
          have hrew : (n : ℝ) * Real.log (d n : ℝ) + (m n : ℝ) * Real.log (1 - pn n) =
              -(((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (-Real.log (1 - pn n)) - 1) *
                ((n : ℝ) * Real.log (d n : ℝ)) := by
            field_simp [hn_pos.ne', hld_pos.ne']; ring
          rw [hrew]
          have hmul := mul_le_mul_of_nonneg_right hprod.le (mul_pos hn_pos hld_pos).le
          linarith
        refine tendsto_atBot_mono' atTop hupper ?_
        have hden : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (d n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogd_atTop
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hden
      have hexp := Real.tendsto_exp_atBot.comp hlog_atBot
      refine hexp.congr' ?_
      filter_upwards [hd_ge, ht_pos, eventually_ge_atTop 2] with n hdn ht0 hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
      exact Real.exp_log (mul_pos (pow_pos hd_pos n)
        (pow_pos (div_pos (by exact_mod_cast ht0) (pow_pos hd_pos k)) (m n)))
    refine squeeze_zero' ?_ ?_ hexp_lim
    · filter_upwards [hprob] with n ⟨h1, h2, hpeq⟩
      rw [hpeq]; exact ENNReal.toReal_nonneg
    · filter_upwards [hprob, hd_ge, eventually_ge_atTop 2] with n ⟨h1, h2, hpeq⟩ hdn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hd_pos : 0 < d n := by
        have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
        exact_mod_cast this
      rw [hpeq]
      exact prob_isSatisfiable_le_expected h1 h2 hd_pos
  · -- Subcritical direction: r < rCr p ⟹ Pr[SAT] ≥ E[X]^2 / E[X^2] ≥ (∑ G(S))⁻¹ → 1
    intro hr_lt prob hprob
    have hsumG := sum_G_tendsto_one_of_lt_rCr hk hp0 hp1 hkp hα hr0 hr_lt hd_ge hd_le hp_lim hm_lim
    have hinvG : Tendsto (fun n =>
        (∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S)⁻¹) atTop (𝓝 1) := by
      simpa using hsumG.inv₀ one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinvG tendsto_const_nhds ?_ ?_
    · filter_upwards [hprob, hd_ge, ht_pos, ht_lt,
        eventually_ge_atTop 2] with n ⟨h1, h2, hpeq⟩ hdn ht0 htl hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hd_pos : 0 < d n := by
        have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
        exact_mod_cast this
      rw [hpeq]
      let μ := modelRBPMF n (d n) k (m n) (t n) h1 h2
      have hEX := expectedSolCount_eq (m := m n) h1 h2 hd_pos
      have hEX_pos : 0 < (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n) := by
        have : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd_pos
        have : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht0
        positivity
      have hratio := secondMomentRatio_le_sum_G (m := m n) h1 ht0 htl hd_pos
      have hcs := expected_sq_le_prob_pos_mul_secondMoment μ RBInstance.solCount
      have hEX2_pos : 0 < ∑ I : RBInstance n (d n) k (m n),
        (μ I).toReal * (I.solCount : ℝ) ^ 2 := by
        have hprob_le1 : (μ.toOuterMeasure {I | 0 < I.solCount}).toReal ≤ 1 := by
          have := Cslib.Probability.PMF.toOuterMeasure_le_one μ {I | 0 < I.solCount}
          exact (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt this ENNReal.one_lt_top))
            ENNReal.one_ne_top).mpr this
        have hpos_sq : 0 < (∑ I, (μ I).toReal * (I.solCount : ℝ)) ^ 2 := by rw [hEX]; positivity
        nlinarith [ENNReal.toReal_nonneg (a := μ.toOuterMeasure {I | 0 < I.solCount})]
      have hprob_ge :
          ((∑ I, (μ I).toReal * (I.solCount : ℝ)) ^ 2 /
            (∑ I, (μ I).toReal * (I.solCount : ℝ) ^ 2)) ≤
            (μ.toOuterMeasure {I | 0 < I.solCount}).toReal := by
        rw [div_le_iff₀ hEX2_pos]; linarith
      have hset : ({I : RBInstance n (d n) k (m n) | I.IsSatisfiable}) =
          {I : RBInstance n (d n) k (m n) | 0 < I.solCount} := by
        ext I; exact I.isSatisfiable_iff_solCount_pos
      rw [hset]
      refine le_trans ?_ hprob_ge
      have hinv_le : (∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S)⁻¹ ≤
          ((∑ I, (μ I).toReal * (I.solCount : ℝ) ^ 2) /
            ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n)) ^ 2)⁻¹ :=
        inv_anti₀ (div_pos hEX2_pos (sq_pos_of_pos hEX_pos)) (by simpa [pn, μ] using hratio)
      refine hinv_le.trans_eq ?_
      rw [hEX, inv_div]
    · filter_upwards [hprob] with n ⟨h1, h2, hpeq⟩
      rw [hpeq]
      have hle := Cslib.Probability.PMF.toOuterMeasure_le_one
        (modelRBPMF n (d n) k (m n) (t n) h1 h2) {I | I.IsSatisfiable}
      simpa using (ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr hle

/-! ### Lemma 2.2 (`lem:onethird`) and Corollary 2.3 (`lem:solutionpair`) -/

/-- Critical-density second-moment convergence: under `ModelRBParams` and critical density
$\mathbf{E}[X_n] \to 1/2$, we have $\sum_{S=0}^n G(S) \to 3$. -/
theorem sum_G_critical_tendsto_three (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    Tendsto (fun n =>
      ∑ S ∈ Finset.range (n + 1),
        modelRBG n (d n) P.k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) S)
      atTop (𝓝 3) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)
  have hmid := sum_G_middle_tendsto_zero P.hk P.hp0 P.hp1 P.hkp P.hα1 P.hω (by norm_num)
    hd_ge ht_pos ht_lt hp_lim hE_lim
  have hG0 : Tendsto (fun n => modelRBG n (d n) P.k (m n) (pn n) 0) atTop (𝓝 1) := by
    have hnd : Tendsto (fun n : ℕ => (n : ℝ) / (d n : ℝ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - P.α)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (show 0 < P.α - 1 by linarith [P.hα1])).comp
          tendsto_natCast_atTop_atTop
        simpa [Function.comp_def, show -(P.α - 1) = 1 - P.α by ring] using this
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hpow
      filter_upwards [hd_ge, eventually_ge_atTop 1] with n hdn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
      rw [div_le_iff₀ hd_pos]
      calc (n : ℝ) = (n : ℝ) ^ (1 - P.α) * (n : ℝ) ^ P.α := by
            rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 - P.α) * (d n : ℝ) :=
            mul_le_mul_of_nonneg_left hdn (Real.rpow_nonneg hn_pos.le _)
    have hbern : ∀ᶠ n : ℕ in atTop,
        1 - (n : ℝ) / (d n : ℝ) ≤ (1 - 1 / (d n : ℝ)) ^ n ∧
        (1 - 1 / (d n : ℝ)) ^ n ≤ 1 := by
      filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
      have hd_ge1 : (1 : ℝ) ≤ (d n : ℝ) :=
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) P.alpha_pos.le).trans hdn
      have h1d : 0 ≤ 1 - 1 / (d n : ℝ) := by rw [sub_nonneg, div_le_one hd_pos]; exact hd_ge1
      constructor
      · have hbern_aux : ∀ m : ℕ, 1 - (m : ℝ) / (d n : ℝ) ≤ (1 - 1 / (d n : ℝ)) ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, Nat.cast_succ]
            have hstep : (1 - (m : ℝ) / (d n : ℝ)) * (1 - 1 / (d n : ℝ)) ≤
                (1 - 1 / (d n : ℝ)) ^ m * (1 - 1 / (d n : ℝ)) :=
              mul_le_mul_of_nonneg_right ih h1d
            have hexp : 1 - ((m : ℝ) + 1) / (d n : ℝ) ≤
                (1 - (m : ℝ) / (d n : ℝ)) * (1 - 1 / (d n : ℝ)) := by
              have hnn : 0 ≤ (m : ℝ) / (d n : ℝ) * (1 / (d n : ℝ)) := by positivity
              have hrew : (1 - (m : ℝ) / (d n : ℝ)) * (1 - 1 / (d n : ℝ)) =
                  1 - ((m : ℝ) + 1) / (d n : ℝ) + (m : ℝ) / (d n : ℝ) * (1 / (d n : ℝ)) := by ring
              linarith
            exact hexp.trans hstep
        exact hbern_aux n
      · exact pow_le_one₀ h1d (by linarith [div_pos zero_lt_one hd_pos])
    have hlim1 : Tendsto (fun n : ℕ => (1 - 1 / (d n : ℝ)) ^ n) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hnd)
        tendsto_const_nhds (hbern.mono fun _ h => h.1) (hbern.mono fun _ h => h.2)
    refine hlim1.congr' (Eventually.of_forall fun n => ?_)
    exact (modelRBG_zero (by have := P.hk; omega)).symm
  have hGn : Tendsto (fun n => modelRBG n (d n) P.k (m n) (pn n) n) atTop (𝓝 2) := by
    have hinv : Tendsto (fun n => ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))⁻¹)
        atTop (𝓝 2) := by simpa using hE_lim.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    refine hinv.congr' ?_
    filter_upwards [hd_ge, ht_pos, ht_lt, eventually_ge_atTop P.k,
      eventually_ge_atTop 2] with n hdn ht0 htl hkn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : 0 < d n := by
      have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
      exact_mod_cast this
    have hpn_lt : pn n < 1 := by
      simp only [pn, sub_lt_self_iff]
      exact div_pos (by exact_mod_cast ht0) (pow_pos (by exact_mod_cast hd_pos) P.k)
    rw [modelRBG_self hkn hd_pos hpn_lt]
    simp only [pn, sub_sub_cancel]
  -- Combine G(0) + ∑_{1..n-1} G(S) + G(n) → 1 + 0 + 2 = 3
  have hsplit : ∀ᶠ n : ℕ in atTop,
      (∑ S ∈ Finset.range (n + 1), modelRBG n (d n) P.k (m n) (pn n) S) =
        modelRBG n (d n) P.k (m n) (pn n) 0 +
        (∑ S ∈ Finset.Icc 1 (n - 1), modelRBG n (d n) P.k (m n) (pn n) S) +
        modelRBG n (d n) P.k (m n) (pn n) n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have h1 : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
      ext S; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsum : Tendsto (fun n =>
      modelRBG n (d n) P.k (m n) (pn n) 0 +
      (∑ S ∈ Finset.Icc 1 (n - 1), modelRBG n (d n) P.k (m n) (pn n) S) +
      modelRBG n (d n) P.k (m n) (pn n) n) atTop (𝓝 3) := by
    have := (hG0.add hmid).add hGn
    norm_num at this
    exact this
  exact hsum.congr' (hsplit.mono fun _ h => h.symm)

/-- **Lemma 2.2** (`lem:onethird`, `Hard-examples-exist.tex:137-164`):
For every `P : ModelRBParams` and critical-density sequence `(d_n, m_n, t_n)` with
$\mathbf{E}[X_n] \le 1/2$ and $\mathbf{E}[X_n] \to 1/2$, eventually
$1/3 \le \mathbf{Pr}(I_n \text{ is SAT}) \le 1/2$.
(Proved via Bonferroni's inequality giving $3/8 - o(1) \ge 1/3$.) -/
theorem lemma_onethird (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_le : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2)
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (h1 : P.k ≤ n) (h2 : t n ≤ (d n) ^ P.k),
        (1 / 3 : ℝ) ≤ ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
          {I | I.IsSatisfiable}).toReal ∧
        ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
          {I | I.IsSatisfiable}).toReal ≤ 1 / 2 := by
  have hG3 := sum_G_critical_tendsto_three P hd_ge ht_pos ht_lt hp_lim hE_lim
  have hBonf : Tendsto (fun n =>
      (3 / 2 : ℝ) * ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)) -
        (1 / 2 : ℝ) * (((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)) ^ 2 *
          ∑ S ∈ Finset.range (n + 1),
            modelRBG n (d n) P.k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) S))
      atTop (𝓝 (3 / 8)) := by
    have := (hE_lim.const_mul (3 / 2 : ℝ)).sub (((hE_lim.pow 2).mul hG3).const_mul (1 / 2 : ℝ))
    norm_num at this
    exact this
  filter_upwards [hd_ge, ht_pos, ht_lt, hE_le,
    hBonf.eventually (lt_mem_nhds (by norm_num : (1 / 3 : ℝ) < 3 / 8)),
    eventually_ge_atTop P.k, eventually_ge_atTop 2] with n hdn ht0 htl hEl hB hkn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : 0 < d n := by
    have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
    exact_mod_cast this
  refine ⟨hkn, htl.le, ?_, ?_⟩
  · let μ := modelRBPMF n (d n) P.k (m n) (t n) hkn htl.le
    have hEX := expectedSolCount_eq (m := m n) hkn htl.le hd_pos
    have hEX2 := secondMomentRatio_le_sum_G (m := m n) hkn ht0 htl hd_pos
    have hEX_pos : 0 < (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) := by
      have : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd_pos
      have : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht0
      positivity
    have hEX2_le : ∑ I, (μ I).toReal * (I.solCount : ℝ) ^ 2 ≤
        ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)) ^ 2 *
          ∑ S ∈ Finset.range (n + 1),
            modelRBG n (d n) P.k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) S := by
      have := (div_le_iff₀ (sq_pos_of_pos hEX_pos)).mp hEX2
      linarith
    have hprob := prob_pos_ge_bonferroni μ RBInstance.solCount
    have hset : ({I : RBInstance n (d n) P.k (m n) | I.IsSatisfiable}) =
        {I : RBInstance n (d n) P.k (m n) | 0 < I.solCount} := by
      ext I; exact I.isSatisfiable_iff_solCount_pos
    rw [hset]
    rw [hEX] at hprob
    linarith
  · exact (prob_isSatisfiable_le_expected hkn htl.le hd_pos).trans hEl

/-- **Corollary 2.3** (`lem:solutionpair`, `Hard-examples-exist.tex:166-176`):
Under the hypotheses of Lemma 2.2, eventually $\mathbf{Pr}(X_n = 1) \ge 1/6$. -/
theorem corollary_solutionpair (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_le : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2)
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (h1 : P.k ≤ n) (h2 : t n ≤ (d n) ^ P.k),
        (1 / 6 : ℝ) ≤ ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
          {I | I.solCount = 1}).toReal := by
  have h13 := lemma_onethird P hd_ge ht_pos ht_lt hp_lim hE_le hE_lim
  filter_upwards [h13, hE_le, hd_ge, eventually_ge_atTop 2] with n ⟨h1, h2, hsat_ge, _⟩ hEl hdn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : 0 < d n := by
    have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
    exact_mod_cast this
  refine ⟨h1, h2, ?_⟩
  let μ := modelRBPMF n (d n) P.k (m n) (t n) h1 h2
  have huniq := prob_eq_one_ge_two_mul_pos_sub_expected μ RBInstance.solCount
  have hEX := expectedSolCount_eq (m := m n) h1 h2 hd_pos
  have hset : ({I : RBInstance n (d n) P.k (m n) | I.IsSatisfiable}) =
      {I : RBInstance n (d n) P.k (m n) | 0 < I.solCount} := by
    ext I; exact I.isSatisfiable_iff_solCount_pos
  rw [← hset, hEX] at huniq
  linarith

/-! ### Unconditional Non-Vacuity Witness and Exponential Domain Remark -/

/-- Unconditional existence of critical-density integer sequences `(d, m, t)` for every
`P : ModelRBParams`, showing that `lemma_onethird`, `corollary_solutionpair`, and `lemma_selfunsat`
are jointly non-vacuous. -/
theorem exists_critical_seq (P : ModelRBParams) :
    ∃ (d m t : ℕ → ℕ),
      (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < t n) ∧
      (∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k) ∧
      Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p) ∧
      (∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2) ∧
      Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
        atTop (𝓝 (1 / 2)) := by
  have hlog_pos : 0 < -Real.log (1 - P.p) := P.neg_log_one_sub_p_pos
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  let m : ℕ → ℕ := fun n =>
    ⌈((n : ℝ) * Real.log ((n : ℝ) ^ P.α + 1) + Real.log 2) / (-Real.log (1 - P.p))⌉₊
  let X : ℕ → ℝ := fun n =>
    Real.exp (((m n : ℝ) * (-Real.log (1 - P.p)) - Real.log 2) / (n : ℝ))
  let d : ℕ → ℕ := fun n => ⌊X n⌋₊
  let t : ℕ → ℕ := fun n => ⌊(1 - P.p) * ((d n : ℝ) ^ P.k)⌋₊
  have hX_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α + 1 ≤ X n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnum_le : (n : ℝ) * Real.log ((n : ℝ) ^ P.α + 1) + Real.log 2 ≤
        (m n : ℝ) * (-Real.log (1 - P.p)) := by
      have hceil := Nat.le_ceil
        (((n : ℝ) * Real.log ((n : ℝ) ^ P.α + 1) + Real.log 2) / (-Real.log (1 - P.p)))
      exact (div_le_iff₀ hlog_pos).mp hceil
    have hdiv : Real.log ((n : ℝ) ^ P.α + 1) ≤
        ((m n : ℝ) * (-Real.log (1 - P.p)) - Real.log 2) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have hpos_in : 0 < (n : ℝ) ^ P.α + 1 := by positivity
    calc (n : ℝ) ^ P.α + 1 = Real.exp (Real.log ((n : ℝ) ^ P.α + 1)) := (Real.exp_log hpos_in).symm
      _ ≤ X n := Real.exp_le_exp.mpr hdiv
  have hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ) := by
    filter_upwards [hX_ge] with n hX
    have hlt := Nat.lt_floor_add_one (X n)
    linarith
  have hd_le_X : ∀ n, (d n : ℝ) ≤ X n := fun n =>
    Nat.floor_le (Real.exp_pos _).le
  have hX_exact : ∀ n, 1 ≤ n → (X n) ^ n * (1 - P.p) ^ (m n) = 1 / 2 := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1 : (X n) ^ n = Real.exp ((m n : ℝ) * (-Real.log (1 - P.p)) - Real.log 2) := by
      simp only [X]
      rw [← Real.exp_nat_mul]
      congr 1; field_simp [hn_pos.ne']
    have h2 : (1 - P.p) ^ (m n) = Real.exp (-((m n : ℝ) * (-Real.log (1 - P.p)))) := by
      conv_lhs => rw [← Real.exp_log h1mp]
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1, h2, ← Real.exp_add]
    have hsum : (m n : ℝ) * (-Real.log (1 - P.p)) - Real.log 2 +
        -((m n : ℝ) * (-Real.log (1 - P.p))) = -Real.log 2 := by ring
    rw [hsum, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n := by
    have hdk_atTop : Tendsto (fun n : ℕ => (1 - P.p) * ((d n : ℝ) ^ P.k)) atTop atTop := by
      have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
        tendsto_atTop_mono' atTop hd_ge
          ((tendsto_rpow_atTop P.alpha_pos).comp tendsto_natCast_atTop_atTop)
      have hpow : Tendsto (fun n : ℕ => (d n : ℝ) ^ P.k) atTop atTop := by
        have := (tendsto_rpow_atTop P.k_pos).comp hd_atTop
        simpa [Function.comp_def, Real.rpow_natCast] using this
      exact hpow.const_mul_atTop h1mp
    filter_upwards [hdk_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hge
    have : 2 ≤ t n := Nat.le_floor hge
    omega
  have ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k := by
    have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop hd_ge
        ((tendsto_rpow_atTop P.alpha_pos).comp tendsto_natCast_atTop_atTop)
    have hdk_atTop : Tendsto (fun n : ℕ => P.p * ((d n : ℝ) ^ P.k)) atTop atTop := by
      have hpow : Tendsto (fun n : ℕ => (d n : ℝ) ^ P.k) atTop atTop := by
        have := (tendsto_rpow_atTop P.k_pos).comp hd_atTop
        simpa [Function.comp_def, Real.rpow_natCast] using this
      exact hpow.const_mul_atTop P.hp0
    filter_upwards [hdk_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hge
    have h1 : (t n : ℝ) ≤ (1 - P.p) * ((d n : ℝ) ^ P.k) := Nat.floor_le (by positivity)
    have h2 : (t n : ℝ) < (d n : ℝ) ^ P.k := by linarith
    exact_mod_cast h2
  have hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p) := by
    have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop hd_ge
        ((tendsto_rpow_atTop P.alpha_pos).comp tendsto_natCast_atTop_atTop)
    have hdk_atTop : Tendsto (fun n : ℕ => (d n : ℝ) ^ P.k) atTop atTop := by
      have := (tendsto_rpow_atTop P.k_pos).comp hd_atTop
      simpa [Function.comp_def, Real.rpow_natCast] using this
    have hinv : Tendsto (fun n : ℕ => ((d n : ℝ) ^ P.k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdk_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv) ?_ ?_
    · filter_upwards [hd_ge, eventually_ge_atTop 1] with n hdn hn1
      have hd_pos : (0 : ℝ) < (d n : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) P.α) hdn
      have h1 : (t n : ℝ) ≤ (1 - P.p) * ((d n : ℝ) ^ P.k) := Nat.floor_le (by positivity)
      have h2 : (t n : ℝ) / ((d n : ℝ) ^ P.k) ≤ 1 - P.p :=
        (div_le_iff₀ (pow_pos hd_pos P.k)).mpr h1
      linarith
    · filter_upwards [hd_ge, eventually_ge_atTop 1] with n hdn hn1
      have hd_pos : (0 : ℝ) < (d n : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) P.α) hdn
      have h1 : (1 - P.p) * ((d n : ℝ) ^ P.k) - 1 ≤ (t n : ℝ) := by
        linarith [Nat.lt_floor_add_one ((1 - P.p) * ((d n : ℝ) ^ P.k))]
      have h2 : 1 - P.p - ((d n : ℝ) ^ P.k)⁻¹ ≤ (t n : ℝ) / ((d n : ℝ) ^ P.k) := by
        rw [le_div_iff₀ (pow_pos hd_pos P.k)]
        have hrew : (1 - P.p - ((d n : ℝ) ^ P.k)⁻¹) * ((d n : ℝ) ^ P.k) =
            (1 - P.p) * ((d n : ℝ) ^ P.k) - 1 := by field_simp [(pow_pos hd_pos P.k).ne']
        linarith
      linarith
  have hE_le : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2 := by
    filter_upwards [hd_ge, eventually_ge_atTop 1] with n hdn hn1
    have hd_pos : (0 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) P.α) hdn
    have hu_le : (t n : ℝ) / ((d n : ℝ) ^ P.k) ≤ 1 - P.p :=
      (div_le_iff₀ (pow_pos hd_pos P.k)).mpr (Nat.floor_le (by positivity))
    calc (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)
        ≤ (X n) ^ n * (1 - P.p) ^ (m n) :=
          mul_le_mul (pow_le_pow_left₀ hd_pos.le (hd_le_X n) n)
            (pow_le_pow_left₀ (by positivity) hu_le (m n)) (by positivity) (by positivity)
      _ = 1 / 2 := hX_exact n hn1
  have hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2)) := by
    have hlog_lim : Tendsto (fun n : ℕ =>
        Real.log ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)))
        atTop (𝓝 (Real.log (1 / 2))) := by
      have hdiff : Tendsto (fun n : ℕ =>
          Real.log (1 / 2) - Real.log ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)))
          atTop (𝓝 0) := by
        have hdk_ge2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (1 - P.p) * ((d n : ℝ) ^ P.k) := by
          have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
            tendsto_atTop_mono' atTop hd_ge
              ((tendsto_rpow_atTop P.alpha_pos).comp tendsto_natCast_atTop_atTop)
          have hpow : Tendsto (fun n : ℕ => (1 - P.p) * ((d n : ℝ) ^ P.k)) atTop atTop := by
            have := (tendsto_rpow_atTop P.k_pos).comp hd_atTop
            simpa [Function.comp_def, Real.rpow_natCast] using this.const_mul_atTop h1mp
          exact hpow.eventually (eventually_ge_atTop (2 : ℝ))
        have hub : ∀ᶠ n : ℕ in atTop,
            Real.log (1 / 2) - Real.log ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n)) ≤
              (n : ℝ) ^ (1 - P.α) +
              (2 / (1 - P.p)) * ((((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) /
                (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ (-(P.α * (P.k : ℝ))) := by
          filter_upwards [hX_ge, hd_ge, ht_pos, hdk_ge2,
            eventually_ge_atTop 3] with n hX hdn ht0 hdk2 hn3
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
          have hX_pos : 0 < X n := Real.exp_pos _
          have hu_pos : 0 < (t n : ℝ) / ((d n : ℝ) ^ P.k) :=
            div_pos (by exact_mod_cast ht0) (pow_pos hd_pos P.k)
          rw [← hX_exact n (by omega),
            Real.log_mul (pow_pos hX_pos n).ne' (pow_pos h1mp (m n)).ne',
            Real.log_mul (pow_pos hd_pos n).ne' (pow_pos hu_pos (m n)).ne',
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
          have h1 : (n : ℝ) * (Real.log (X n) - Real.log (d n : ℝ)) ≤ (n : ℝ) ^ (1 - P.α) := by
            have hlog_sub : Real.log (X n) - Real.log (d n : ℝ) ≤ 1 / (d n : ℝ) := by
              rw [← Real.log_div hX_pos.ne' hd_pos.ne']
              have hle := Real.log_le_sub_one_of_pos (div_pos hX_pos hd_pos)
              have hsub : X n / (d n : ℝ) - 1 ≤ 1 / (d n : ℝ) := by
                rw [div_sub_one hd_pos.ne', div_le_div_iff_of_pos_right hd_pos]
                linarith [Nat.lt_floor_add_one (X n)]
              linarith
            have hnd : (n : ℝ) / (d n : ℝ) ≤ (n : ℝ) ^ (1 - P.α) := by
              rw [div_le_iff₀ hd_pos]
              calc (n : ℝ) = (n : ℝ) ^ (1 - P.α) * (n : ℝ) ^ P.α := by
                    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
                _ ≤ (n : ℝ) ^ (1 - P.α) * (d n : ℝ) :=
                    mul_le_mul_of_nonneg_left hdn (Real.rpow_nonneg hn_pos.le _)
            have := mul_le_mul_of_nonneg_left hlog_sub hn_pos.le
            have hrew : (n : ℝ) * (1 / (d n : ℝ)) = (n : ℝ) / (d n : ℝ) := by ring
            linarith
          have h2 : Real.log (1 - P.p) - Real.log ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ≤
              (2 / (1 - P.p)) * (n : ℝ) ^ (-(P.α * (P.k : ℝ))) := by
            have hlog_sub : Real.log (1 - P.p) - Real.log ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ≤
                ((d n : ℝ) ^ P.k)⁻¹ / ((t n : ℝ) / ((d n : ℝ) ^ P.k)) := by
              rw [← Real.log_div h1mp.ne' hu_pos.ne']
              have hle := Real.log_le_sub_one_of_pos (div_pos h1mp hu_pos)
              have hsub : (1 - P.p) - (t n : ℝ) / ((d n : ℝ) ^ P.k) ≤ ((d n : ℝ) ^ P.k)⁻¹ := by
                have hfl : (1 - P.p) * ((d n : ℝ) ^ P.k) - 1 ≤ (t n : ℝ) := by
                  linarith [Nat.lt_floor_add_one ((1 - P.p) * ((d n : ℝ) ^ P.k))]
                have hrew : (1 - P.p - ((d n : ℝ) ^ P.k)⁻¹) * ((d n : ℝ) ^ P.k) =
                    (1 - P.p) * ((d n : ℝ) ^ P.k) - 1 := by field_simp [(pow_pos hd_pos P.k).ne']
                have := (le_div_iff₀ (pow_pos hd_pos P.k)).mpr (by linarith :
                  (1 - P.p - ((d n : ℝ) ^ P.k)⁻¹) * ((d n : ℝ) ^ P.k) ≤ (t n : ℝ))
                linarith
              have hdiv : (1 - P.p) / ((t n : ℝ) / ((d n : ℝ) ^ P.k)) - 1 =
                  ((1 - P.p) - (t n : ℝ) / ((d n : ℝ) ^ P.k)) / ((t n : ℝ) / ((d n : ℝ) ^ P.k))
                    := by
                field_simp [hu_pos.ne']
              linarith [div_le_div_of_nonneg_right hsub hu_pos.le]
            have hu_ge : (1 - P.p) / 2 ≤ (t n : ℝ) / ((d n : ℝ) ^ P.k) := by
              have hfl : (1 - P.p) * ((d n : ℝ) ^ P.k) - 1 ≤ (t n : ℝ) := by
                linarith [Nat.lt_floor_add_one ((1 - P.p) * ((d n : ℝ) ^ P.k))]
              rw [div_le_div_iff₀ (by norm_num) (pow_pos hd_pos P.k)]
              linarith
            have hstep1 : ((d n : ℝ) ^ P.k)⁻¹ / ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ≤
                (2 / (1 - P.p)) * ((d n : ℝ) ^ P.k)⁻¹ := by
              rw [div_le_iff₀ hu_pos]
              have := mul_le_mul_of_nonneg_left hu_ge (show 0 ≤
                (2 / (1 - P.p)) * ((d n : ℝ) ^ P.k)⁻¹ by positivity)
              have hrew : (2 / (1 - P.p)) * ((d n : ℝ) ^ P.k)⁻¹ * ((1 - P.p) / 2) =
                  ((d n : ℝ) ^ P.k)⁻¹ := by field_simp [h1mp.ne']
              linarith
            have hdk_inv : ((d n : ℝ) ^ P.k)⁻¹ ≤ (n : ℝ) ^ (-(P.α * (P.k : ℝ))) := by
              have hpow : (n : ℝ) ^ (P.α * (P.k : ℝ)) ≤ (d n : ℝ) ^ P.k := by
                rw [Real.rpow_mul hn_pos.le, Real.rpow_natCast]
                exact pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hdn P.k
              rw [Real.rpow_neg hn_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hpow
            linarith [mul_le_mul_of_nonneg_left hdk_inv (show 0 ≤ 2 / (1 - P.p) by positivity)]
          have hm_le : (m n : ℝ) ≤
              (((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) / (-Real.log (1 - P.p)) + 1 := by
            have harg_le : (n : ℝ) ^ P.α + 1 ≤ (n : ℝ) ^ (P.α + 1) := by
              have h1 : (1 : ℝ) ≤ (n : ℝ) ^ P.α := Real.one_le_rpow hn_gt1.le P.alpha_pos.le
              have h2 : (n : ℝ) ^ (P.α + 1) = (n : ℝ) ^ P.α * (n : ℝ) := by
                rw [Real.rpow_add hn_pos, Real.rpow_one]
              nlinarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]
            have hlog_le : Real.log ((n : ℝ) ^ P.α + 1) ≤ (P.α + 1) * Real.log (n : ℝ) := by
              have := Real.log_le_log (by positivity) harg_le
              rwa [Real.log_rpow hn_pos] at this
            have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
              Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
            have hnum : (n : ℝ) * Real.log ((n : ℝ) ^ P.α + 1) + Real.log 2 ≤
                ((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ) := by nlinarith
            have hceil : (m n : ℝ) ≤ ((n : ℝ) * Real.log ((n : ℝ) ^ P.α + 1) + Real.log 2) /
                (-Real.log (1 - P.p)) + 1 := by
              have hlog_nn : 0 ≤ Real.log ((n : ℝ) ^ P.α + 1) :=
                Real.log_nonneg (le_add_of_nonneg_left (by positivity))
              have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
              exact (Nat.ceil_lt_add_one (by positivity)).le
            linarith [div_le_div_of_nonneg_right hnum hlog_pos.le]
          have hmul2 : (m n : ℝ) * (Real.log (1 - P.p) - Real.log ((t n : ℝ) / ((d n : ℝ) ^ P.k))) ≤
              (2 / (1 - P.p)) * ((((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) /
                (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ (-(P.α * (P.k : ℝ))) := by
            have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_gt1.le
            have hαp := P.alpha_pos
            have hprod := mul_le_mul hm_le h2 (by
              have : (t n : ℝ) / ((d n : ℝ) ^ P.k) ≤ 1 - P.p :=
                (div_le_iff₀ (pow_pos hd_pos P.k)).mpr (Nat.floor_le (by positivity))
              linarith [Real.log_le_log hu_pos this]) (by positivity)
            linarith
          linarith
        have hLim1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - P.α)) atTop (𝓝 0) := by
          have := (tendsto_rpow_neg_atTop (show 0 < P.α - 1 by linarith [P.hα1])).comp
            tendsto_natCast_atTop_atTop
          simpa [Function.comp_def, show -(P.α - 1) = 1 - P.α by ring] using this
        have hLim2 : Tendsto (fun n : ℕ =>
            (2 / (1 - P.p)) * ((((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) /
              (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ (-(P.α * (P.k : ℝ)))) atTop (𝓝 0) := by
          have hbound2 : ∀ᶠ n : ℕ in atTop,
              (2 / (1 - P.p)) * ((((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) /
                (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ (-(P.α * (P.k : ℝ))) ≤
                (2 / (1 - P.p)) * (((P.α + 2) / (-Real.log (1 - P.p)) + 1) *
                  (n : ℝ) ^ (2 - P.α * (P.k : ℝ))) := by
            filter_upwards [eventually_ge_atTop 2] with n hn2
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hln_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos hn_pos]
            have h1 : (((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) / (-Real.log (1 - P.p)) + 1 ≤
                ((P.α + 2) / (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ 2 := by
              have hnum : ((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ) ≤
                (P.α + 2) * (n : ℝ) ^ 2 := by
                have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
                have hstep : (P.α + 1) * (n : ℝ) + 1 ≤ (P.α + 2) * (n : ℝ) := by linarith
                have hαp := P.alpha_pos
                calc ((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)
                    ≤ ((P.α + 2) * (n : ℝ)) * (n : ℝ) :=
                      mul_le_mul hstep hln_le hln_nn (by positivity)
                  _ = (P.α + 2) * (n : ℝ) ^ 2 := by ring
              have hdiv := div_le_div_of_nonneg_right hnum hlog_pos.le
              have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              have hrew : (P.α + 2) * (n : ℝ) ^ 2 / (-Real.log (1 - P.p)) + (n : ℝ) ^ 2 =
                  ((P.α + 2) / (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ 2 := by ring
              linarith
            have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(P.α * (P.k : ℝ))) =
                (n : ℝ) ^ (2 - P.α * (P.k : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1
            have hmul := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (-(P.α * (P.k : ℝ)))))
              (show 0 ≤ 2 / (1 - P.p) by positivity)
            calc (2 / (1 - P.p)) * ((((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) /
                    (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ (-(P.α * (P.k : ℝ)))
                = (2 / (1 - P.p)) * (((((P.α + 1) * (n : ℝ) + 1) * Real.log (n : ℝ)) /
                    (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ (-(P.α * (P.k : ℝ)))) := by ring
              _ ≤ (2 / (1 - P.p)) * (((P.α + 2) / (-Real.log (1 - P.p)) + 1) * (n : ℝ) ^ 2 *
                    (n : ℝ) ^ (-(P.α * (P.k : ℝ)))) := hmul
              _ = (2 / (1 - P.p)) * (((P.α + 2) / (-Real.log (1 - P.p)) + 1) *
                    (n : ℝ) ^ (2 - P.α * (P.k : ℝ))) := by rw [mul_assoc, h2]
          have hpow2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - P.α * (P.k : ℝ))) atTop (𝓝 0) := by
            have hpos : 0 < P.α * (P.k : ℝ) - 2 := by linarith [P.alpha_mul_k_gt]
            have := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
            simpa [Function.comp_def, show -(P.α * (P.k : ℝ) - 2) = 2 - P.α * (P.k : ℝ) by ring]
              using this
          refine squeeze_zero' ?_ hbound2 ?_
          · filter_upwards [eventually_ge_atTop 2] with n hn2
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
            have := P.alpha_pos; positivity
          · simpa using (hpow2.const_mul ((P.α + 2) / (-Real.log (1 - P.p)) + 1)).const_mul
              (2 / (1 - P.p))
        refine squeeze_zero' ?_ hub (by simpa using hLim1.add hLim2)
        filter_upwards [hE_le, hd_ge, ht_pos, eventually_ge_atTop 1] with n hEl hdn ht0 hn1
        have hd_pos : (0 : ℝ) < (d n : ℝ) :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) P.α) hdn
        have hpos_E : 0 < (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) := by
          have : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht0
          positivity
        linarith [Real.log_le_log hpos_E hEl]
      have hsub : Tendsto (fun n : ℕ => Real.log (1 / 2) -
          (Real.log (1 / 2) - Real.log ((d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))))
          atTop (𝓝 (Real.log (1 / 2) - 0)) := tendsto_const_nhds.sub hdiff
      simpa only [sub_sub_cancel, sub_zero] using hsub
    have hexp := (Real.continuous_exp.tendsto (Real.log (1 / 2))).comp hlog_lim
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hexp
    refine hexp.congr' ?_
    filter_upwards [hd_ge, ht_pos, eventually_ge_atTop 1] with n hdn ht0 hn1
    have hd_pos : (0 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) P.α) hdn
    have : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht0
    exact Real.exp_log (by positivity)
  exact ⟨d, m, t, hd_ge, ht_pos, ht_lt, hp_lim, hE_le, hE_lim⟩

/-! ### Exponential Domain Size Remark (`Hard-examples-exist.tex:220-227`) -/

/-- **Remark** (`Hard-examples-exist.tex:220-227`): For any $\beta > 1$ and `P : ModelRBParams`,
an exponential domain sequence $d_n = \lceil \beta^n \rceil$ eventually dominates $n^\alpha$, so
the critical-density second-moment convergence (`sum_G_critical_tendsto_three`), Lemma 2.2
(`lemma_onethird`), and Corollary 2.3 (`corollary_solutionpair`) hold unchanged. -/
theorem remark_exponential_domain (P : ModelRBParams) {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ ((⌈β ^ n⌉₊ : ℕ) : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ P.α / β ^ n) atTop (𝓝 0) := by
    have hlogβ : 0 < Real.log β := Real.log_pos hβ
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero P.α (Real.log β) hlogβ).comp
      tendsto_natCast_atTop_atTop
    refine h1.congr' (Eventually.of_forall fun n => ?_)
    have hβn : β ^ n = Real.exp ((Real.log β) * (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (show 0 < β by linarith)]
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only [Function.comp_def]
    rw [hβn, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hlt hn1
  have hβpos : 0 < β ^ n := pow_pos (by linarith) n
  have h1 : (n : ℝ) ^ P.α ≤ β ^ n := by
    have := (div_lt_one hβpos).mp hlt
    linarith
  exact h1.trans (Nat.le_ceil (β ^ n))

end Papers.arxiv_2302_09512
