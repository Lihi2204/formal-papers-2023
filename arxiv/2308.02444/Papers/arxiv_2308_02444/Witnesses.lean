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

public import PaperLib.NumberTheory.SmoothNumbers.Rankin
public import Mathlib.NumberTheory.Height.NumberField
public import Papers.arxiv_2308_02444.Defs

import Papers.arxiv_2308_02444.LinearFormLog

/-!
# Intended-Domain Inhabitation and Regime-Separation Witnesses

This module constructs concrete, non-constant mathematical witnesses under standard Lean axioms
verifying joint inhabitation and sharpness of the smoothness-cutoff regimes and preliminary lemma
domains in C. L. Stewart, *On sequences of integers with small prime factors*
(`main.tex`):

* `Real.slowSmoothBound` ($y(x) = \max(3, \sqrt{\log_2 x})$): a nondecreasing, genuinely unbounded
  smoothness threshold on $(0, \infty)$ taking values in $[3, \infty)$ that simultaneously satisfies
  both $y(n) = o(\log_2 n \log_3 n / \log_4 n)$ and $y(n) = o(\log n)$
  (`Real.exists_unbounded_smoothBound_iterClipLog_regime`);
* `Real.sqrtLogSmoothBound` ($y(x) = \max(3, \sqrt{\max(0, \log x)})$): an intermediate
  nondecreasing, unbounded smoothness threshold on $(0, \infty)$ taking values in $[3, \infty)$
  that satisfies $y(n) = o(\log n)$ while violating $y(n) = o(\log_2 n \log_3 n / \log_4 n)$,
  demonstrating that the conditional hypothesis regime is strictly broader than the unconditional
  iterated-logarithm regime (`Real.exists_smoothBound_log_not_iterClipLog_regime`);
* `Rat.exists_linearForm_log_hypotheses_witness`: an explicit $2$-tuple of distinct positive
  rationals $\alpha = (2, 3)$ with heights bounded by $A = (3, 3)$, $\mathbb{Q}$-linearly
  independent logarithms, and nonzero integer coefficients $b = (2, -1)$ bounded by $B = 3$;
* `Nat.exists_ennola_regime_witness`: an explicit pair $(x, y) = (e^9, 3)$ in the small-prime
  domain $0 < x$, $3 \le y \le (\log x)^{1 / 2}$ with $|\mathcal{S}(x, y)| \ge 2$.

## Main declarations

- `Real.slowSmoothBound`, `Real.three_le_slowSmoothBound`, `Real.monotoneOn_slowSmoothBound`,
  `Real.tendsto_slowSmoothBound_atTop`, `Real.isLittleO_slowSmoothBound_iterClipLog`,
  `Real.isLittleO_slowSmoothBound_log`, `Real.exists_unbounded_smoothBound_iterClipLog_regime`:
  unbounded smoothness growth witness inhabiting the unconditional iterated-logarithm regime.
- `Real.sqrtLogSmoothBound`, `Real.three_le_sqrtLogSmoothBound`,
  `Real.monotoneOn_sqrtLogSmoothBound`, `Real.tendsto_sqrtLogSmoothBound_atTop`,
  `Real.isLittleO_sqrtLogSmoothBound_log`, `Real.not_isLittleO_sqrtLogSmoothBound_iterClipLog`,
  `Real.exists_smoothBound_log_not_iterClipLog_regime`: intermediate smoothness growth witness
  separating $y(n) = o(\log n)$ from $y(n) = o(\log_2 n \log_3 n / \log_4 n)$.
- `Rat.exists_linearForm_log_hypotheses_witness`: concrete $2$-dimensional rational linear-form
  witness with $\mathbb{Q}$-linearly independent logarithms.
- `Nat.exists_ennola_regime_witness`: concrete witness in the small-prime smooth-counting regime
  $3 \le y \le (\log x)^{1 / 2}$.

## Source correspondence

- Section 1, unconditional smoothness regime Eq. `\label{4}` (lines 131–138 & 152–157):
  `Real.slowSmoothBound`, `Real.slowSmoothBound_def`, `Real.three_le_slowSmoothBound`,
  `Real.monotoneOn_slowSmoothBound`, `Real.tendsto_slowSmoothBound_atTop`,
  `Real.isLittleO_slowSmoothBound_iterClipLog`, `Real.isLittleO_slowSmoothBound_log`,
  `Real.exists_unbounded_smoothBound_iterClipLog_regime`.
- Section 1, conditional smoothness regime Eq. `\label{5}` vs. Eq. `\label{4}` (lines 136–142 &
  176–183): `Real.sqrtLogSmoothBound`, `Real.sqrtLogSmoothBound_def`,
  `Real.three_le_sqrtLogSmoothBound`, `Real.monotoneOn_sqrtLogSmoothBound`,
  `Real.tendsto_sqrtLogSmoothBound_atTop`, `Real.isLittleO_sqrtLogSmoothBound_log`,
  `Real.not_isLittleO_sqrtLogSmoothBound_iterClipLog`,
  `Real.exists_smoothBound_log_not_iterClipLog_regime`.
- Section 2, Lemma 3 hypotheses (`\label{lem 1}`, lines 195–204):
  `Rat.exists_linearForm_log_hypotheses_witness`.
- Section 2, Lemma 4 domain (`\label{lem 2}`, lines 211–216):
  `Nat.exists_ennola_regime_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Real

private lemma isLittleO_max_three_sqrt_of_tendsto_atTop {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    (fun n : ℕ ↦ max 3 (Real.sqrt (f n))) =o[Filter.atTop] f := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := max (3 / ε) (max 1 (1 / ε ^ 2))
  filter_upwards [hf.eventually_ge_atTop M] with n hn
  have hM_3 : 3 / ε ≤ f n := le_trans (le_max_left _ _) hn
  have hM_1 : 1 ≤ f n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hM_inv : 1 / ε ^ 2 ≤ f n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hf_pos : 0 < f n := lt_of_lt_of_le zero_lt_one hM_1
  have h3_le : 3 ≤ ε * f n := by
    rw [div_le_iff₀ hε] at hM_3
    linarith
  have h1_le : 1 ≤ ε ^ 2 * f n := by
    rw [div_le_iff₀ (by positivity)] at hM_inv
    linarith
  have hsqrt_le : Real.sqrt (f n) ≤ ε * f n := by
    have hsq : Real.sqrt (f n) ^ 2 ≤ (ε * f n) ^ 2 := by
      calc Real.sqrt (f n) ^ 2 = 1 * f n := by rw [Real.sq_sqrt hf_pos.le, one_mul]
        _ ≤ (ε ^ 2 * f n) * f n := mul_le_mul_of_nonneg_right h1_le hf_pos.le
        _ = (ε * f n) ^ 2 := by ring
    have hsqrt_nn : 0 ≤ Real.sqrt (f n) := Real.sqrt_nonneg _
    have heps_nn : 0 ≤ ε * f n := by positivity
    nlinarith
  have hmax_nn : 0 ≤ max 3 (Real.sqrt (f n)) := le_trans (by norm_num) (le_max_left 3 _)
  rw [Real.norm_of_nonneg hmax_nn, Real.norm_of_nonneg hf_pos.le]
  exact max_le h3_le hsqrt_le

private lemma max_one_log_le_self {u : ℝ} (hu : 1 ≤ u) : max 1 (Real.log u) ≤ u := by
  refine max_le hu ?_
  have h := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hu)
  linarith

private lemma one_le_log_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have he1 : Real.exp 1 < 3 := by
    have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hpow6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h6 6
    rw [← Real.exp_nat_mul] at hpow6
    have hexp6 : Real.exp ((6 : ℕ) * -(1 / 6 : ℝ)) = Real.exp (-1) := by congr 1; norm_num
    rw [hexp6] at hpow6
    have hm6 : (5 / 6 : ℝ) ^ 6 * Real.exp 1 ≤ 1 := by
      calc (5 / 6 : ℝ) ^ 6 * Real.exp 1
          ≤ Real.exp (-1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hpow6 (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hnum : (1 : ℝ) < (5 / 6 : ℝ) ^ 6 * 3 := by norm_num
    nlinarith [Real.exp_pos 1]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : Real.exp 1 < n := lt_of_lt_of_le he1 hn3
  simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) hlt).le

/-- Unbounded slow smoothness cutoff $y(x) = \max(3, \sqrt{\log_2 x})$, where $\log_2$ denotes
`Real.iterClipLog 2`. -/
noncomputable def slowSmoothBound (x : ℝ) : ℝ :=
  max 3 (Real.sqrt (Real.iterClipLog 2 x))

/-- Definitional expansion of `Real.slowSmoothBound`. -/
lemma slowSmoothBound_def (x : ℝ) :
    slowSmoothBound x = max 3 (Real.sqrt (Real.iterClipLog 2 x)) :=
  rfl

/-- For every real $x$, `slowSmoothBound x` is at least $3$. -/
theorem three_le_slowSmoothBound (x : ℝ) : 3 ≤ slowSmoothBound x :=
  le_max_left 3 _

/-- The smoothness cutoff `slowSmoothBound` is nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_slowSmoothBound : MonotoneOn slowSmoothBound (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [slowSmoothBound_def, slowSmoothBound_def]
  exact max_le_max_left 3 (Real.sqrt_le_sqrt (Real.monotoneOn_iterClipLog 2 ha hb hab))

/-- The smoothness cutoff `slowSmoothBound` tends to $+\infty$ along `Filter.atTop`. -/
theorem tendsto_slowSmoothBound_atTop :
    Filter.Tendsto slowSmoothBound Filter.atTop Filter.atTop := by
  have hcomp : Filter.Tendsto (fun x ↦ Real.sqrt (Real.iterClipLog 2 x))
      Filter.atTop Filter.atTop :=
    tendsto_sqrt_atTop.comp (Real.tendsto_iterClipLog_atTop 2)
  exact Filter.tendsto_atTop_mono (fun x ↦ le_max_right 3 _) hcomp

/-- Along natural numbers, `slowSmoothBound n` is $o(\log_2 n \log_3 n / \log_4 n)$ as
$n \to \infty$. -/
theorem isLittleO_slowSmoothBound_iterClipLog :
    (fun n : ℕ ↦ slowSmoothBound n) =o[Filter.atTop]
      fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.iterClipLog 2 n) Filter.atTop Filter.atTop :=
    (Real.tendsto_iterClipLog_atTop 2).comp tendsto_natCast_atTop_atTop
  have ho2 : (fun n : ℕ ↦ slowSmoothBound n) =o[Filter.atTop]
      fun n : ℕ ↦ Real.iterClipLog 2 n :=
    isLittleO_max_three_sqrt_of_tendsto_atTop htend
  have hev4 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.iterClipLog 4 n = Real.log (Real.iterClipLog 3 n) :=
    tendsto_natCast_atTop_atTop.eventually (Real.eventually_iterClipLog_succ_eq_log 3)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ho2.bound hε, hev4] with n hn_o hn_eq4
  have h2_pos : 0 < Real.iterClipLog 2 n := Real.iterClipLog_pos (by omega) n
  have h3_pos : 0 < Real.iterClipLog 3 n := Real.iterClipLog_pos (by omega) n
  have h4_pos : 0 < Real.iterClipLog 4 n := Real.iterClipLog_pos (by omega) n
  have h4_le_3 : Real.iterClipLog 4 n ≤ Real.iterClipLog 3 n := by
    rw [hn_eq4]
    have h := Real.log_le_sub_one_of_pos h3_pos
    linarith
  have h1_le_div : 1 ≤ Real.iterClipLog 3 n / Real.iterClipLog 4 n :=
    (one_le_div h4_pos).mpr h4_le_3
  have h2_le_rhs :
      Real.iterClipLog 2 n ≤
        Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right h2_pos.le h1_le_div
  have hrhs_nn : 0 ≤ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n :=
    le_trans h2_pos.le h2_le_rhs
  rw [Real.norm_of_nonneg h2_pos.le] at hn_o
  rw [Real.norm_of_nonneg hrhs_nn]
  exact hn_o.trans (mul_le_mul_of_nonneg_left h2_le_rhs hε.le)

/-- Along natural numbers, `slowSmoothBound n` is $o(\log n)$ as $n \to \infty$. -/
theorem isLittleO_slowSmoothBound_log :
    (fun n : ℕ ↦ slowSmoothBound n) =o[Filter.atTop] fun n : ℕ ↦ Real.log n := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.iterClipLog 2 n) Filter.atTop Filter.atTop :=
    (Real.tendsto_iterClipLog_atTop 2).comp tendsto_natCast_atTop_atTop
  have ho2 : (fun n : ℕ ↦ slowSmoothBound n) =o[Filter.atTop]
      fun n : ℕ ↦ Real.iterClipLog 2 n :=
    isLittleO_max_three_sqrt_of_tendsto_atTop htend
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ho2.bound hε, Filter.eventually_ge_atTop 3] with n hn_o hn3
  have hlog_ge1 : 1 ≤ Real.log n := one_le_log_natCast_of_three_le hn3
  have h2_pos : 0 < Real.iterClipLog 2 n := Real.iterClipLog_pos (by omega) n
  have h2_le_log : Real.iterClipLog 2 n ≤ Real.log n := by
    rw [Real.iterClipLog_two, max_eq_right hlog_ge1]
    exact max_one_log_le_self hlog_ge1
  rw [Real.norm_of_nonneg h2_pos.le] at hn_o
  rw [Real.norm_of_nonneg (zero_le_one.trans hlog_ge1)]
  exact hn_o.trans (mul_le_mul_of_nonneg_left h2_le_log hε.le)

/-- Joint inhabitation witness: there exists a nondecreasing, unbounded function
$y : \mathbb{R} \to \mathbb{R}$ satisfying $y(x) \ge 3$ for all $x > 0$ together with both
$y(n) = o(\log_2 n \log_3 n / \log_4 n)$ and $y(n) = o(\log n)$. -/
theorem exists_unbounded_smoothBound_iterClipLog_regime :
    ∃ y : ℝ → ℝ,
      MonotoneOn y (Set.Ioi 0) ∧
      (∀ x > 0, 3 ≤ y x) ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      ((fun n : ℕ ↦ y n) =o[Filter.atTop]
        fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n) ∧
      ((fun n : ℕ ↦ y n) =o[Filter.atTop] fun n : ℕ ↦ Real.log n) :=
  ⟨slowSmoothBound, monotoneOn_slowSmoothBound, fun x _ ↦ three_le_slowSmoothBound x,
    tendsto_slowSmoothBound_atTop, isLittleO_slowSmoothBound_iterClipLog,
    isLittleO_slowSmoothBound_log⟩

/-- Intermediate smoothness cutoff $y(x) = \max(3, \sqrt{\max(0, \log x)})$. -/
noncomputable def sqrtLogSmoothBound (x : ℝ) : ℝ :=
  max 3 (Real.sqrt (max 0 (Real.log x)))

/-- Definitional expansion of `Real.sqrtLogSmoothBound`. -/
lemma sqrtLogSmoothBound_def (x : ℝ) :
    sqrtLogSmoothBound x = max 3 (Real.sqrt (max 0 (Real.log x))) :=
  rfl

/-- For every real $x$, `sqrtLogSmoothBound x` is at least $3$. -/
theorem three_le_sqrtLogSmoothBound (x : ℝ) : 3 ≤ sqrtLogSmoothBound x :=
  le_max_left 3 _

/-- The smoothness cutoff `sqrtLogSmoothBound` is nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_sqrtLogSmoothBound : MonotoneOn sqrtLogSmoothBound (Set.Ioi 0) := by
  intro a ha b _ hab
  rw [sqrtLogSmoothBound_def, sqrtLogSmoothBound_def]
  exact max_le_max_left 3 (Real.sqrt_le_sqrt (max_le_max_left 0 (Real.log_le_log ha hab)))

/-- The smoothness cutoff `sqrtLogSmoothBound` tends to $+\infty$ along `Filter.atTop`. -/
theorem tendsto_sqrtLogSmoothBound_atTop :
    Filter.Tendsto sqrtLogSmoothBound Filter.atTop Filter.atTop := by
  have hmax_log : Filter.Tendsto (fun x ↦ max 0 (Real.log x)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x ↦ le_max_right 0 (Real.log x)) Real.tendsto_log_atTop
  have hsqrt : Filter.Tendsto (fun x ↦ Real.sqrt (max 0 (Real.log x))) Filter.atTop Filter.atTop :=
    tendsto_sqrt_atTop.comp hmax_log
  exact Filter.tendsto_atTop_mono (fun x ↦ le_max_right 3 _) hsqrt

/-- Along natural numbers, `sqrtLogSmoothBound n` is $o(\log n)$ as $n \to \infty$. -/
theorem isLittleO_sqrtLogSmoothBound_log :
    (fun n : ℕ ↦ sqrtLogSmoothBound n) =o[Filter.atTop] fun n : ℕ ↦ Real.log n := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (isLittleO_max_three_sqrt_of_tendsto_atTop htend).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  rw [sqrtLogSmoothBound_def, max_eq_right hlog_nn]

/-- Along natural numbers, `sqrtLogSmoothBound n` is not $o(\log_2 n \log_3 n / \log_4 n)$ as
$n \to \infty$. -/
theorem not_isLittleO_sqrtLogSmoothBound_iterClipLog :
    ¬ ((fun n : ℕ ↦ sqrtLogSmoothBound n) =o[Filter.atTop]
        fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n) := by
  intro ho
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ho.bound (by norm_num : (0 : ℝ) < 1 / 32))
  let n : ℕ := max N 3
  have hnN : N ≤ n := le_max_left N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  have hbound := hN n hnN
  set L : ℝ := Real.log n
  have hL1 : 1 ≤ L := one_le_log_natCast_of_three_le hn3
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  set s : ℝ := Real.sqrt L
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hL1
  set w : ℝ := Real.sqrt s
  have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr hs1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hw4 : w ^ 4 = L := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [Real.sq_sqrt (zero_le_one.trans hs1)]
      _ = L := Real.sq_sqrt hL0
  have hlogL_le : Real.log L ≤ 4 * w := by
    rw [← hw4, Real.log_pow, Nat.cast_ofNat]
    have hlogw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
    linarith
  have h2_le : Real.iterClipLog 2 n ≤ 4 * w := by
    rw [Real.iterClipLog_two, max_eq_right hL1]
    exact max_le (by linarith) hlogL_le
  have h2_ge1 : 1 ≤ Real.iterClipLog 2 n := Real.one_le_iterClipLog (by omega) n
  have h3_le : Real.iterClipLog 3 n ≤ 4 * w := by
    rw [Real.iterClipLog_succ]
    exact (max_one_log_le_self h2_ge1).trans h2_le
  have h3_nn : 0 ≤ Real.iterClipLog 3 n := (Real.iterClipLog_pos (by omega) n).le
  have hprod_le : Real.iterClipLog 2 n * Real.iterClipLog 3 n ≤ 16 * s := by
    calc Real.iterClipLog 2 n * Real.iterClipLog 3 n
        ≤ (4 * w) * (4 * w) := mul_le_mul h2_le h3_le h3_nn (by positivity)
      _ = 16 * w ^ 2 := by ring
      _ = 16 * s := by rw [Real.sq_sqrt (zero_le_one.trans hs1)]
  have h4_ge1 : 1 ≤ Real.iterClipLog 4 n := Real.one_le_iterClipLog (by omega) n
  have hprod_nn : 0 ≤ Real.iterClipLog 2 n * Real.iterClipLog 3 n :=
    mul_nonneg (zero_le_one.trans h2_ge1) h3_nn
  have hquot_le :
      Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n ≤
        16 * sqrtLogSmoothBound n := by
    have hdiv :
        Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n ≤
          Real.iterClipLog 2 n * Real.iterClipLog 3 n :=
      div_le_self hprod_nn h4_ge1
    have hs_le_bound : s ≤ sqrtLogSmoothBound n := by
      rw [sqrtLogSmoothBound_def, max_eq_right hL0]
      exact le_max_right 3 s
    linarith
  have hquot_nn : 0 ≤ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n :=
    div_nonneg hprod_nn (zero_le_one.trans h4_ge1)
  have hbound_ge3 : 3 ≤ sqrtLogSmoothBound n := three_le_sqrtLogSmoothBound n
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hquot_nn] at hbound
  linarith

/-- Regime-separation witness: there exists a nondecreasing, unbounded function
$y : \mathbb{R} \to \mathbb{R}$ satisfying $y(x) \ge 3$ for all $x > 0$ and $y(n) = o(\log n)$,
while failing $y(n) = o(\log_2 n \log_3 n / \log_4 n)$. -/
theorem exists_smoothBound_log_not_iterClipLog_regime :
    ∃ y : ℝ → ℝ,
      MonotoneOn y (Set.Ioi 0) ∧
      (∀ x > 0, 3 ≤ y x) ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      ((fun n : ℕ ↦ y n) =o[Filter.atTop] fun n : ℕ ↦ Real.log n) ∧
      ¬ ((fun n : ℕ ↦ y n) =o[Filter.atTop]
          fun n : ℕ ↦ Real.iterClipLog 2 n * Real.iterClipLog 3 n / Real.iterClipLog 4 n) :=
  ⟨sqrtLogSmoothBound, monotoneOn_sqrtLogSmoothBound, fun x _ ↦ three_le_sqrtLogSmoothBound x,
    tendsto_sqrtLogSmoothBound_atTop, isLittleO_sqrtLogSmoothBound_log,
    not_isLittleO_sqrtLogSmoothBound_iterClipLog⟩

end Real

namespace Rat

/-- Concrete $2$-dimensional rational tuple witness $(\alpha_1, \alpha_2) = (2, 3)$,
$(A_1, A_2) = (3, 3)$, $(b_1, b_2) = (2, -1)$, $B = 3$ simultaneously satisfying all hypotheses of
the rational linear-form-in-logarithms lower bound. -/
theorem exists_linearForm_log_hypotheses_witness :
    ∃ (n : ℕ) (α : Fin n → ℚ) (A : Fin n → ℝ) (b : Fin n → ℤ) (B : ℝ),
      2 ≤ n ∧
      (∀ i, 0 < α i) ∧
      Function.Injective α ∧
      (∀ i, Height.mulHeight₁ (α i) ≤ A i) ∧
      (∀ i, 3 ≤ A i) ∧
      LinearIndependent ℚ (fun i : Fin n ↦ Real.log (α i : ℝ)) ∧
      (∀ i, b i ≠ 0) ∧
      (∀ i, |(b i : ℝ)| ≤ B) ∧
      3 ≤ B := by
  let p : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
  let α : Fin 2 → ℚ := fun i ↦ (p i : ℚ)
  let A : Fin 2 → ℝ := fun _ ↦ 3
  let b : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else -1
  have hp_prime : ∀ i : Fin 2, (p i).Prime := by
    intro i
    by_cases hi : i = 0 <;> simp [p, hi, Nat.prime_two, Nat.prime_three]
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · simp [p, hi, hj] at hij
    · simp [p, hi, hj] at hij
    · exact Fin.ext (by omega)
  refine ⟨2, α, A, b, 3, le_rfl, ?_, ?_, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, le_rfl⟩
  · intro i
    exact Nat.cast_pos.mpr (hp_prime i).pos
  · exact Nat.cast_injective.comp hp_inj
  · intro i
    by_cases hi : i = 0
    · have h2 : α i = ((2 : ℤ) : ℚ) / (1 : ℤ) := by simp [α, p, hi]
      rw [h2, mulHeight₁_eq_max_of_coprime isCoprime_one_right zero_lt_one]
      norm_num [A]
    · have h3 : α i = ((3 : ℤ) : ℚ) / (1 : ℤ) := by simp [α, p, hi]
      rw [h3, mulHeight₁_eq_max_of_coprime isCoprime_one_right zero_lt_one]
      norm_num [A]
  · simpa [α] using Nat.linearIndependent_rat_log_prime hp_prime hp_inj
  · intro i
    by_cases hi : i = 0 <;> simp [b, hi]
  · intro i
    by_cases hi : i = 0 <;> norm_num [b, hi]

end Rat

namespace Nat

/-- Concrete domain witness $(x, y) = (e^9, 3)$ in the small-prime smooth-counting regime
$0 < x$, $3 \le y \le (\log x)^{1 / 2}$ containing at least two $y$-smooth positive integers up to
$x$. -/
theorem exists_ennola_regime_witness :
    ∃ x y : ℝ, 0 < x ∧ 3 ≤ y ∧ y ≤ (Real.log x) ^ ((1 : ℝ) / 2) ∧
      2 ≤ (Nat.smoothUpToReal x y).card := by
  refine ⟨Real.exp 9, 3, Real.exp_pos 9, le_rfl, ?_, ?_⟩
  · rw [Real.log_exp]
    have h9 : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  · have hexp_ge2 : (2 : ℝ) ≤ Real.exp 9 := by
      linarith [Real.add_one_le_exp 9]
    have h1 : 1 ∈ Nat.smoothUpToReal (Real.exp 9) 3 := by
      rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by norm_num)]
      exact ⟨le_rfl, by norm_num, by simp⟩
    have h2 : 2 ∈ Nat.smoothUpToReal (Real.exp 9) 3 := by
      rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by norm_num),
        Nat.Prime.maxPrimeFac_eq_self Nat.prime_two]
      exact ⟨by omega, by norm_num; linarith, by norm_num⟩
    have hsub : ({1, 2} : Finset ℕ) ⊆ Nat.smoothUpToReal (Real.exp 9) 3 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1
      · exact h2
    have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
    exact hcard.symm.trans_le (Finset.card_le_card hsub)

end Nat
