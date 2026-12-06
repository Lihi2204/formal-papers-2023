module
/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Verhulst–Quetelet Logistic Growth, French Thinning Thresholds, and Single-Point Factors

Deterministic mark-growth curves, French thinning thresholds, and single-point dynamic
programming value factors for the marked point process decision models of van Lieshout
(`arXiv:2309.03752v1`, Sections 2.1, 2.2, and 3.1).

## Main declarations

* `logisticGrowth`, `logisticMarkMap`: Verhulst–Quetelet growth $g^{(n)}(m)$ on $[0, K]$
  with $g^{(n)}(0) = 0$, and the bundled continuous map on `Set.Icc (0 : ℝ) K`.
* `logisticThresholdTerm`, `finiteFrenchThreshold`, `optimalFrenchThreshold`: step-$n$
  threshold ratio $\theta_n$, finite-horizon threshold $d_n$, and optimal threshold $d^*_\alpha$.
* `finitePointFactor`, `optimalPointFactor`: single-point factors $s_k(m)$ and $s(m)$.
* `hatFactorStep`, `hatFactor`, `tildeFactorStep`, `tildeFactor`,
  `tildeFactorPrintedNoBeta`: general-growth upper and hard-core lower single-point factors
  $\hat s_n$, $\hat s$, $\tilde s_n$, $\tilde s$, and the literal $\beta$-omitted formula.

## Source correspondence

* Verhulst–Quetelet growth: `logisticGrowth`, `logisticMarkMap`,
  `logisticGrowth_add`, `iterate_logisticGrowth_one`, `tendsto_logisticGrowth_atTop`.
* French thinning thresholds: `logisticThresholdTerm`,
  `finiteFrenchThreshold`, `optimalFrenchThreshold`,
  `optimalFrenchThreshold_eq_max_zero_step_one`,
  `exists_logisticThresholdTerm_eq_optimalFrenchThreshold`,
  `pow_mul_logisticGrowth_le_iff_logisticThresholdTerm_le`, `mul_finitePointFactor_le_iff`.
* Single-point factors and unimodal first-crossing identity: `finitePointFactor`,
  `optimalPointFactor`, `exists_eq_optimalPointFactor`,
  `frenchThinning_step_eq_finitePointFactor`, `tsum_firstCrossing_eq_optimalPointFactor`.
* Hard-core bounds: `hatFactorStep`, `hatFactor`, `tildeFactorStep`, `tildeFactor`,
  `hatFactorStep_succ`, `tildeFactorStep_succ`, `tendsto_hatFactorStep_atTop`,
  `tendsto_tildeFactorStep_atTop`.

## Formalization Notes

* In Theorem 1 (`mdp-arxiv.tex`, lines 359–360) and Eq. (7) (lines 388–392), the `n = 0`
  quotient in $d^*_\alpha$ is indeterminate $0/0$ while Eq. (7) sets the `n = 0` term to `0`;
  `logisticThresholdTerm` explicitly sets `0 ↦ 0`, and `logisticThresholdTerm_eq_unconditional_div`
  and `optimalFrenchThreshold_eq_iSup_div` prove exact equality with Lean's total real division.
* In Section 3.1 (`arXiv:2309.03752v1`, lines 767–769), the displayed supremum for
  $\tilde s(x, m)$ omits the birth-intensity factor $\beta$ from the penalty term
  $\alpha K \beta |b(x, K) \cap W|$ of $\tilde s_n(x, m)$ (lines 624–630 and 728–730).
  `tildeFactor` retains $\beta$ so `tendsto_tildeFactorStep_atTop` holds, while
  `tildeFactor_ne_printedNoBeta` and `not_tendsto_tildeFactorStep_printedNoBeta` give a
  concrete witness with $\beta \neq 1$ separating `tildeFactor` from
  `tildeFactorPrintedNoBeta`.
-/

public section

namespace Papers.arxiv_2309_03752

/-! ### 1. Verhulst–Quetelet logistic growth -/

/-- The $n$-step Verhulst–Quetelet logistic growth curve on $[0, K]$, sending $0 \mapsto 0$. -/
@[expose]
noncomputable def logisticGrowth (K lam : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if m = 0 then 0 else K / (1 + (K / m - 1) * Real.exp (-lam * (n : ℝ)))

theorem logisticGrowth_def (K lam : ℝ) (n : ℕ) (m : ℝ) :
    logisticGrowth K lam n m =
      if m = 0 then 0 else K / (1 + (K / m - 1) * Real.exp (-lam * (n : ℝ))) := rfl

@[simp, grind =]
theorem logisticGrowth_zero_mark (K lam : ℝ) (n : ℕ) : logisticGrowth K lam n 0 = 0 := by
  simp [logisticGrowth]

theorem logisticGrowth_of_ne_zero {K lam : ℝ} {n : ℕ} {m : ℝ} (hm : m ≠ 0) :
    logisticGrowth K lam n m = K / (1 + (K / m - 1) * Real.exp (-lam * (n : ℝ))) :=
  ite_eq_right hm

private lemma logisticDenom_pos {K : ℝ} (hK : 0 < K) (lam : ℝ) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    0 < m + (K - m) * Real.exp (-lam * (n : ℝ)) := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · simp [hK, Real.exp_pos]
  · linarith [mul_nonneg (sub_nonneg.mpr hm.2) (Real.exp_nonneg (-lam * (n : ℝ)))]

/-- Rationalized form of `logisticGrowth` with positive denominator on `[0, K]`. -/
theorem logisticGrowth_eq_mul_div {K : ℝ} (hK : 0 < K) (lam : ℝ) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    logisticGrowth K lam n m = K * m / (m + (K - m) * Real.exp (-lam * (n : ℝ))) ∧
    0 < m + (K - m) * Real.exp (-lam * (n : ℝ)) := by
  refine ⟨?_, logisticDenom_pos hK lam n hm⟩
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · simp
  · rw [logisticGrowth_of_ne_zero hm_pos.ne']
    have hden' : 1 + (K / m - 1) * Real.exp (-lam * (n : ℝ)) =
        (m + (K - m) * Real.exp (-lam * (n : ℝ))) / m := by field_simp [hm_pos.ne']
    rw [hden', div_div_eq_mul_div]

@[simp, grind =]
theorem logisticGrowth_zero_step {K : ℝ} (hK : K ≠ 0) (lam m : ℝ) :
    logisticGrowth K lam 0 m = m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [logisticGrowth_of_ne_zero hm]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
    field_simp [hm, hK]

/-- Logistic growth maps `[0, K]` into `[0, K]` when `0 < K`. -/
theorem logisticGrowth_mem_Icc {K : ℝ} (hK : 0 < K) (lam : ℝ) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    logisticGrowth K lam n m ∈ Set.Icc (0 : ℝ) K := by
  obtain ⟨heq, hden⟩ := logisticGrowth_eq_mul_div hK lam n hm
  rw [heq]
  refine ⟨div_nonneg (mul_nonneg hK.le hm.1) hden.le, (div_le_iff₀ hden).mpr ?_⟩
  have hprod : 0 ≤ K * ((K - m) * Real.exp (-lam * (n : ℝ))) :=
    mul_nonneg hK.le (mul_nonneg (sub_nonneg.mpr hm.2) (Real.exp_nonneg _))
  linarith

/-- Semigroup property $g^{(n_1 + n_2)}(m) = g^{(n_1)}(g^{(n_2)}(m))$ on $[0, K]$. -/
theorem logisticGrowth_add {K : ℝ} (hK : 0 < K) (lam : ℝ) (n₁ n₂ : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    logisticGrowth K lam (n₁ + n₂) m =
      logisticGrowth K lam n₁ (logisticGrowth K lam n₂ m) := by
  obtain ⟨heq12, hden12⟩ := logisticGrowth_eq_mul_div hK lam (n₁ + n₂) hm
  obtain ⟨heq2, hden2⟩ := logisticGrowth_eq_mul_div hK lam n₂ hm
  obtain ⟨heq1, _⟩ :=
    logisticGrowth_eq_mul_div hK lam n₁ (logisticGrowth_mem_Icc hK lam n₂ hm)
  have hexp : Real.exp (-lam * ((n₁ + n₂ : ℕ) : ℝ)) =
      Real.exp (-lam * (n₁ : ℝ)) * Real.exp (-lam * (n₂ : ℝ)) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have hd12 : m + (K - m) * (Real.exp (-lam * (n₁ : ℝ)) * Real.exp (-lam * (n₂ : ℝ))) ≠ 0 := by
    rw [← hexp]; exact hden12.ne'
  rw [heq12, heq1, heq2, hexp]
  set e₁ := Real.exp (-lam * (n₁ : ℝ))
  set e₂ := Real.exp (-lam * (n₂ : ℝ))
  have hd2 : m + (K - m) * e₂ ≠ 0 := hden2.ne'
  have hnum_eq : K * m / (m + (K - m) * e₂) + (K - K * m / (m + (K - m) * e₂)) * e₁ =
      K * (m + (K - m) * (e₁ * e₂)) / (m + (K - m) * e₂) := by field_simp [hd2]; ring
  rw [hnum_eq]
  field_simp [hd2, hd12, hK.ne']

/-- The $n$-fold iterate of one-step logistic growth equals $n$-step logistic growth on $[0, K]$. -/
theorem iterate_logisticGrowth_one {K : ℝ} (hK : 0 < K) (lam : ℝ) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    (logisticGrowth K lam 1)^[n] m = logisticGrowth K lam n m := by
  induction n generalizing m with
  | zero => simp [hK.ne']
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (logisticGrowth_mem_Icc hK lam 1 hm),
      ← logisticGrowth_add hK lam n 1 hm]

/-- For $\lambda \ge 0$, one-step logistic growth satisfies $m \le g^{(1)}(m)$ on $[0, K]$. -/
theorem le_logisticGrowth_one {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 ≤ lam)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    m ≤ logisticGrowth K lam 1 m := by
  obtain ⟨heq, hden⟩ := logisticGrowth_eq_mul_div hK lam 1 hm
  rw [heq, le_div_iff₀ hden]
  have hexp : Real.exp (-lam * (1 : ℕ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp [hlam])
  nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr hm.2)]

/-- Continuity of $m \mapsto g^{(n)}(m)$ on $[0, K]$. -/
theorem continuousOn_logisticGrowth {K : ℝ} (hK : 0 < K) (lam : ℝ) (n : ℕ) :
    ContinuousOn (logisticGrowth K lam n) (Set.Icc (0 : ℝ) K) :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hm ↦
    (logisticDenom_pos hK lam n hm).ne').congr fun _ hm ↦ (logisticGrowth_eq_mul_div hK lam n hm).1

/-- Logistic growth is monotone increasing in the mark $m \in [0, K]$. -/
theorem monotoneOn_logisticGrowth_mark {K : ℝ} (hK : 0 < K) (lam : ℝ) (n : ℕ) :
    MonotoneOn (logisticGrowth K lam n) (Set.Icc (0 : ℝ) K) := by
  intro m₁ hm₁ m₂ hm₂ hle
  obtain ⟨heq₁, hden₁⟩ := logisticGrowth_eq_mul_div hK lam n hm₁
  obtain ⟨heq₂, hden₂⟩ := logisticGrowth_eq_mul_div hK lam n hm₂
  rw [heq₁, heq₂, div_le_div_iff₀ hden₁ hden₂]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hK.le hK.le) (Real.exp_nonneg (-lam * (n : ℝ))))
    (sub_nonneg.mpr hle)]

/-- Logistic growth is monotone increasing in the step count $n$ when $\lambda \ge 0$. -/
theorem monotone_logisticGrowth_step {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 ≤ lam)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    Monotone (fun n : ℕ ↦ logisticGrowth K lam n m) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Nat.add_comm, logisticGrowth_add hK lam 1 n hm]
    exact le_logisticGrowth_one hK hlam (logisticGrowth_mem_Icc hK lam n hm)

/-- For any $K \in \mathbb{R}$, $\lambda > 0$, and $m > 0$, $g^{(n)}(m) \to K$ as $n \to \infty$. -/
theorem tendsto_logisticGrowth_atTop (K : ℝ) {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm0 : 0 < m) :
    Filter.Tendsto (fun n : ℕ ↦ logisticGrowth K lam n m) Filter.atTop (nhds K) := by
  rw [funext fun n ↦ logisticGrowth_of_ne_zero hm0.ne']
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-lam * (n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 + (K / m - 1) * Real.exp (-lam * (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hexp.const_mul (K / m - 1))
  have hdiv := Filter.Tendsto.div (f := fun _ : ℕ ↦ K) tendsto_const_nhds hden one_ne_zero
  rwa [div_one] at hdiv

/-- Bundled one-step Verhulst–Quetelet logistic growth map on `Set.Icc (0 : ℝ) K` for `0 ≤ lam`. -/
@[expose]
noncomputable def logisticMarkMap (K : ℝ) (hK : 0 < K) (lam : ℝ) (hlam : 0 ≤ lam)
    (m : Set.Icc (0 : ℝ) K) : Set.Icc (0 : ℝ) K :=
  ⟨logisticGrowth K lam 1 m.1,
    m.2.1.trans (le_logisticGrowth_one hK hlam m.2),
    (logisticGrowth_mem_Icc hK lam 1 m.2).2⟩

theorem logisticMarkMap_def (K : ℝ) (hK : 0 < K) (lam : ℝ) (hlam : 0 ≤ lam)
    (m : Set.Icc (0 : ℝ) K) :
    logisticMarkMap K hK lam hlam m =
      ⟨logisticGrowth K lam 1 m.1,
        m.2.1.trans (le_logisticGrowth_one hK hlam m.2),
        (logisticGrowth_mem_Icc hK lam 1 m.2).2⟩ := rfl

@[simp, grind =]
theorem coe_logisticMarkMap (K : ℝ) (hK : 0 < K) (lam : ℝ) (hlam : 0 ≤ lam)
    (m : Set.Icc (0 : ℝ) K) :
    (logisticMarkMap K hK lam hlam m : ℝ) = logisticGrowth K lam 1 m.1 := rfl

/-- Continuity of the bundled logistic growth map on `Set.Icc (0 : ℝ) K`. -/
theorem continuous_logisticMarkMap (K : ℝ) (hK : 0 < K) (lam : ℝ) (hlam : 0 ≤ lam) :
    Continuous (logisticMarkMap K hK lam hlam) :=
  Continuous.subtype_mk
    ((continuousOn_logisticGrowth hK lam 1).comp_continuous continuous_subtype_val Subtype.prop) _

/-- Inflationary property `(m : ℝ) ≤ logisticMarkMap K hK lam hlam m` on `[0, K]`. -/
theorem le_coe_logisticMarkMap (K : ℝ) (hK : 0 < K) (lam : ℝ) (hlam : 0 ≤ lam)
    (m : Set.Icc (0 : ℝ) K) :
    (m : ℝ) ≤ (logisticMarkMap K hK lam hlam m : ℝ) := le_logisticGrowth_one hK hlam m.2

/-! ### 2. French thinning thresholds $d_n$ and $d^*_\alpha$ -/

/-- Step-$n$ French thinning threshold ratio $\theta_n$, guarded to $0$ at $n = 0$. -/
@[expose]
noncomputable def logisticThresholdTerm (K α pd lam : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (K / (1 - Real.exp (-(n : ℝ) * lam))) *
    (α ^ n * (1 - pd) ^ n - Real.exp (-(n : ℝ) * lam))

theorem logisticThresholdTerm_def (K α pd lam : ℝ) (n : ℕ) :
    logisticThresholdTerm K α pd lam n =
      if n = 0 then 0
      else (K / (1 - Real.exp (-(n : ℝ) * lam))) *
        (α ^ n * (1 - pd) ^ n - Real.exp (-(n : ℝ) * lam)) := rfl

@[simp, grind =]
theorem logisticThresholdTerm_zero (K α pd lam : ℝ) :
    logisticThresholdTerm K α pd lam 0 = 0 := by simp [logisticThresholdTerm]

theorem logisticThresholdTerm_of_ne_zero (K α pd lam : ℝ) {n : ℕ} (hn : n ≠ 0) :
    logisticThresholdTerm K α pd lam n =
      (K / (1 - Real.exp (-(n : ℝ) * lam))) *
        (α ^ n * (1 - pd) ^ n - Real.exp (-(n : ℝ) * lam)) := ite_eq_right hn

/-- Compatibility with the unguarded quotient expression across all `n : ℕ`. -/
theorem logisticThresholdTerm_eq_unconditional_div (K α pd lam : ℝ) (n : ℕ) :
    logisticThresholdTerm K α pd lam n =
      (K / (1 - Real.exp (-(n : ℝ) * lam))) *
        (α ^ n * (1 - pd) ^ n - Real.exp (-(n : ℝ) * lam)) := by
  by_cases hn : n = 0 <;> [simp [hn]; exact logisticThresholdTerm_of_ne_zero K α pd lam hn]

/-- Finite-horizon French thinning threshold $d_n = \max_{0 \le k < \max(n, 1)} \theta_k$. -/
@[expose]
noncomputable def finiteFrenchThreshold (K α pd lam : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (max n 1)).sup' (by simp) (logisticThresholdTerm K α pd lam)

theorem finiteFrenchThreshold_def (K α pd lam : ℝ) (n : ℕ) :
    finiteFrenchThreshold K α pd lam n =
      (Finset.range (max n 1)).sup' (by simp) (logisticThresholdTerm K α pd lam) := rfl

@[simp, grind =]
theorem finiteFrenchThreshold_zero (K α pd lam : ℝ) :
    finiteFrenchThreshold K α pd lam 0 = 0 := by simp [finiteFrenchThreshold]

@[simp, grind =]
theorem finiteFrenchThreshold_one (K α pd lam : ℝ) :
    finiteFrenchThreshold K α pd lam 1 = 0 := by simp [finiteFrenchThreshold]

/-- Infinite-horizon optimal French thinning threshold $d^*_\alpha = \sup_{n \ge 0} \theta_n$. -/
@[expose]
noncomputable def optimalFrenchThreshold (K α pd lam : ℝ) : ℝ :=
  ⨆ n : ℕ, logisticThresholdTerm K α pd lam n

theorem optimalFrenchThreshold_def (K α pd lam : ℝ) :
    optimalFrenchThreshold K α pd lam = ⨆ n : ℕ, logisticThresholdTerm K α pd lam n := rfl

/-- Unconditional real-division form of `optimalFrenchThreshold` matching Theorem 1
(`mdp-arxiv.tex:359–360`), using Lean total real division `x / 0 = 0` at `n = 0`. -/
theorem optimalFrenchThreshold_eq_iSup_div (K α pd lam : ℝ) :
    optimalFrenchThreshold K α pd lam =
      ⨆ n : ℕ, (K / (1 - Real.exp (-(n : ℝ) * lam))) *
        (α ^ n * (1 - pd) ^ n - Real.exp (-(n : ℝ) * lam)) := by
  simp_rw [optimalFrenchThreshold_def, logisticThresholdTerm_eq_unconditional_div]

private lemma one_sub_exp_neg_mul_pos {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - Real.exp (-(k : ℝ) * lam) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  linarith [Real.exp_lt_one_iff.mpr (show -(k : ℝ) * lam < 0 by nlinarith)]

private lemma survivalDiscount_mem_Ico {α pd : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) : α * (1 - pd) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg hα0 (sub_pos.mpr hpd.2).le, by nlinarith [hpd.1, hpd.2]⟩

private lemma geom_sum_real_lt_one {x : ℝ} (hx : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i = (1 - x ^ n) / (1 - x) := by
  rw [geom_sum_eq hx.ne n, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- When $\alpha (1 - p_d) \le e^{-\lambda}$, every threshold term $\theta_k$ is nonpositive. -/
theorem logisticThresholdTerm_nonpos_of_le_exp {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (hle : α * (1 - pd) ≤ Real.exp (-lam)) (k : ℕ) :
    logisticThresholdTerm K α pd lam k ≤ 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [logisticThresholdTerm_of_ne_zero K α pd lam hk0]
    have hden := one_sub_exp_neg_mul_pos hlam (Nat.one_le_iff_ne_zero.mpr hk0)
    have hpow := pow_le_pow_left₀ (mul_nonneg hα0 (sub_pos.mpr hpd.2).le) hle k
    have hexp_pow : (Real.exp (-lam)) ^ k = Real.exp (-(k : ℝ) * lam) := by
      rw [← Real.exp_nat_mul]; ring_nf
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hK.le hden.le)
      (by rw [← mul_pow, ← hexp_pow]; linarith)

/-- Algebraic domination: when $e^{-\lambda} \le \alpha (1 - p_d)$, $\theta_k \le \theta_1$ for
all $k \ge 1$. -/
theorem logisticThresholdTerm_le_one_of_exp_le {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (hge : Real.exp (-lam) ≤ α * (1 - pd)) {k : ℕ} (hk : 1 ≤ k) :
    logisticThresholdTerm K α pd lam k ≤ logisticThresholdTerm K α pd lam 1 := by
  set ρ : ℝ := α * (1 - pd)
  set q : ℝ := Real.exp (-lam)
  have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hqk : q ^ k = Real.exp (-(k : ℝ) * lam) := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  rw [logisticThresholdTerm_of_ne_zero K α pd lam (by omega),
    logisticThresholdTerm_of_ne_zero K α pd lam one_ne_zero]
  simp only [Nat.cast_one, neg_mul, one_mul, pow_one, ← mul_pow]
  change (K / (1 - Real.exp (-(k * lam)))) * (ρ ^ k - Real.exp (-(k * lam))) ≤
    (K / (1 - q)) * (ρ - q)
  have hqk' : q ^ k = Real.exp (-(k * lam)) := by simpa [neg_mul] using hqk
  rw [← hqk']
  have hden_k : 0 < 1 - q ^ k := hqk ▸ one_sub_exp_neg_mul_pos hlam hk
  have hden_1 : 0 < 1 - q := sub_pos.mpr hq1
  have hfac_eq : ρ ^ k - q ^ k = (ρ - q) * ∑ i ∈ Finset.range k, q ^ i * ρ ^ (k - 1 - i) := by
    rw [← (Commute.all ρ q).mul_geom_sum₂ k, (Commute.all ρ q).geom_sum₂_comm k]
  have hsum_le : ∑ i ∈ Finset.range k, q ^ i * ρ ^ (k - 1 - i) ≤ ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.1 hρ.2.le) (pow_nonneg hq0.le _)
  have hnum_le : ρ ^ k - q ^ k ≤ (ρ - q) * ((1 - q ^ k) / (1 - q)) := by
    rw [hfac_eq, ← geom_sum_real_lt_one hq1 k]
    exact mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hge)
  calc
    (K / (1 - q ^ k)) * (ρ ^ k - q ^ k)
        ≤ (K / (1 - q ^ k)) * ((ρ - q) * ((1 - q ^ k) / (1 - q))) :=
      mul_le_mul_of_nonneg_left hnum_le (div_nonneg hK.le hden_k.le)
    _ = (K / (1 - q)) * (ρ - q) := by field_simp [hden_k.ne', hden_1.ne']

/-- Every threshold term $\theta_k$ is bounded above by $\max(0, \theta_1)$. -/
theorem logisticThresholdTerm_le_max_zero_one {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    logisticThresholdTerm K α pd lam k ≤ max 0 (logisticThresholdTerm K α pd lam 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases le_total (α * (1 - pd)) (Real.exp (-lam)) with hle | hge
    · exact (logisticThresholdTerm_nonpos_of_le_exp hK hlam hα0 hpd hle k).trans (le_max_left _ _)
    · exact (logisticThresholdTerm_le_one_of_exp_le hK hlam hα0 hα1 hpd hge
        (Nat.one_le_iff_ne_zero.mpr hk0)).trans (le_max_right _ _)

/-- Boundedness above of the French thinning threshold sequence $(\theta_k)_{k \in \mathbb{N}}$. -/
theorem bddAbove_range_logisticThresholdTerm {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove (Set.range (logisticThresholdTerm K α pd lam)) :=
  ⟨max 0 (logisticThresholdTerm K α pd lam 1), by
    rintro _ ⟨k, rfl⟩; exact logisticThresholdTerm_le_max_zero_one hK hlam hα0 hα1 hpd k⟩

/-- Closed-form collapse $d^*_\alpha = \max(0, \theta_1)$. -/
theorem optimalFrenchThreshold_eq_max_zero_step_one {K α pd lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    optimalFrenchThreshold K α pd lam = max 0 (logisticThresholdTerm K α pd lam 1) := by
  rw [optimalFrenchThreshold_def]
  have hbdd := bddAbove_range_logisticThresholdTerm hK hlam hα0 hα1 hpd
  have h0 : 0 ≤ ⨆ n : ℕ, logisticThresholdTerm K α pd lam n := by
    have hle := le_ciSup hbdd 0
    rwa [logisticThresholdTerm_zero] at hle
  exact le_antisymm (ciSup_le fun k ↦ logisticThresholdTerm_le_max_zero_one hK hlam hα0 hα1 hpd k)
    (max_le h0 (le_ciSup hbdd 1))

/-- Stabilization $d_n = d^*_\alpha$ for all $n \ge 2$. -/
theorem finiteFrenchThreshold_eq_optimalFrenchThreshold {K α pd lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) :
    finiteFrenchThreshold K α pd lam n = optimalFrenchThreshold K α pd lam := by
  rw [finiteFrenchThreshold_def, optimalFrenchThreshold_eq_max_zero_step_one hK hlam hα0 hα1 hpd]
  refine le_antisymm
    ((Finset.sup'_le_iff _ _).mpr fun k _ ↦
      logisticThresholdTerm_le_max_zero_one hK hlam hα0 hα1 hpd k)
    (max_le ?_ ?_)
  · have h0 := Finset.le_sup' (logisticThresholdTerm K α pd lam)
      (Finset.mem_range.mpr (by omega : 0 < max n 1))
    rwa [logisticThresholdTerm_zero] at h0
  · exact Finset.le_sup' (logisticThresholdTerm K α pd lam)
      (Finset.mem_range.mpr (by omega : 1 < max n 1))

/-- Attainment of the supremum defining $d^*_\alpha$. -/
theorem exists_logisticThresholdTerm_eq_optimalFrenchThreshold {K α pd lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, logisticThresholdTerm K α pd lam n = optimalFrenchThreshold K α pd lam := by
  rw [optimalFrenchThreshold_eq_max_zero_step_one hK hlam hα0 hα1 hpd]
  rcases le_total 0 (logisticThresholdTerm K α pd lam 1) with h1 | h0
  · exact ⟨1, (max_eq_right h1).symm⟩
  · exact ⟨0, by simp [max_eq_left h0]⟩

/-- The optimal French thinning threshold satisfies $d^*_\alpha \in [0, K)$. -/
theorem optimalFrenchThreshold_mem_Ico {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    optimalFrenchThreshold K α pd lam ∈ Set.Ico (0 : ℝ) K := by
  rw [optimalFrenchThreshold_eq_max_zero_step_one hK hlam hα0 hα1 hpd]
  refine ⟨le_max_left _ _, max_lt hK ?_⟩
  rw [logisticThresholdTerm_of_ne_zero K α pd lam one_ne_zero]
  simp only [Nat.cast_one, neg_mul, one_mul, pow_one]
  have hden : 0 < 1 - Real.exp (-lam) := by simpa using one_sub_exp_neg_mul_pos hlam le_rfl
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith [(survivalDiscount_mem_Ico hα0 hα1 hpd).2]

/-- Step-$k$ threshold equivalence: for $m \in (0, K]$ and $k \ge 1$,
$\alpha^k (1 - p_d)^k g^{(k)}(m) \le m \iff \theta_k \le m$. -/
theorem pow_mul_logisticGrowth_le_iff_logisticThresholdTerm_le {K lam m : ℝ} (α pd : ℝ)
    (hK : 0 < K) (hlam : 0 < lam) (hm : m ∈ Set.Ioc (0 : ℝ) K) {k : ℕ} (hk : 1 ≤ k) :
    α ^ k * (1 - pd) ^ k * logisticGrowth K lam k m ≤ m ↔
      logisticThresholdTerm K α pd lam k ≤ m := by
  obtain ⟨hg, hden_m⟩ := logisticGrowth_eq_mul_div hK lam k ⟨hm.1.le, hm.2⟩
  have hden_exp : 0 < 1 - Real.exp (-(k : ℝ) * lam) := one_sub_exp_neg_mul_pos hlam hk
  have hexp_eq : Real.exp (-lam * (k : ℝ)) = Real.exp (-(k : ℝ) * lam) := by ring_nf
  have hden_m' : 0 < m + (K - m) * Real.exp (-(k : ℝ) * lam) := hexp_eq ▸ hden_m
  rw [hg, hexp_eq, logisticThresholdTerm_of_ne_zero K α pd lam (by omega),
    ← mul_div_assoc, div_le_iff₀ hden_m', div_mul_eq_mul_div, div_le_iff₀ hden_exp]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · linarith [le_of_mul_le_mul_right (show α ^ k * (1 - pd) ^ k * K * m ≤
      (m + (K - m) * Real.exp (-(k : ℝ) * lam)) * m by linarith) hm.1]
  · nlinarith [hm.1, show α ^ k * (1 - pd) ^ k * K ≤
      m + (K - m) * Real.exp (-(k : ℝ) * lam) by linarith]

/-! ### 3. Single-point factors $s_k(m)$ and $s(m)$ & unimodal first-crossing identity -/

/-- Finite-horizon single-point reward factor $s_k(m)$ ($0$ at $k = 0$). -/
@[expose]
noncomputable def finitePointFactor (K α pd lam : ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  if hk : k = 0 then 0
  else (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk)
    (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m)

theorem finitePointFactor_def (K α pd lam : ℝ) (k : ℕ) (m : ℝ) :
    finitePointFactor K α pd lam k m =
      if hk : k = 0 then 0
      else (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk)
        (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m) := rfl

@[simp, grind =]
theorem finitePointFactor_zero (K α pd lam m : ℝ) :
    finitePointFactor K α pd lam 0 m = 0 := by simp [finitePointFactor]

@[simp, grind =]
theorem finitePointFactor_one {K : ℝ} (hK : K ≠ 0) (α pd lam m : ℝ) :
    finitePointFactor K α pd lam 1 m = m := by simp [finitePointFactor, hK]

@[simp, grind =]
theorem finitePointFactor_zero_mark (K α pd lam : ℝ) (k : ℕ) :
    finitePointFactor K α pd lam k 0 = 0 := by
  by_cases hk : k = 0 <;> simp [finitePointFactor, hk]

/-- Infinite-horizon single-point reward factor $s(m)$. -/
@[expose]
noncomputable def optimalPointFactor (K α pd lam : ℝ) (m : ℝ) : ℝ :=
  ⨆ n : ℕ, α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m

theorem optimalPointFactor_def (K α pd lam m : ℝ) :
    optimalPointFactor K α pd lam m =
      ⨆ n : ℕ, α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m := rfl

@[simp, grind =]
theorem optimalPointFactor_zero_mark (K α pd lam : ℝ) :
    optimalPointFactor K α pd lam 0 = 0 := by simp [optimalPointFactor]

/-- For $m > 0$, `optimalPointFactor` equals the supremum of the explicit logistic fractions. -/
theorem optimalPointFactor_eq_iSup_div (K α pd lam : ℝ) {m : ℝ} (hm : 0 < m) :
    optimalPointFactor K α pd lam m =
      ⨆ n : ℕ, (K * α ^ n * (1 - pd) ^ n) /
        (1 + (K / m - 1) * Real.exp (-lam * (n : ℝ))) := by
  rw [optimalPointFactor_def]; congr 1; ext n; rw [logisticGrowth_of_ne_zero hm.ne']; ring

private lemma pointTerm_mem_Icc {K α pd : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) (n : ℕ) :
    α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m ∈ Set.Icc (0 : ℝ) K := by
  have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
  have hg := logisticGrowth_mem_Icc hK lam n hm
  rw [← mul_pow]
  exact ⟨mul_nonneg (pow_nonneg hρ.1 n) hg.1,
    by simpa using mul_le_mul (pow_le_one₀ hρ.1 hρ.2.le) hg.2 hg.1 zero_le_one⟩

/-- Boundedness above of $n \mapsto \alpha^n (1 - p_d)^n g^{(n)}(m)$ on $[0, K]$. -/
theorem bddAbove_range_optimalPointFactorTerm {K α pd : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    BddAbove (Set.range fun n : ℕ ↦ α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m) :=
  ⟨K, by rintro _ ⟨n, rfl⟩; exact (pointTerm_mem_Icc hK hα0 hα1 hpd lam hm n).2⟩

/-- The infinite-horizon single-point factor $s(m)$ takes values in $[0, K]$. -/
theorem optimalPointFactor_mem_Icc {K α pd lam : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    optimalPointFactor K α pd lam m ∈ Set.Icc (0 : ℝ) K := by
  rw [optimalPointFactor_def]
  have hbdd := bddAbove_range_optimalPointFactorTerm hK hα0 hα1 hpd lam hm
  have h0 := le_ciSup hbdd 0
  simp only [pow_zero, one_mul, logisticGrowth_zero_step hK.ne'] at h0
  exact ⟨hm.1.trans h0, ciSup_le fun n ↦ (pointTerm_mem_Icc hK hα0 hα1 hpd lam hm n).2⟩

private lemma range_succ_sup'_eq_max (f : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) f =
      max (f 0) ((Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) fun j ↦ f (j + 1)) := by
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j hj ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_range.mpr (Nat.succ_pos n)))
      ((Finset.sup'_le_iff _ _).mpr fun j hj ↦
        Finset.le_sup' f (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega))))
  rcases j with _ | j
  · exact le_max_left _ _
  · exact (Finset.le_sup' (fun i ↦ f (i + 1))
      (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega))).trans
      (le_max_right _ _)

/-- Dynamic programming recurrence $\max(m, \alpha (1 - p_d) s_n(g^{(1)}(m))) = s_{n+1}(m)$. -/
theorem max_mark_mul_finitePointFactor_eq_succ {K α pd lam : ℝ} (hK : 0 < K)
    (hα0 : 0 ≤ α) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    max m (α * (1 - pd) * finitePointFactor K α pd lam n (logisticGrowth K lam 1 m)) =
      finitePointFactor K α pd lam (n + 1) m := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hm.1, hK.ne']
  · have hρ0 : 0 ≤ α * (1 - pd) := mul_nonneg hα0 (sub_pos.mpr hpd.2).le
    rw [finitePointFactor_def K α pd lam n, dite_eq_right hn,
      finitePointFactor_def K α pd lam (n + 1), dite_eq_right (Nat.succ_ne_zero n),
      range_succ_sup'_eq_max _ hn,
      Finset.apply_sup'_eq_sup'_comp (Finset.nonempty_range_iff.mpr hn)
        (fun x ↦ α * (1 - pd) * x) (fun x y ↦ mul_max_of_nonneg x y hρ0)]
    simp only [pow_zero, one_mul, logisticGrowth_zero_step hK.ne']; congr 1
    refine Finset.sup'_congr (Finset.nonempty_range_iff.mpr hn) rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, ← logisticGrowth_add hK lam j 1 hm, pow_succ]; ring

/-- Finite-horizon threshold characterization on all of $[0, K]$ (including $m = 0$). -/
theorem mul_finitePointFactor_le_iff {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    α * (1 - pd) * finitePointFactor K α pd lam n (logisticGrowth K lam 1 m) ≤ m ↔
      m = 0 ∨ finiteFrenchThreshold K α pd lam (n + 1) ≤ m := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · simp
  · simp only [hm_pos.ne', false_or]
    have hmax_iff : α * (1 - pd) * finitePointFactor K α pd lam n (logisticGrowth K lam 1 m) ≤ m ↔
        finitePointFactor K α pd lam (n + 1) m ≤ m := by
      rw [← max_mark_mul_finitePointFactor_eq_succ hK hα0 hpd n hm, max_le_iff]
      exact ⟨fun h ↦ ⟨le_rfl, h⟩, fun h ↦ h.2⟩
    rw [hmax_iff, finitePointFactor_def, dite_eq_right (Nat.succ_ne_zero n),
      finiteFrenchThreshold_def]
    simp only [Finset.sup'_le_iff, Finset.mem_range, Nat.max_eq_left (Nat.succ_pos n)]
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hm.1
      · exact (pow_mul_logisticGrowth_le_iff_logisticThresholdTerm_le α pd hK hlam
          ⟨hm_pos, hm.2⟩ (Nat.one_le_iff_ne_zero.mpr hk0)).mp (h k hk)
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp [hK.ne']
      · exact (pow_mul_logisticGrowth_le_iff_logisticThresholdTerm_le α pd hK hlam
          ⟨hm_pos, hm.2⟩ (Nat.one_le_iff_ne_zero.mpr hk0)).mpr (h k hk)

/-- French thinning at threshold $d_{n+1}$ achieves $s_{n+1}(m)$ across all $m \in [0, K]$. -/
theorem frenchThinning_step_eq_finitePointFactor {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    (if m < finiteFrenchThreshold K α pd lam (n + 1) then
      α * (1 - pd) * finitePointFactor K α pd lam n (logisticGrowth K lam 1 m)
     else m) = finitePointFactor K α pd lam (n + 1) m := by
  rw [← max_mark_mul_finitePointFactor_eq_succ hK hα0 hpd n hm]
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · simp
  · split_ifs with hlt
    · have hnot : ¬ (m = 0 ∨ finiteFrenchThreshold K α pd lam (n + 1) ≤ m) := by
        push Not; exact ⟨hm_pos.ne', hlt⟩
      exact (max_eq_right (lt_of_not_ge
        ((mul_finitePointFactor_le_iff hK hlam hα0 hpd n hm).not.mpr hnot)).le).symm
    · exact (max_eq_left ((mul_finitePointFactor_le_iff hK hlam hα0 hpd n hm).mpr
        (Or.inr (le_of_not_gt hlt)))).symm

/-- Continuity of the finite-horizon single-point factor $s_k$ on $[0, K]$. -/
theorem continuousOn_finitePointFactor {K : ℝ} (hK : 0 < K) (α pd lam : ℝ) (k : ℕ) :
    ContinuousOn (finitePointFactor K α pd lam k) (Set.Icc (0 : ℝ) K) := by
  by_cases hk : k = 0
  · subst hk
    rw [show finitePointFactor K α pd lam 0 = fun _ ↦ (0 : ℝ) from
      funext fun m ↦ finitePointFactor_zero K α pd lam m]
    exact continuousOn_const
  · rw [show finitePointFactor K α pd lam k =
        fun m ↦ (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk)
          (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m) from
        funext fun _ ↦ dite_eq_right hk]
    exact ContinuousOn.finset_sup'_apply (Finset.nonempty_range_iff.mpr hk) fun j _ ↦
      continuousOn_const.mul (continuousOn_logisticGrowth hK lam j)

private lemma monotone_prefixSup (u : ℕ → ℝ) (hu0 : 0 ≤ u 0) :
    Monotone (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ)
      else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) u) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simpa using hu0
  · simp only [hn, Nat.succ_ne_zero, ↓reduceDIte]
    exact Finset.sup'_mono u (Finset.range_mono (Nat.le_succ n))
      (Finset.nonempty_range_iff.mpr hn)

private lemma tendsto_prefixSup_atTop {u : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hu0 : 0 ≤ u 0)
    (hub : ∀ n, u n ≤ B) :
    Filter.Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ)
      else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) u)
      Filter.atTop (nhds (⨆ n : ℕ, u n)) := by
  let S : ℕ → ℝ := fun n ↦ if hn : n = 0 then 0
    else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) u
  have hbdd_u : BddAbove (Set.range u) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hub n⟩
  have hbdd_S : BddAbove (Set.range S) := ⟨B, by
    rintro _ ⟨n, rfl⟩; by_cases hn : n = 0
    · simp [S, hn, hB0]
    · simp only [S, hn, ↓reduceDIte, Finset.sup'_le_iff]; exact fun k _ ↦ hub k⟩
  have hsup_eq : (⨆ n : ℕ, S n) = ⨆ n : ℕ, u n := by
    refine le_antisymm (ciSup_le fun n ↦ ?_)
      (ciSup_le fun k ↦ le_trans ?_ (le_ciSup hbdd_S (k + 1)))
    · by_cases hn : n = 0
      · simp only [S, hn, ↓reduceDIte]; exact hu0.trans (le_ciSup hbdd_u 0)
      · simp only [S, hn, ↓reduceDIte, Finset.sup'_le_iff]; exact fun k _ ↦ le_ciSup hbdd_u k
    · simp only [S, Nat.succ_ne_zero, ↓reduceDIte]
      exact Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact hsup_eq ▸ tendsto_atTop_ciSup (monotone_prefixSup u hu0) hbdd_S

/-- Monotonicity of $k \mapsto s_k(m)$ on $[0, K]$. -/
theorem monotone_finitePointFactor {K : ℝ} (hK : 0 < K) (α pd lam : ℝ) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) K) :
    Monotone (fun k : ℕ ↦ finitePointFactor K α pd lam k m) :=
  monotone_prefixSup (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m)
    (by simpa [hK.ne'] using hm.1)

/-- Pointwise convergence $s_n(m) \to s(m)$ as $n \to \infty$ for $m \in [0, K]$. -/
theorem tendsto_finitePointFactor_atTop {K α pd lam : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    Filter.Tendsto (fun n : ℕ ↦ finitePointFactor K α pd lam n m) Filter.atTop
      (nhds (optimalPointFactor K α pd lam m)) :=
  tendsto_prefixSup_atTop hK.le (by simpa [hK.ne'] using hm.1)
    (fun n ↦ (pointTerm_mem_Icc hK hα0 hα1 hpd lam hm n).2)

/-- Attainment of the supremum in $s(m)$. -/
theorem exists_eq_optimalPointFactor {K α pd lam : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    ∃ n : ℕ, α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m =
      optimalPointFactor K α pd lam m := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · exact ⟨0, by simp⟩
  · have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦ α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n ↦ (pointTerm_mem_Icc hK hα0 hα1 hpd lam hm n).1) (fun n ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const K)
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left (logisticGrowth_mem_Icc hK lam n hm).2 (pow_nonneg hρ.1 n)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) m hm_pos
    obtain ⟨n₀, _, hn₀_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m)
    rw [optimalPointFactor_def]
    refine ⟨n₀, le_antisymm
      (le_ciSup (bddAbove_range_optimalPointFactorTerm hK hα0 hα1 hpd lam hm) n₀) ?_⟩
    rw [← hn₀_eq]
    refine ciSup_le fun k ↦ ?_
    by_cases hk : k < N + 1
    · exact Finset.le_sup' (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m)
        (Finset.mem_range.mpr hk)
    · have hdist := hN k (by omega)
      rw [Real.dist_0_eq_abs, abs_of_nonneg (pointTerm_mem_Icc hK hα0 hα1 hpd lam hm k).1] at hdist
      have h0 := Finset.le_sup' (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m)
        (Finset.mem_range.mpr (Nat.succ_pos N))
      simp only [pow_zero, one_mul, logisticGrowth_zero_step hK.ne'] at h0
      exact hdist.le.trans h0

/-- Measurability of $m \mapsto s(m)$ on $\mathbb{R}$. -/
theorem measurable_optimalPointFactor (K α pd lam : ℝ) :
    Measurable (optimalPointFactor K α pd lam) := by
  refine Measurable.iSup fun n ↦ measurable_const.mul ?_
  unfold logisticGrowth
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- Continuity of the infinite-horizon single-point factor $s(m)$ on $[0, K]$. -/
theorem continuousOn_optimalPointFactor {K α pd : ℝ} (hK : 0 < K) (lam : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (optimalPointFactor K α pd lam) (Set.Icc (0 : ℝ) K) := by
  have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
  refine Metric.continuousOn_iff.mpr fun m₀ hm₀ ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by linarith
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (α * (1 - pd)) ^ n * K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const K
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 3) hε3
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousOn_iff.mp (continuousOn_finitePointFactor hK α pd lam (N + 1)) m₀ hm₀
      (ε / 3) hε3
  refine ⟨δ, hδ, fun m hm hdist ↦ ?_⟩
  have h_approx : ∀ y ∈ Set.Icc (0 : ℝ) K,
      |optimalPointFactor K α pd lam y - finitePointFactor K α pd lam (N + 1) y| ≤ ε / 3 := by
    intro y hy
    have hle : finitePointFactor K α pd lam (N + 1) y ≤ optimalPointFactor K α pd lam y := by
      rw [optimalPointFactor_def, finitePointFactor_def, dite_eq_right (Nat.succ_ne_zero N),
        Finset.sup'_le_iff]
      exact fun j _ ↦ le_ciSup (bddAbove_range_optimalPointFactorTerm hK hα0 hα1 hpd lam hy) j
    have hub : optimalPointFactor K α pd lam y ≤
        max (finitePointFactor K α pd lam (N + 1) y) (ε / 3) := by
      rw [optimalPointFactor_def]
      refine ciSup_le fun k ↦ ?_
      by_cases hk : k < N + 1
      · refine le_trans ?_ (le_max_left _ _)
        rw [finitePointFactor_def, dite_eq_right (Nat.succ_ne_zero N)]
        exact Finset.le_sup' (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j y)
          (Finset.mem_range.mpr hk)
      · refine le_trans ?_ (le_max_right _ _)
        have hb := hN k (by omega)
        rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hρ.1 k) hK.le)] at hb
        refine le_trans ?_ hb.le
        rw [← mul_pow]
        exact mul_le_mul_of_nonneg_left (logisticGrowth_mem_Icc hK lam k hy).2 (pow_nonneg hρ.1 k)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have h0 := Finset.le_sup' (fun j ↦ α ^ j * (1 - pd) ^ j * logisticGrowth K lam j y)
      (Finset.mem_range.mpr (Nat.succ_pos N))
    simp only [pow_zero, one_mul, logisticGrowth_zero_step hK.ne'] at h0
    have hnonneg_f : 0 ≤ finitePointFactor K α pd lam (N + 1) y := by
      rw [finitePointFactor_def, dite_eq_right (Nat.succ_ne_zero N)]
      exact hy.1.trans h0
    rcases le_total (finitePointFactor K α pd lam (N + 1) y) (ε / 3) with hsmall | hlarge
    · rw [max_eq_right hsmall] at hub; linarith
    · rw [max_eq_left hlarge] at hub; linarith
  have h1 := abs_le.mp (h_approx m hm)
  have h2 := abs_le.mp (h_approx m₀ hm₀)
  have h3 := abs_lt.mp (show |finitePointFactor K α pd lam (N + 1) m -
      finitePointFactor K α pd lam (N + 1) m₀| < ε / 3 by
    simpa [Real.dist_eq] using hclose m hm hdist)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma step_one_trajectory_le_iff {K α pd lam y : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) K) :
    α * (1 - pd) * logisticGrowth K lam 1 y ≤ y ↔ optimalFrenchThreshold K α pd lam ≤ y := by
  have h1 := pow_mul_logisticGrowth_le_iff_logisticThresholdTerm_le α pd hK hlam hy (k := 1) le_rfl
  simp only [pow_one] at h1
  rw [h1, optimalFrenchThreshold_eq_max_zero_step_one hK hlam hα0 hα1 hpd, max_le_iff]
  exact ⟨fun h ↦ ⟨hy.1.le, h⟩, fun h ↦ h.2⟩

/-- Infinite-horizon French thinning single-point identity: for any $m \in [0, K]$, harvesting
at the unique first epoch $i$ where $g^{(i)}(m) \ge d^*_\alpha$ achieves $s(m)$. -/
theorem tsum_firstCrossing_eq_optimalPointFactor {K α pd lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    (∑' i : ℕ, α ^ i * (1 - pd) ^ i *
      (if (∀ j < i, logisticGrowth K lam j m < optimalFrenchThreshold K α pd lam) ∧
          optimalFrenchThreshold K α pd lam ≤ logisticGrowth K lam i m
        then logisticGrowth K lam i m else 0)) =
      optimalPointFactor K α pd lam m := by
  set dStar := optimalFrenchThreshold K α pd lam
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · simp [logisticGrowth_zero_mark, optimalPointFactor_zero_mark]
  · have hd_lt : dStar < K := (optimalFrenchThreshold_mem_Ico hK hlam hα0 hα1 hpd).2
    have hex : ∃ n : ℕ, dStar ≤ logisticGrowth K lam n m := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
        (tendsto_logisticGrowth_atTop K hlam hm_pos)) (K - dStar) (sub_pos.mpr hd_lt)
      have hb := hN N le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (logisticGrowth_mem_Icc hK lam N hm).2)] at hb
      exact ⟨N, by linarith⟩
    classical
    let iStar := Nat.find hex
    have hi_ge : dStar ≤ logisticGrowth K lam iStar m := Nat.find_spec hex
    have hi_lt : ∀ j < iStar, logisticGrowth K lam j m < dStar :=
      fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)
    have hsingle : ∀ i : ℕ, i ≠ iStar →
        α ^ i * (1 - pd) ^ i *
          (if (∀ j < i, logisticGrowth K lam j m < dStar) ∧ dStar ≤ logisticGrowth K lam i m
            then logisticGrowth K lam i m else 0) = 0 := fun i hi ↦ by
      rcases lt_trichotomy i iStar with hlt | rfl | hgt
      · simp [not_le_of_gt (hi_lt i hlt)]
      · exact (hi rfl).elim
      · simp [show ¬ (∀ j < i, logisticGrowth K lam j m < dStar) from
          fun hall ↦ not_lt_of_ge hi_ge (hall iStar hgt)]
    rw [(hasSum_single iStar hsingle).tsum_eq, ite_eq_left ⟨hi_lt, hi_ge⟩]
    have hg_pos : ∀ k : ℕ, logisticGrowth K lam k m ∈ Set.Ioc (0 : ℝ) K := fun k ↦ by
      have hle0 := monotone_logisticGrowth_step hK hlam.le hm (Nat.zero_le k)
      simp only [logisticGrowth_zero_step hK.ne'] at hle0
      exact ⟨lt_of_lt_of_le hm_pos hle0, (logisticGrowth_mem_Icc hK lam k hm).2⟩
    have hρ0 : 0 ≤ α * (1 - pd) := (survivalDiscount_mem_Ico hα0 hα1 hpd).1
    have hstep_up : ∀ j < iStar,
        α ^ j * (1 - pd) ^ j * logisticGrowth K lam j m ≤
          α ^ (j + 1) * (1 - pd) ^ (j + 1) * logisticGrowth K lam (j + 1) m := by
      intro j hj
      set y := logisticGrowth K lam j m
      have hnot_le : ¬ (α * (1 - pd) * logisticGrowth K lam 1 y ≤ y) := by
        rw [step_one_trajectory_le_iff hK hlam hα0 hα1 hpd (hg_pos j)]
        exact not_le_of_gt (hi_lt j hj)
      have hmul := mul_le_mul_of_nonneg_left (lt_of_not_ge hnot_le).le (pow_nonneg hρ0 j)
      rw [show logisticGrowth K lam (j + 1) m = logisticGrowth K lam 1 y by
        rw [Nat.add_comm, logisticGrowth_add hK lam 1 j hm]]
      calc
        α ^ j * (1 - pd) ^ j * y = (α * (1 - pd)) ^ j * y := by rw [mul_pow]
        _ ≤ (α * (1 - pd)) ^ j * (α * (1 - pd) * logisticGrowth K lam 1 y) := hmul
        _ = α ^ (j + 1) * (1 - pd) ^ (j + 1) * logisticGrowth K lam 1 y := by rw [mul_pow]; ring
    have hstep_down : ∀ k : ℕ, iStar ≤ k →
        α ^ (k + 1) * (1 - pd) ^ (k + 1) * logisticGrowth K lam (k + 1) m ≤
          α ^ k * (1 - pd) ^ k * logisticGrowth K lam k m := by
      intro k hk
      set y := logisticGrowth K lam k m
      have hle_step : α * (1 - pd) * logisticGrowth K lam 1 y ≤ y :=
        (step_one_trajectory_le_iff hK hlam hα0 hα1 hpd (hg_pos k)).mpr
          (hi_ge.trans (monotone_logisticGrowth_step hK hlam.le hm hk))
      have hmul := mul_le_mul_of_nonneg_left hle_step (pow_nonneg hρ0 k)
      rw [show logisticGrowth K lam (k + 1) m = logisticGrowth K lam 1 y by
        rw [Nat.add_comm, logisticGrowth_add hK lam 1 k hm]]
      calc
        α ^ (k + 1) * (1 - pd) ^ (k + 1) * logisticGrowth K lam 1 y
            = (α * (1 - pd)) ^ k * (α * (1 - pd) * logisticGrowth K lam 1 y) := by
              rw [mul_pow]; ring
        _ ≤ (α * (1 - pd)) ^ k * y := hmul
        _ = α ^ k * (1 - pd) ^ k * y := by rw [mul_pow]
    rw [optimalPointFactor_def]
    refine le_antisymm
      (le_ciSup (bddAbove_range_optimalPointFactorTerm hK hα0 hα1 hpd lam hm) iStar)
      (ciSup_le fun n ↦ ?_)
    have hup : ∀ d : ℕ, n + d ≤ iStar →
        α ^ n * (1 - pd) ^ n * logisticGrowth K lam n m ≤
          α ^ (n + d) * (1 - pd) ^ (n + d) * logisticGrowth K lam (n + d) m := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact (ih (by omega)).trans (hstep_up (n + d) (by omega))
    have hdown : ∀ d : ℕ,
        α ^ (iStar + d) * (1 - pd) ^ (iStar + d) * logisticGrowth K lam (iStar + d) m ≤
          α ^ iStar * (1 - pd) ^ iStar * logisticGrowth K lam iStar m := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact (hstep_down (iStar + d) (Nat.le_add_right iStar d)).trans ih
    rcases le_or_gt n iStar with hle | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      simpa [← hd] using hup d (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
      simpa [← hd] using hdown d

/-! ### 4. General growth factors and discrepancy witness -/

/-- Finite-horizon general-growth upper-bound factor $\hat s_n(m)$ ($0$ at $n = 0$). -/
@[expose]
noncomputable def hatFactorStep (α pd : ℝ) (g : ℝ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if hn : n = 0 then 0
  else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
    (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m)

theorem hatFactorStep_def (α pd : ℝ) (g : ℝ → ℝ) (n : ℕ) (m : ℝ) :
    hatFactorStep α pd g n m =
      if hn : n = 0 then 0
      else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m) := rfl

@[simp, grind =]
theorem hatFactorStep_zero (α pd : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    hatFactorStep α pd g 0 m = 0 := by simp [hatFactorStep]

@[simp, grind =]
theorem hatFactorStep_one (α pd : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    hatFactorStep α pd g 1 m = m := by simp [hatFactorStep]

/-- Infinite-horizon general-growth upper-bound factor $\hat s(m)$. -/
@[expose]
noncomputable def hatFactor (α pd : ℝ) (g : ℝ → ℝ) (m : ℝ) : ℝ :=
  ⨆ n : ℕ, α ^ n * (1 - pd) ^ n * g^[n] m

theorem hatFactor_def (α pd : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    hatFactor α pd g m = ⨆ n : ℕ, α ^ n * (1 - pd) ^ n * g^[n] m := rfl

/-- Finite-horizon hard-core lower-bound factor $\tilde s_n(x, m)$ parameterized by
`areaCap` ($|b(x, K) \cap W|$) and birth intensity $\beta$. -/
@[expose]
noncomputable def tildeFactorStep (K α pd β areaCap : ℝ) (g : ℝ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if hn : n = 0 then 0
  else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
    (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m -
      α * K * β * areaCap * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i)

theorem tildeFactorStep_def (K α pd β areaCap : ℝ) (g : ℝ → ℝ) (n : ℕ) (m : ℝ) :
    tildeFactorStep K α pd β areaCap g n m =
      if hn : n = 0 then 0
      else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m -
          α * K * β * areaCap * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i) := rfl

@[simp, grind =]
theorem tildeFactorStep_zero (K α pd β areaCap : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    tildeFactorStep K α pd β areaCap g 0 m = 0 := by simp [tildeFactorStep]

@[simp, grind =]
theorem tildeFactorStep_one (K α pd β areaCap : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    tildeFactorStep K α pd β areaCap g 1 m = m := by simp [tildeFactorStep]

/-- Infinite-horizon hard-core lower-bound factor $\tilde s(x, m)$ retaining $\beta$. -/
@[expose]
noncomputable def tildeFactor (K α pd β areaCap : ℝ) (g : ℝ → ℝ) (m : ℝ) : ℝ :=
  ⨆ n : ℕ, (α ^ n * (1 - pd) ^ n * g^[n] m -
    α * K * β * areaCap * ∑ i ∈ Finset.range n, α ^ i * (1 - pd) ^ i)

theorem tildeFactor_def (K α pd β areaCap : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    tildeFactor K α pd β areaCap g m =
      ⨆ n : ℕ, (α ^ n * (1 - pd) ^ n * g^[n] m -
        α * K * β * areaCap * ∑ i ∈ Finset.range n, α ^ i * (1 - pd) ^ i) := rfl

/-- Variant of `tildeFactor` omitting the birth-intensity factor $\beta$ in the ball-area
penalty. -/
@[expose]
noncomputable def tildeFactorPrintedNoBeta (K α pd areaCap : ℝ) (g : ℝ → ℝ) (m : ℝ) : ℝ :=
  ⨆ n : ℕ, (α ^ n * (1 - pd) ^ n * g^[n] m -
    α * K * areaCap * ∑ i ∈ Finset.range n, α ^ i * (1 - pd) ^ i)

theorem tildeFactorPrintedNoBeta_def (K α pd areaCap : ℝ) (g : ℝ → ℝ) (m : ℝ) :
    tildeFactorPrintedNoBeta K α pd areaCap g m =
      ⨆ n : ℕ, (α ^ n * (1 - pd) ^ n * g^[n] m -
        α * K * areaCap * ∑ i ∈ Finset.range n, α ^ i * (1 - pd) ^ i) := rfl

/-- Dynamic programming step recurrence for $\hat s_{n+1}(m)$. -/
theorem hatFactorStep_succ {α pd : ℝ} (hα0 : 0 ≤ α) (hpd1 : pd ≤ 1) (g : ℝ → ℝ)
    (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) :
    hatFactorStep α pd g (n + 1) m = max m (α * (1 - pd) * hatFactorStep α pd g n (g m)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hm0]
  · have hρ0 : 0 ≤ α * (1 - pd) := mul_nonneg hα0 (sub_nonneg.mpr hpd1)
    rw [hatFactorStep_def α pd g (n + 1), dite_eq_right (Nat.succ_ne_zero n),
      hatFactorStep_def α pd g n, dite_eq_right hn, range_succ_sup'_eq_max _ hn,
      Finset.apply_sup'_eq_sup'_comp (Finset.nonempty_range_iff.mpr hn)
        (fun x ↦ α * (1 - pd) * x) (fun x y ↦ mul_max_of_nonneg x y hρ0)]
    simp only [pow_zero, one_mul, Function.iterate_zero_apply]; congr 1
    refine Finset.sup'_congr (Finset.nonempty_range_iff.mpr hn) rfl fun k _ ↦ ?_
    simp only [Function.comp_apply, ← Function.iterate_succ_apply, pow_succ]; ring

/-- Dynamic programming step recurrence for $\tilde s_{n+1}(x, m)$. -/
theorem tildeFactorStep_succ {K α pd β areaCap : ℝ} (hK0 : 0 ≤ K) (hα0 : 0 ≤ α)
    (hpd1 : pd ≤ 1) (hβ0 : 0 ≤ β) (harea : 0 ≤ areaCap) (g : ℝ → ℝ)
    (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) :
    tildeFactorStep K α pd β areaCap g (n + 1) m =
      max m (α * (1 - pd) * tildeFactorStep K α pd β areaCap g n (g m) -
        α * K * β * areaCap) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.zero_add, tildeFactorStep_one, tildeFactorStep_zero, mul_zero, zero_sub]
    have hpen : 0 ≤ α * K * β * areaCap := by positivity
    exact (max_eq_left (by linarith)).symm
  · have hρ0 : 0 ≤ α * (1 - pd) := mul_nonneg hα0 (sub_nonneg.mpr hpd1)
    rw [tildeFactorStep_def K α pd β areaCap g (n + 1), dite_eq_right (Nat.succ_ne_zero n),
      tildeFactorStep_def K α pd β areaCap g n, dite_eq_right hn, range_succ_sup'_eq_max _ hn]
    have haff : ∀ x y : ℝ, α * (1 - pd) * max x y - α * K * β * areaCap =
        max (α * (1 - pd) * x - α * K * β * areaCap)
          (α * (1 - pd) * y - α * K * β * areaCap) := fun x y ↦ by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy, max_eq_right (by nlinarith)]
      · rw [max_eq_left hyx, max_eq_left (by nlinarith)]
    rw [Finset.apply_sup'_eq_sup'_comp (Finset.nonempty_range_iff.mpr hn)
      (fun x ↦ α * (1 - pd) * x - α * K * β * areaCap) haff]
    simp only [pow_zero, one_mul, Function.iterate_zero_apply, Finset.range_zero,
      Finset.sum_empty, mul_zero, sub_zero]; congr 1
    refine Finset.sup'_congr (Finset.nonempty_range_iff.mpr hn) rfl fun k _ ↦ ?_
    simp only [Function.comp_apply, ← Function.iterate_succ_apply]
    have hgeom : ∑ i ∈ Finset.range (k + 1), α ^ i * (1 - pd) ^ i =
        1 + α * (1 - pd) * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i := by
      simp_rw [← mul_pow]; rw [geom_sum_succ, add_comm]
    rw [hgeom, pow_succ, pow_succ]; ring

/-- Specialization of $\hat s_n(m)$ to one-step logistic growth. -/
theorem hatFactorStep_logisticGrowth_eq {K α pd lam : ℝ} (hK : 0 < K)
    {n : ℕ} (hn : n ≠ 0) {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) K) :
    hatFactorStep α pd (logisticGrowth K lam 1) n m =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun i ↦ (K * α ^ i * (1 - pd) ^ i) /
          (1 + (K / m - 1) * Real.exp (-lam * (i : ℝ)))) := by
  rw [hatFactorStep_def, dite_eq_right hn]
  refine Finset.sup'_congr (Finset.nonempty_range_iff.mpr hn) rfl fun i _ ↦ ?_
  rw [iterate_logisticGrowth_one hK lam i ⟨hm.1.le, hm.2⟩, logisticGrowth_of_ne_zero hm.1.ne']
  ring

/-- Specialization of $\tilde s_n(x, m)$ to one-step logistic growth. -/
theorem tildeFactorStep_logisticGrowth_eq {K α pd β areaCap lam : ℝ} (hK : 0 < K)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : n ≠ 0) {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) K) :
    tildeFactorStep K α pd β areaCap (logisticGrowth K lam 1) n m =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn)
        (fun i ↦ (K * α ^ i * (1 - pd) ^ i) /
            (1 + (K / m - 1) * Real.exp (-lam * (i : ℝ))) -
          α * K * β * areaCap *
            ((1 - α ^ i * (1 - pd) ^ i) / (1 - α * (1 - pd)))) := by
  have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
  rw [tildeFactorStep_def, dite_eq_right hn]
  refine Finset.sup'_congr (Finset.nonempty_range_iff.mpr hn) rfl fun i _ ↦ ?_
  rw [iterate_logisticGrowth_one hK lam i ⟨hm.1.le, hm.2⟩, logisticGrowth_of_ne_zero hm.1.ne']
  have hgeom : ∑ j ∈ Finset.range i, α ^ j * (1 - pd) ^ j =
       (1 - α ^ i * (1 - pd) ^ i) / (1 - α * (1 - pd)) := by
    simp_rw [← mul_pow]; exact geom_sum_real_lt_one hρ.2 i
  rw [hgeom]; ring

private lemma iterate_mem_Icc {K : ℝ} {g : ℝ → ℝ}
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K) (k : ℕ)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) : g^[k] m ∈ Set.Icc (0 : ℝ) K := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih => exact ih (hg m hm)

private lemma hatTerm_le {K α pd : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K)
    (k : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    α ^ k * (1 - pd) ^ k * g^[k] m ≤ K := by
  have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
  have hgk := iterate_mem_Icc hg k hm
  rw [← mul_pow]
  simpa using mul_le_mul (pow_le_one₀ hρ.1 hρ.2.le) hgk.2 hgk.1 zero_le_one

private lemma tildeTerm_le {K α pd β areaCap : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (hβ0 : 0 ≤ β) (harea : 0 ≤ areaCap)
    {g : ℝ → ℝ} (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K)
    (k : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    α ^ k * (1 - pd) ^ k * g^[k] m -
      α * K * β * areaCap * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i ≤ K := by
  have hρ := survivalDiscount_mem_Ico hα0 hα1 hpd
  have hpen : 0 ≤ α * K * β * areaCap * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [← mul_pow]; exact pow_nonneg hρ.1 i
  linarith [hatTerm_le hα0 hα1 hpd hg k hm]

/-- For a self-map $g$ of $[0, K]$ with $0 < K$, $0 \le \alpha < 1$, and $p_d \in (0, 1)$,
$\hat s_n(m) \in [0, K]$ for every $m \in [0, K]$. -/
theorem hatFactorStep_mem_Icc {K α pd : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K)
    (n : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    hatFactorStep α pd g n m ∈ Set.Icc (0 : ℝ) K := by
  by_cases hn : n = 0
  · simp [hn, hK.le]
  · rw [hatFactorStep_def, dite_eq_right hn]
    have h0 := Finset.le_sup' (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h0
    exact ⟨hm.1.trans h0, (Finset.sup'_le_iff _ _).mpr fun k _ ↦ hatTerm_le hα0 hα1 hpd hg k hm⟩

/-- For a self-map $g$ of $[0, K]$ with nonnegative penalty parameters,
$\tilde s_n(x, m) \in [0, K]$ for every $m \in [0, K]$. -/
theorem tildeFactorStep_mem_Icc {K α pd β areaCap : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (hβ0 : 0 ≤ β) (harea : 0 ≤ areaCap)
    {g : ℝ → ℝ} (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K)
    (n : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    tildeFactorStep K α pd β areaCap g n m ∈ Set.Icc (0 : ℝ) K := by
  by_cases hn : n = 0
  · simp [hn, hK.le]
  · rw [tildeFactorStep_def, dite_eq_right hn]
    have h0 := Finset.le_sup'
      (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m -
        α * K * β * areaCap * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
    simp only [pow_zero, one_mul, Function.iterate_zero_apply, Finset.range_zero,
      Finset.sum_empty, mul_zero, sub_zero] at h0
    exact ⟨hm.1.trans h0,
      (Finset.sup'_le_iff _ _).mpr fun k _ ↦ tildeTerm_le hK hα0 hα1 hpd hβ0 harea hg k hm⟩

/-- Monotonicity of $n \mapsto \hat s_n(m)$ on $[0, K]$. -/
theorem monotone_hatFactorStep {α pd : ℝ} (g : ℝ → ℝ) {m : ℝ} (hm0 : 0 ≤ m) :
    Monotone (fun n : ℕ ↦ hatFactorStep α pd g n m) :=
  monotone_prefixSup (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m) (by simpa using hm0)

/-- Monotonicity of $n \mapsto \tilde s_n(x, m)$ on $[0, K]$. -/
theorem monotone_tildeFactorStep {K α pd β areaCap : ℝ} (g : ℝ → ℝ) {m : ℝ} (hm0 : 0 ≤ m) :
    Monotone (fun n : ℕ ↦ tildeFactorStep K α pd β areaCap g n m) :=
  monotone_prefixSup (fun k ↦ α ^ k * (1 - pd) ^ k * g^[k] m -
    α * K * β * areaCap * ∑ i ∈ Finset.range k, α ^ i * (1 - pd) ^ i) (by simpa using hm0)

/-- Monotone convergence $\hat s_n(m) \to \hat s(m)$ as $n \to \infty$. -/
theorem tendsto_hatFactorStep_atTop {K α pd : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    Filter.Tendsto (fun n : ℕ ↦ hatFactorStep α pd g n m) Filter.atTop
      (nhds (hatFactor α pd g m)) :=
  tendsto_prefixSup_atTop hK.le (by simpa using hm.1) (fun k ↦ hatTerm_le hα0 hα1 hpd hg k hm)

/-- Monotone convergence $\tilde s_n(x, m) \to \tilde s(x, m)$ as $n \to \infty$ (with the
intensity factor $\beta$ included in `tildeFactor`). -/
theorem tendsto_tildeFactorStep_atTop {K α pd β areaCap : ℝ} (hK : 0 < K) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (hβ0 : 0 ≤ β) (harea : 0 ≤ areaCap)
    {g : ℝ → ℝ} (hg : ∀ y ∈ Set.Icc (0 : ℝ) K, g y ∈ Set.Icc (0 : ℝ) K)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    Filter.Tendsto (fun n : ℕ ↦ tildeFactorStep K α pd β areaCap g n m) Filter.atTop
      (nhds (tildeFactor K α pd β areaCap g m)) :=
  tendsto_prefixSup_atTop hK.le (by simpa using hm.1)
    (fun k ↦ tildeTerm_le hK hα0 hα1 hpd hβ0 harea hg k hm)

/-- Concrete discrepancy witness showing `tildeFactor` differs from `tildeFactorPrintedNoBeta`
at $K = 1$, $\lambda = 10$, $p_d = 1/2$, $\alpha = 4/5$, $\beta = 1/100$,
$\mathrm{areaCap} = \pi / 4$, $m = 1/10$, and $g = g^{(1)}$. -/
theorem tildeFactor_ne_printedNoBeta :
    tildeFactor 1 (4 / 5) (1 / 2) (1 / 100) (Real.pi / 4) (logisticGrowth 1 10 1) (1 / 10) ≠
      tildeFactorPrintedNoBeta 1 (4 / 5) (1 / 2) (Real.pi / 4)
        (logisticGrowth 1 10 1) (1 / 10) := by
  set g := logisticGrowth 1 10 1
  have hg_closed : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y hy ↦ logisticGrowth_mem_Icc zero_lt_one 10 1 hy
  have hm : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hexp10 : Real.exp (-10 : ℝ) < 1 / 10 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]
    linarith [Real.add_one_lt_exp (x := 10) (by norm_num)]
  have hg1_gt : (1 / 2 : ℝ) < g (1 / 10) := by
    dsimp [g]; rw [logisticGrowth_of_ne_zero (by norm_num)]
    simp only [Nat.cast_one, mul_one]
    have hcoef : (1 : ℝ) / (1 / 10) - 1 = 9 := by norm_num
    rw [hcoef]
    have hexp_pos : 0 < Real.exp (-10 : ℝ) := Real.exp_pos (-10)
    have hden_pos : 0 < 1 + 9 * Real.exp (-10 : ℝ) := by linarith
    rw [lt_div_iff₀ hden_pos]; linarith
  have hpd_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbdd_true : BddAbove (Set.range fun n : ℕ ↦
      (4 / 5 : ℝ) ^ n * (1 - 1 / 2) ^ n * g^[n] (1 / 10) -
        (4 / 5) * 1 * (1 / 100) * (Real.pi / 4) *
          ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact tildeTerm_le zero_lt_one (by norm_num) (by norm_num) hpd_mem (by norm_num)
      (by linarith) hg_closed n hm
  have htrue_gt : (1 / 10 : ℝ) <
      tildeFactor 1 (4 / 5) (1 / 2) (1 / 100) (Real.pi / 4) g (1 / 10) := by
    rw [tildeFactor_def]
    refine lt_of_lt_of_le ?_ (le_ciSup hbdd_true 1)
    simp only [pow_one, Function.iterate_one, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_one]; linarith
  have hprinted_le :
      tildeFactorPrintedNoBeta 1 (4 / 5) (1 / 2) (Real.pi / 4) g (1 / 10) ≤ 1 / 10 := by
    rw [tildeFactorPrintedNoBeta_def]; refine ciSup_le fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hgn := iterate_mem_Icc hg_closed n hm
      have hpow_le : (4 / 5 : ℝ) ^ n * (1 - 1 / 2) ^ n ≤ 2 / 5 := by
        rw [← mul_pow, show (4 / 5 : ℝ) * (1 - 1 / 2) = 2 / 5 by norm_num]
        simpa using pow_le_pow_of_le_one (a := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
          (Nat.one_le_iff_ne_zero.mpr hn)
      have hsum_ge : (1 : ℝ) ≤ ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i := by
        simpa using Finset.single_le_sum
          (fun i _ ↦ (by positivity : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i))
          (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
      have hmain : (4 / 5 : ℝ) ^ n * (1 - 1 / 2) ^ n * g^[n] (1 / 10) ≤ 2 / 5 := by
        nlinarith [hgn.1, hgn.2]
      have hpen : (3 / 5 : ℝ) < (4 / 5 : ℝ) * 1 * (Real.pi / 4) *
          ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i * (1 - 1 / 2) ^ i := by nlinarith
      linarith
  exact ne_of_gt (lt_of_le_of_lt hprinted_le htrue_gt)

/-- `tildeFactorStep` does not converge to `tildeFactorPrintedNoBeta` at the witness. -/
theorem not_tendsto_tildeFactorStep_printedNoBeta :
    ¬ Filter.Tendsto
        (fun n : ℕ ↦ tildeFactorStep 1 (4 / 5) (1 / 2) (1 / 100) (Real.pi / 4)
          (logisticGrowth 1 10 1) n (1 / 10))
        Filter.atTop
        (nhds (tildeFactorPrintedNoBeta 1 (4 / 5) (1 / 2) (Real.pi / 4)
          (logisticGrowth 1 10 1) (1 / 10))) := by
  intro htend
  have hpd_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm_mem : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htrue := tendsto_tildeFactorStep_atTop (K := 1) (α := 4 / 5) (pd := 1 / 2)
    (β := 1 / 100) (areaCap := Real.pi / 4) (g := logisticGrowth 1 10 1) (m := 1 / 10)
    zero_lt_one (by norm_num) (by norm_num) hpd_mem (by norm_num)
    (by linarith [Real.pi_gt_three])
    (fun _ hy ↦ logisticGrowth_mem_Icc zero_lt_one 10 1 hy) hm_mem
  exact tildeFactor_ne_printedNoBeta (tendsto_nhds_unique htrue htend)

end Papers.arxiv_2309_03752
