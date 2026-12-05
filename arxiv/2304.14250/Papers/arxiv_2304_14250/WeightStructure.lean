module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. H. Saker, A. I. Saied, R. P. Agarwal,
   "Discrete Rubio de Francia extrapolation theorem via factorization of weights and iterated
   algorithms", arXiv:2304.14250 (v1), https://arxiv.org/abs/2304.14250. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2304_14250.Weights

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

/-!
# Structural Properties of Discrete Prefix Muckenhoupt Weights

This file establishes the structural theory of discrete prefix Muckenhoupt weights on `ℕ+` in
standard Lean axioms:

1. **Power contraction and conjugate duality**: $\mathcal{A}_p$ contraction for powers
   $\alpha \in [0, 1]$ (`prefixApChar_rpow_le`, `IsPrefixAp.rpow`, `prefixApNorm_rpow_le`), and
   $w \in \mathcal{A}_p \iff w^{1 - p'} \in \mathcal{A}_{p'}$ with
   $[w^{1 - p'}]_{\mathcal{A}_{p'}} = [w]_{\mathcal{A}_p}^{p' - 1}$ (`isPrefixAp_dual_iff`,
   `prefixApNorm_dual`).
2. **Synthesis, log-convexity, and monotonicity**: $\mathcal{A}_p$ synthesis from $\mathcal{A}_1$
   weights (`IsPrefixA1.isPrefixAp_mul_rpow`, `prefixApNorm_mul_rpow_le`), log-convex
   interpolation (`IsPrefixAp.mul_rpow_one_sub`, `prefixApNorm_mul_rpow_one_sub_le`), exponent
   monotonicity $\mathcal{A}_p \subset \mathcal{A}_q$ ($1 \le p \le q$, `prefixApChar_anti`,
   `IsPrefixAp.mono`, `prefixApNorm_le_of_le`), and strict inequality in interpolation
   (`counterexample_lemma1_2_part2_eq`).
3. **Power weights**: characterization of $k \mapsto k^\lambda$ in $\mathcal{A}_1$
   (`isPrefixA1_powerWeight_iff`) and $\mathcal{A}_p$ (`isPrefixAp_powerWeight_iff`), plus the
   asymptotic constant $\Phi(p, \lambda)$ (`tendsto_powerWeightAsympConst_one_right`).
4. **Inclusion hierarchy and $\mathcal{A}_\infty$**: $\mathcal{A}_1 \subset \mathcal{A}_p
   \subset \mathcal{A}_\infty$, the Hruščev limit $\lim_{p \to \infty} [w]_{\mathcal{A}_p} =
   [w]_{\mathcal{A}_\infty}$ (`tendsto_prefixApNorm_atTop_of_isPrefixAp`), and a counterexample to
   $\mathcal{A}_\infty \subset \bigcup_{p > 1} \mathcal{A}_p$ (`dyadicExpSpikeWeight`,
   `counterexample_theorem3_5_part3`).

## Main declarations

- `prefixApChar_rpow_le`, `IsPrefixAp.rpow`, `prefixApNorm_rpow_le`, `prefixApTerm_dual`,
  `prefixApChar_dual`, `isPrefixAp_dual_iff`, `prefixApNorm_dual`
- `IsPrefixA1.isPrefixAp_mul_rpow`, `prefixApNorm_mul_rpow_le`, `IsPrefixAp.mul_rpow_one_sub`,
  `prefixApNorm_mul_rpow_one_sub_le`, `counterexample_lemma1_2_part2_eq`, `prefixApChar_anti`,
  `IsPrefixAp.mono`, `prefixApNorm_le_of_le`, `IsPrefixA1.isPrefixAp`, `IsPrefixA1.prefixApNorm_le`
- `powerWeight`, `powerWeightAsympConst`, `isPrefixA1_powerWeight_iff`,
  `isPrefixAp_powerWeight_iff`, `tendsto_powerWeightAsympConst_one_right`
- `prefixAInftyChar_le_prefixApChar`, `IsPrefixAp.isPrefixAInfty`,
  `prefixAInftyNorm_le_prefixApNorm`, `tendsto_prefixApNorm_atTop_of_isPrefixAp`,
  `dyadicExpSpikeWeight`, `counterexample_theorem3_5_part3`

## Source correspondence

- Section 1 (`main.tex`, lines 461–472, 562–597): power weights
  (eq. `(1.12)`), Lemma 1.1 `(i)`–`(ii)`, and Lemma 1.2.
- Section 3 (`main.tex`, lines 1547–1560): Theorem 3.5.

## Statement notes

- Lemma 1.2 part 2 (`main.tex`, lines 585–592): equality in
  $[w_1^\alpha w_2^{1-\alpha}]_{\mathcal{A}_p} = [w_1]_{\mathcal{A}_p}^\alpha
  [w_2]_{\mathcal{A}_p}^{1-\alpha}$ fails (`counterexample_lemma1_2_part2_eq`).
- Theorem 3.5 part 3 (`main.tex`, lines 1556–1559): $\mathcal{A}_\infty \subset \bigcup_{p > 1}
  \mathcal{A}_p$ fails for discrete prefix weights (`counterexample_theorem3_5_part3`); the norm
  limit holds for all $w \in \bigcup_{p > 1} \mathcal{A}_p$.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Power contraction and conjugate duality -/

private theorem avg_mul_rpow_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {u v : ℕ+ → ℝ}
    (hu : IsPositiveWeight u) (hv : IsPositiveWeight v) (n : ℕ+) :
    (∑ k ∈ prefixInterval n, (u k) ^ α * (v k) ^ (1 - α)) / (n : ℝ) ≤
      ((∑ k ∈ prefixInterval n, u k) / (n : ℝ)) ^ α *
        ((∑ k ∈ prefixInterval n, v k) / (n : ℝ)) ^ (1 - α) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hrs : (1 / α).HolderConjugate (1 / (1 - α)) :=
    ⟨by simp, one_div_pos.mpr hα₀, one_div_pos.mpr (sub_pos.mpr hα₁)⟩
  have hhold := unweighted_holder_finset (prefixInterval n) hrs
    (f := fun k ↦ (u k) ^ α) (g := fun k ↦ (v k) ^ (1 - α))
    (fun k _ ↦ Real.rpow_nonneg (hu.nonneg k) _) (fun k _ ↦ Real.rpow_nonneg (hv.nonneg k) _)
  have hu_eq : ∀ k ∈ prefixInterval n, ((u k) ^ α) ^ (1 / α) = u k := fun k _ ↦ by
    rw [← Real.rpow_mul (hu.nonneg k), mul_one_div_cancel hα₀.ne', Real.rpow_one]
  have hv_eq : ∀ k ∈ prefixInterval n, ((v k) ^ (1 - α)) ^ (1 / (1 - α)) = v k := fun k _ ↦ by
    rw [← Real.rpow_mul (hv.nonneg k), mul_one_div_cancel (sub_ne_zero.mpr hα₁.ne'), Real.rpow_one]
  rw [Finset.sum_congr rfl hu_eq, Finset.sum_congr rfl hv_eq] at hhold
  simp only [one_div_one_div] at hhold
  rw [Real.div_rpow (hu.sum_prefixInterval_nonneg n) hn_pos.le,
    Real.div_rpow (hv.sum_prefixInterval_nonneg n) hn_pos.le, div_mul_div_comm,
    ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right hhold hn_pos.le

private theorem avg_rpow_le_rpow_avg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {v : ℕ+ → ℝ}
    (hv : IsPositiveWeight v) (n : ℕ+) :
    (∑ k ∈ prefixInterval n, (v k) ^ α) / (n : ℝ) ≤
      ((∑ k ∈ prefixInterval n, v k) / (n : ℝ)) ^ α := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h := avg_mul_rpow_le hα₀ hα₁ hv (isPositiveWeight_const one_pos) n
  simpa [Real.one_rpow, sum_const_prefixInterval, div_self hn_pos.ne'] using h

/-- Prefix $\mathcal{A}_p$ term contraction under raising a positive weight to a power
`α ∈ [0, 1]` for `1 < p`. -/
theorem prefixApTerm_rpow_le {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (n : ℕ+) :
    prefixApTerm p (fun k ↦ (w k) ^ α) n ≤ (prefixApTerm p w n) ^ α := by
  rcases hα₀.eq_or_lt with rfl | hα_pos
  · simp only [Real.rpow_zero, ENNReal.rpow_zero]; exact (prefixApTerm_const hp one_pos n).le
  rcases hα₁.eq_or_lt with rfl | hα_lt
  · simp only [Real.rpow_one, ENNReal.rpow_one]; exact le_rfl
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 := avg_rpow_le_rpow_avg hα_pos hα_lt hw n
  have h2_raw := avg_rpow_le_rpow_avg hα_pos hα_lt (hw.rpow (-(1 / (p - 1)))) n
  have hcongr : ∑ k ∈ prefixInterval n, ((w k) ^ α) ^ (-(1 / (p - 1))) =
      ∑ k ∈ prefixInterval n, ((w k) ^ (-(1 / (p - 1)))) ^ α :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hw.nonneg k), ← Real.rpow_mul (hw.nonneg k), mul_comm]
  rw [← hcongr] at h2_raw
  have havg2_nn : 0 ≤ (∑ k ∈ prefixInterval n, ((w k) ^ α) ^ (-(1 / (p - 1)))) / (n : ℝ) :=
    div_nonneg ((hw.rpow α).rpow _ |>.sum_prefixInterval_nonneg n) hn_pos.le
  have havgw2_nn : 0 ≤ (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ) :=
    div_nonneg ((hw.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have h2 := Real.rpow_le_rpow havg2_nn h2_raw hp1.le
  rw [← Real.rpow_mul havgw2_nn, mul_comm α (p - 1), Real.rpow_mul havgw2_nn] at h2
  have havgw1_nn : 0 ≤ (∑ k ∈ prefixInterval n, w k) / (n : ℝ) :=
    div_nonneg (hw.sum_prefixInterval_nonneg n) hn_pos.le
  have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg havg2_nn _) (Real.rpow_nonneg havgw1_nn _)
  rw [← Real.mul_rpow havgw1_nn (Real.rpow_nonneg havgw2_nn _)] at hmul
  rw [prefixApTerm_def, prefixApTerm_def]
  exact (ENNReal.ofReal_le_ofReal hmul).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg havgw1_nn (Real.rpow_nonneg havgw2_nn (p - 1))) hα₀).symm

/-- Extended $\mathcal{A}_p$ characteristic contraction under raising any positive weight to a
power `α ∈ [0, 1]` for `1 < p`. -/
theorem prefixApChar_rpow_le_of_isPositiveWeight {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    prefixApChar p (fun k ↦ (w k) ^ α) ≤ (prefixApChar p w) ^ α := by
  rw [prefixApChar_of_one_lt hp, prefixApChar_of_one_lt hp]
  exact iSup_le fun n ↦ (prefixApTerm_rpow_le hp hα₀ hα₁ hw n).trans
    (ENNReal.rpow_le_rpow (le_iSup (prefixApTerm p w) n) hα₀)

/-- Extended $\mathcal{A}_p$ characteristic contraction under raising an $\mathcal{A}_p$ weight
to a power `α ∈ [0, 1]` for `1 < p`. -/
theorem prefixApChar_rpow_le {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    prefixApChar p (fun k ↦ (w k) ^ α) ≤ (prefixApChar p w) ^ α :=
  prefixApChar_rpow_le_of_isPositiveWeight hp hα₀ hα₁ hw.isPositiveWeight

/-- Closure of `IsPrefixAp p` under raising to a power `α ∈ [0, 1]` for `1 < p`. -/
theorem IsPrefixAp.rpow {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : IsPrefixAp p (fun k ↦ (w k) ^ α) :=
  isPrefixAp_iff.mpr ⟨hw.isPositiveWeight.rpow α, hp.le,
    (prefixApChar_rpow_le hp hα₀ hα₁ hw).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hα₀ hw.char_lt_top.ne)⟩

/-- Real $\mathcal{A}_p$ norm contraction under raising an $\mathcal{A}_p$ weight to a power
`α ∈ [0, 1]` for `1 < p`. -/
theorem prefixApNorm_rpow_le {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    prefixApNorm p (fun k ↦ (w k) ^ α) ≤ (prefixApNorm p w) ^ α := by
  rw [prefixApNorm_def, prefixApNorm_def, ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg hα₀ hw.char_lt_top.ne).ne
    (prefixApChar_rpow_le hp hα₀ hα₁ hw)

/-- Conjugate-exponent identity for `prefixApTerm` with exponent `1 - p / (p - 1)`. -/
theorem prefixApTerm_dual {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (n : ℕ+) :
    prefixApTerm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) n =
      (prefixApTerm p w n) ^ (p / (p - 1) - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hexp1 : 1 - p / (p - 1) = -(1 / (p - 1)) := by field_simp [hp1.ne']; ring
  have hexp2 : -(1 / (p / (p - 1) - 1)) = -(p - 1) := by field_simp [hp1.ne']; ring
  have hexp3 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hp1.ne']; ring
  rw [prefixApTerm_def, prefixApTerm_def, hexp1, hexp2, hexp3]
  have hcongr : ∑ k ∈ prefixInterval n, ((w k) ^ (-(1 / (p - 1)))) ^ (-(p - 1)) =
      ∑ k ∈ prefixInterval n, w k := Finset.sum_congr rfl fun k _ ↦ by
    rw [← Real.rpow_mul (hw.nonneg k), neg_mul_neg, one_div_mul_cancel hp1.ne', Real.rpow_one]
  rw [hcongr]
  let A : ℝ := (∑ k ∈ prefixInterval n, w k) / (n : ℝ)
  let B : ℝ := (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)
  have hA : 0 ≤ A := div_nonneg (hw.sum_prefixInterval_nonneg n) hn_pos.le
  have hB : 0 ≤ B := div_nonneg ((hw.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have hAB : B * A ^ (1 / (p - 1)) = (A * B ^ (p - 1)) ^ (1 / (p - 1)) := by
    rw [Real.mul_rpow hA (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
      mul_one_div_cancel hp1.ne', Real.rpow_one, mul_comm]
  rw [hAB, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hB _))
    (one_div_pos.mpr hp1).le]

/-- Conjugate-exponent identity for `prefixApTerm` using the exponent `-(1 / (p - 1))`. -/
theorem prefixApTerm_dual' {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (n : ℕ+) :
    prefixApTerm (p / (p - 1)) (fun k ↦ (w k) ^ (-(1 / (p - 1)))) n =
      (prefixApTerm p w n) ^ (p / (p - 1) - 1) := by
  simpa only [show 1 - p / (p - 1) = -(1 / (p - 1)) by field_simp [(sub_pos.mpr hp).ne']; ring]
    using prefixApTerm_dual hp hw n

/-- Conjugate-exponent identity for `prefixApChar` with exponent `1 - p / (p - 1)`. -/
theorem prefixApChar_dual {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    prefixApChar (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) =
      (prefixApChar p w) ^ (p / (p - 1) - 1) := by
  have hp' : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  rw [prefixApChar_of_one_lt hp', prefixApChar_of_one_lt hp,
    ENNReal.iSup_rpow_of_pos (sub_pos.mpr hp')]
  exact iSup_congr fun n ↦ prefixApTerm_dual hp hw n

/-- Conjugate-exponent identity for `prefixApChar` using the exponent `-(1 / (p - 1))`. -/
theorem prefixApChar_dual' {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    prefixApChar (p / (p - 1)) (fun k ↦ (w k) ^ (-(1 / (p - 1)))) =
      (prefixApChar p w) ^ (p / (p - 1) - 1) := by
  simpa only [show 1 - p / (p - 1) = -(1 / (p - 1)) by field_simp [(sub_pos.mpr hp).ne']; ring]
    using prefixApChar_dual hp hw

/-- Conjugate-exponent duality for `IsPrefixAp`: `w ∈ A_p` iff `w^(1 - p') ∈ A_{p'}`. -/
theorem isPrefixAp_dual_iff {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    IsPrefixAp p w ↔ IsPrefixAp (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) := by
  have hp' : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hr_pos : 0 < p / (p - 1) - 1 := sub_pos.mpr hp'
  rw [isPrefixAp_iff, isPrefixAp_iff, prefixApChar_dual hp hw]
  simp only [hw, hw.rpow _, hp.le, hp'.le, true_and]
  refine ⟨fun h ↦ ENNReal.rpow_lt_top_of_nonneg hr_pos.le h.ne, fun h ↦ ?_⟩
  have h' := ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hr_pos).le h.ne
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at h'

/-- Conjugate-exponent duality for `IsPrefixAp` using the exponent `-(1 / (p - 1))`. -/
theorem isPrefixAp_dual_iff' {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    IsPrefixAp p w ↔ IsPrefixAp (p / (p - 1)) (fun k ↦ (w k) ^ (-(1 / (p - 1)))) := by
  simpa only [show 1 - p / (p - 1) = -(1 / (p - 1)) by field_simp [(sub_pos.mpr hp).ne']; ring]
    using isPrefixAp_dual_iff hp hw

/-- Conjugate-exponent identity for `prefixApNorm` with exponent `1 - p / (p - 1)`. -/
theorem prefixApNorm_dual {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    prefixApNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) =
      (prefixApNorm p w) ^ (p / (p - 1) - 1) := by
  rw [prefixApNorm_def, prefixApNorm_def, prefixApChar_dual hp hw.isPositiveWeight,
    ENNReal.toReal_rpow]

/-- Conjugate-exponent identity for `prefixApNorm` using the exponent `-(1 / (p - 1))`. -/
theorem prefixApNorm_dual' {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    prefixApNorm (p / (p - 1)) (fun k ↦ (w k) ^ (-(1 / (p - 1)))) =
      (prefixApNorm p w) ^ (p / (p - 1) - 1) := by
  simpa only [show 1 - p / (p - 1) = -(1 / (p - 1)) by field_simp [(sub_pos.mpr hp).ne']; ring]
    using prefixApNorm_dual hp hw

/-! ### Section 2: Synthesis, log-convexity, monotonicity, and counterexample to equality -/

private theorem rpow_neg_le_of_div_le {a c x r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r)
    (hx : a / c ≤ x) : x ^ (-r) ≤ c ^ r * a ^ (-r) := by
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos ha hc) hx (neg_nonpos.mpr hr)
  rw [Real.div_rpow ha.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_neg, mul_comm] at hpow
  exact hpow

private theorem isPrefixA1_mul_rpow_aux {p : ℝ} (hp : 1 < p) {w₁ w₂ : ℕ+ → ℝ}
    (hw₁ : IsPrefixA1 w₁) (hw₂ : IsPrefixA1 w₂) :
    IsPrefixAp p (fun k ↦ w₁ k * (w₂ k) ^ (1 - p)) ∧
      prefixApNorm p (fun k ↦ w₁ k * (w₂ k) ^ (1 - p)) ≤
        prefixA1Norm w₁ * (prefixA1Norm w₂) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_pos : IsPositiveWeight (fun k ↦ w₁ k * (w₂ k) ^ (1 - p)) :=
    hw₁.isPositiveWeight.mul (hw₂.isPositiveWeight.rpow _)
  have hC₁ : 0 < prefixA1Norm w₁ := lt_of_lt_of_le zero_lt_one hw₁.one_le_norm
  have hC₂ : 0 < prefixA1Norm w₂ := lt_of_lt_of_le zero_lt_one hw₂.one_le_norm
  refine prefixApNorm_le_of_forall_le hp hw_pos
    (mul_nonneg hC₁.le (Real.rpow_nonneg hC₂.le _)) fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  let A₁ : ℝ := (∑ j ∈ prefixInterval n, w₁ j) / (n : ℝ)
  let A₂ : ℝ := (∑ j ∈ prefixInterval n, w₂ j) / (n : ℝ)
  have hA₁_pos : 0 < A₁ := div_pos (hw₁.isPositiveWeight.sum_prefixInterval_pos n) hn_pos
  have hA₂_pos : 0 < A₂ := div_pos (hw₂.isPositiveWeight.sum_prefixInterval_pos n) hn_pos
  have hle₁ : ∑ k ∈ prefixInterval n, w₁ k * (w₂ k) ^ (1 - p) ≤
      ((prefixA1Norm w₂) ^ (p - 1) * A₂ ^ (1 - p)) * ∑ k ∈ prefixInterval n, w₁ k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hpt := rpow_neg_le_of_div_le hA₂_pos hC₂ hp1.le
      ((div_le_iff₀' hC₂).mpr (hw₂.avg_le_norm_mul (mem_prefixInterval.mp hk)))
    rw [neg_sub] at hpt; rw [mul_comm (w₁ k)]
    exact mul_le_mul_of_nonneg_right hpt (hw₁.isPositiveWeight.nonneg k)
  have hsum₁ : (∑ k ∈ prefixInterval n, w₁ k * (w₂ k) ^ (1 - p)) / (n : ℝ) ≤
      (prefixA1Norm w₂) ^ (p - 1) * A₂ ^ (1 - p) * A₁ :=
    (div_le_div_of_nonneg_right hle₁ hn_pos.le).trans_eq (by simp [A₁, mul_div_assoc])
  have hcongr₂ : ∑ k ∈ prefixInterval n, (w₁ k * (w₂ k) ^ (1 - p)) ^ (-(1 / (p - 1))) =
      ∑ k ∈ prefixInterval n, (w₁ k) ^ (-(1 / (p - 1))) * w₂ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.mul_rpow (hw₁.isPositiveWeight.nonneg k) (Real.rpow_nonneg
        (hw₂.isPositiveWeight.nonneg k) _), ← Real.rpow_mul (hw₂.isPositiveWeight.nonneg k),
        show (1 - p) * -(1 / (p - 1)) = 1 by field_simp [hp1.ne']; ring, Real.rpow_one]
  have hle₂ : ∑ k ∈ prefixInterval n, (w₁ k) ^ (-(1 / (p - 1))) * w₂ k ≤
      ((prefixA1Norm w₁) ^ (1 / (p - 1)) * A₁ ^ (-(1 / (p - 1)))) *
        ∑ k ∈ prefixInterval n, w₂ k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (rpow_neg_le_of_div_le hA₁_pos hC₁ (one_div_pos.mpr hp1).le
        ((div_le_iff₀' hC₁).mpr (hw₁.avg_le_norm_mul (mem_prefixInterval.mp hk))))
      (hw₂.isPositiveWeight.nonneg k)
  have havg₂_raw : (∑ k ∈ prefixInterval n, (w₁ k * (w₂ k) ^ (1 - p)) ^ (-(1 / (p - 1)))) /
      (n : ℝ) ≤ (prefixA1Norm w₁) ^ (1 / (p - 1)) * A₁ ^ (-(1 / (p - 1))) * A₂ :=
    hcongr₂ ▸ (div_le_div_of_nonneg_right hle₂ hn_pos.le).trans_eq (by simp [A₂, mul_div_assoc])
  have havg₂_nn : 0 ≤ (∑ k ∈ prefixInterval n,
      (w₁ k * (w₂ k) ^ (1 - p)) ^ (-(1 / (p - 1)))) / (n : ℝ) :=
    div_nonneg ((hw_pos.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have hsum₂ : ((∑ k ∈ prefixInterval n, (w₁ k * (w₂ k) ^ (1 - p)) ^ (-(1 / (p - 1)))) /
      (n : ℝ)) ^ (p - 1) ≤ prefixA1Norm w₁ * A₁ ^ (-1 : ℝ) * A₂ ^ (p - 1) := by
    have hr := Real.rpow_le_rpow havg₂_nn havg₂_raw hp1.le
    rwa [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hA₁_pos.le _))
        hA₂_pos.le, Real.mul_rpow (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hA₁_pos.le _),
      ← Real.rpow_mul hC₁.le, one_div_mul_cancel hp1.ne', Real.rpow_one,
      ← Real.rpow_mul hA₁_pos.le,
      show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne']] at hr
  have hmul := mul_le_mul hsum₁ hsum₂ (Real.rpow_nonneg havg₂_nn _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC₂.le _) (Real.rpow_nonneg hA₂_pos.le _))
      hA₁_pos.le)
  have hA₁c : A₁ * A₁ ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hA₁_pos.ne']
  have hA₂c : A₂ ^ (1 - p) * A₂ ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hA₂_pos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  exact hmul.trans_eq (by
    calc
      ((prefixA1Norm w₂) ^ (p - 1) * A₂ ^ (1 - p) * A₁) *
          (prefixA1Norm w₁ * A₁ ^ (-1 : ℝ) * A₂ ^ (p - 1))
          = prefixA1Norm w₁ * (prefixA1Norm w₂) ^ (p - 1) * (A₁ * A₁ ^ (-1 : ℝ)) *
              (A₂ ^ (1 - p) * A₂ ^ (p - 1)) := by ring
      _ = prefixA1Norm w₁ * (prefixA1Norm w₂) ^ (p - 1) := by rw [hA₁c, hA₂c, mul_one, mul_one])

/-- Synthesis of an $\mathcal{A}_p$ weight `w₁ * w₂ ^ (1 - p)` from two $\mathcal{A}_1$ weights
for `1 < p`. -/
theorem IsPrefixA1.isPrefixAp_mul_rpow {p : ℝ} (hp : 1 < p) {w₁ w₂ : ℕ+ → ℝ}
    (hw₁ : IsPrefixA1 w₁) (hw₂ : IsPrefixA1 w₂) :
    IsPrefixAp p (fun k ↦ w₁ k * (w₂ k) ^ (1 - p)) :=
  (isPrefixA1_mul_rpow_aux hp hw₁ hw₂).1

/-- Norm bound `[w₁ * w₂ ^ (1 - p)]_{A_p} ≤ [w₁]_{A_1} * [w₂]_{A_1} ^ (p - 1)` for
$\mathcal{A}_1$ weights `w₁, w₂` and `1 < p`. -/
theorem prefixApNorm_mul_rpow_le {p : ℝ} (hp : 1 < p) {w₁ w₂ : ℕ+ → ℝ} (hw₁ : IsPrefixA1 w₁)
    (hw₂ : IsPrefixA1 w₂) :
    prefixApNorm p (fun k ↦ w₁ k * (w₂ k) ^ (1 - p)) ≤
      prefixA1Norm w₁ * (prefixA1Norm w₂) ^ (p - 1) :=
  (isPrefixA1_mul_rpow_aux hp hw₁ hw₂).2

private theorem isPrefixAp_mul_rpow_one_sub_aux {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {w₁ w₂ : ℕ+ → ℝ} (hw₁ : IsPrefixAp p w₁) (hw₂ : IsPrefixAp p w₂) :
    IsPrefixAp p (fun k ↦ (w₁ k) ^ α * (w₂ k) ^ (1 - α)) ∧
      prefixApNorm p (fun k ↦ (w₁ k) ^ α * (w₂ k) ^ (1 - α)) ≤
        (prefixApNorm p w₁) ^ α * (prefixApNorm p w₂) ^ (1 - α) := by
  rcases hα₀.eq_or_lt with rfl | hα_pos
  · simpa only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one] using ⟨hw₂, le_rfl⟩
  rcases hα₁.eq_or_lt with rfl | hα_lt
  · simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using ⟨hw₁, le_rfl⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_pos : IsPositiveWeight (fun k ↦ (w₁ k) ^ α * (w₂ k) ^ (1 - α)) :=
    (hw₁.isPositiveWeight.rpow α).mul (hw₂.isPositiveWeight.rpow (1 - α))
  have hC₁ : 0 ≤ prefixApNorm p w₁ := zero_le_one.trans hw₁.one_le_norm
  have hC₂ : 0 ≤ prefixApNorm p w₂ := zero_le_one.trans hw₂.one_le_norm
  refine prefixApNorm_le_of_forall_le hp hw_pos
    (mul_nonneg (Real.rpow_nonneg hC₁ _) (Real.rpow_nonneg hC₂ _)) fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  let A₁ := (∑ k ∈ prefixInterval n, w₁ k) / (n : ℝ)
  let A₂ := (∑ k ∈ prefixInterval n, w₂ k) / (n : ℝ)
  let B₁ := (∑ k ∈ prefixInterval n, (w₁ k) ^ (-(1 / (p - 1)))) / (n : ℝ)
  let B₂ := (∑ k ∈ prefixInterval n, (w₂ k) ^ (-(1 / (p - 1)))) / (n : ℝ)
  have hA₁ : 0 ≤ A₁ := div_nonneg (hw₁.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le
  have hA₂ : 0 ≤ A₂ := div_nonneg (hw₂.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le
  have hB₁ : 0 ≤ B₁ :=
    div_nonneg ((hw₁.isPositiveWeight.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have hB₂ : 0 ≤ B₂ :=
    div_nonneg ((hw₂.isPositiveWeight.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have h1 := avg_mul_rpow_le hα_pos hα_lt hw₁.isPositiveWeight hw₂.isPositiveWeight n
  have h2_raw := avg_mul_rpow_le hα_pos hα_lt
    (hw₁.isPositiveWeight.rpow (-(1 / (p - 1))))
    (hw₂.isPositiveWeight.rpow (-(1 / (p - 1)))) n
  have hcongr : ∑ k ∈ prefixInterval n,
      ((w₁ k) ^ α * (w₂ k) ^ (1 - α)) ^ (-(1 / (p - 1))) =
      ∑ k ∈ prefixInterval n,
        ((w₁ k) ^ (-(1 / (p - 1)))) ^ α * ((w₂ k) ^ (-(1 / (p - 1)))) ^ (1 - α) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hw₁.isPositiveWeight.nonneg k) _)
          (Real.rpow_nonneg (hw₂.isPositiveWeight.nonneg k) _),
        ← Real.rpow_mul (hw₁.isPositiveWeight.nonneg k),
        ← Real.rpow_mul (hw₁.isPositiveWeight.nonneg k),
        ← Real.rpow_mul (hw₂.isPositiveWeight.nonneg k),
        ← Real.rpow_mul (hw₂.isPositiveWeight.nonneg k), mul_comm α, mul_comm (1 - α)]
  rw [← hcongr] at h2_raw
  have h2_nn : 0 ≤ (∑ k ∈ prefixInterval n,
      ((w₁ k) ^ α * (w₂ k) ^ (1 - α)) ^ (-(1 / (p - 1)))) / (n : ℝ) :=
    div_nonneg ((hw_pos.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have h2 := Real.rpow_le_rpow h2_nn h2_raw hp1.le
  change _ ≤ (B₁ ^ α * B₂ ^ (1 - α)) ^ (p - 1) at h2
  rw [Real.mul_rpow (Real.rpow_nonneg hB₁ _) (Real.rpow_nonneg hB₂ _),
    ← Real.rpow_mul hB₁, mul_comm α (p - 1), Real.rpow_mul hB₁,
    ← Real.rpow_mul hB₂, mul_comm (1 - α) (p - 1), Real.rpow_mul hB₂] at h2
  have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg h2_nn _)
    (mul_nonneg (Real.rpow_nonneg hA₁ _) (Real.rpow_nonneg hA₂ _))
  have hregroup : (A₁ ^ α * A₂ ^ (1 - α)) * ((B₁ ^ (p - 1)) ^ α * (B₂ ^ (p - 1)) ^ (1 - α)) =
      (A₁ * B₁ ^ (p - 1)) ^ α * (A₂ * B₂ ^ (p - 1)) ^ (1 - α) := by
    rw [Real.mul_rpow hA₁ (Real.rpow_nonneg hB₁ _), Real.mul_rpow hA₂ (Real.rpow_nonneg hB₂ _)]
    ring
  exact (hmul.trans_eq hregroup).trans (mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg hA₁ (Real.rpow_nonneg hB₁ _)) (hw₁.pairing_le_norm hp n) hα₀)
    (Real.rpow_le_rpow (mul_nonneg hA₂ (Real.rpow_nonneg hB₂ _)) (hw₂.pairing_le_norm hp n)
      (sub_nonneg.mpr hα₁))
    (Real.rpow_nonneg (mul_nonneg hA₂ (Real.rpow_nonneg hB₂ _)) _) (Real.rpow_nonneg hC₁ _))

/-- Log-convex interpolation closure in `IsPrefixAp p` for `1 < p` and `0 ≤ α ≤ 1`. -/
theorem IsPrefixAp.mul_rpow_one_sub {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w₁ w₂ : ℕ+ → ℝ} (hw₁ : IsPrefixAp p w₁) (hw₂ : IsPrefixAp p w₂) :
    IsPrefixAp p (fun k ↦ (w₁ k) ^ α * (w₂ k) ^ (1 - α)) :=
  (isPrefixAp_mul_rpow_one_sub_aux hp hα₀ hα₁ hw₁ hw₂).1

/-- Log-convex interpolation inequality for `prefixApNorm p` (`0 ≤ α ≤ 1`, `1 < p`). -/
theorem prefixApNorm_mul_rpow_one_sub_le {p : ℝ} (hp : 1 < p) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {w₁ w₂ : ℕ+ → ℝ} (hw₁ : IsPrefixAp p w₁) (hw₂ : IsPrefixAp p w₂) :
    prefixApNorm p (fun k ↦ (w₁ k) ^ α * (w₂ k) ^ (1 - α)) ≤
      (prefixApNorm p w₁) ^ α * (prefixApNorm p w₂) ^ (1 - α) :=
  (isPrefixAp_mul_rpow_one_sub_aux hp hα₀ hα₁ hw₁ hw₂).2

/-- First counterexample weight `w₁(1) = 4` and `w₁(k) = 1` (`k ≥ 2`) for log-convexity
equality. -/
def erratumWeightOne (k : ℕ+) : ℝ := if k = 1 then 4 else 1

/-- Definitional unfolding of `erratumWeightOne`. -/
theorem erratumWeightOne_def (k : ℕ+) : erratumWeightOne k = if k = 1 then 4 else 1 := rfl

/-- Evaluation lemma for `erratumWeightOne`. -/
@[simp]
theorem erratumWeightOne_apply (k : ℕ+) : erratumWeightOne k = if k = 1 then 4 else 1 := rfl

/-- Second counterexample weight `w₂(1) = 1/4` and `w₂(k) = 1` (`k ≥ 2`) for log-convexity
equality. -/
noncomputable def erratumWeightTwo (k : ℕ+) : ℝ := if k = 1 then 1 / 4 else 1

/-- Definitional unfolding of `erratumWeightTwo`. -/
theorem erratumWeightTwo_def (k : ℕ+) : erratumWeightTwo k = if k = 1 then 1 / 4 else 1 := rfl

/-- Evaluation lemma for `erratumWeightTwo`. -/
@[simp]
theorem erratumWeightTwo_apply (k : ℕ+) : erratumWeightTwo k = if k = 1 then 1 / 4 else 1 := rfl

/-- Strict positivity of `erratumWeightOne`. -/
theorem isPositiveWeight_erratumWeightOne : IsPositiveWeight erratumWeightOne := fun k ↦ by
  rw [erratumWeightOne_apply]; split_ifs <;> norm_num

/-- Strict positivity of `erratumWeightTwo`. -/
theorem isPositiveWeight_erratumWeightTwo : IsPositiveWeight erratumWeightTwo := fun k ↦ by
  rw [erratumWeightTwo_apply]; split_ifs <;> norm_num

private theorem isPrefixAp_two_of_le {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hw₁ : ∀ k, w k ≤ C₁) (hw₂ : ∀ k, (w k) ^ (-1 : ℝ) ≤ C₂) :
    IsPrefixAp 2 w := by
  refine (prefixApNorm_le_of_forall_le (by norm_num : (1 : ℝ) < 2) hw
    (mul_nonneg hC₁ hC₂) fun n ↦ ?_).1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (∑ k ∈ prefixInterval n, w k) / (n : ℝ) ≤ C₁ := (div_le_iff₀ hn_pos).mpr
    ((Finset.sum_le_sum fun k _ ↦ hw₁ k).trans_eq (by rw [sum_const_prefixInterval, mul_comm]))
  have h2 : ((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / ((2 : ℝ) - 1)))) / (n : ℝ)) ^
      ((2 : ℝ) - 1) ≤ C₂ := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one, div_le_iff₀ hn_pos]
    exact (Finset.sum_le_sum fun k _ ↦ hw₂ k).trans_eq
      (by rw [sum_const_prefixInterval, mul_comm])
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (div_nonneg
    ((hw.rpow _).sum_prefixInterval_nonneg n) hn_pos.le) _) hC₁

/-- `erratumWeightOne` belongs to `IsPrefixAp 2`. -/
theorem isPrefixAp_erratumWeightOne : IsPrefixAp 2 erratumWeightOne :=
  isPrefixAp_two_of_le isPositiveWeight_erratumWeightOne (C₁ := 4) (C₂ := 1) (by norm_num)
    zero_le_one (fun k ↦ by rw [erratumWeightOne_apply]; split_ifs <;> norm_num)
    (fun k ↦ by rw [erratumWeightOne_apply]; split_ifs <;> norm_num)

/-- `erratumWeightTwo` belongs to `IsPrefixAp 2`. -/
theorem isPrefixAp_erratumWeightTwo : IsPrefixAp 2 erratumWeightTwo :=
  isPrefixAp_two_of_le isPositiveWeight_erratumWeightTwo (C₁ := 1) (C₂ := 4) zero_le_one
    (by norm_num) (fun k ↦ by rw [erratumWeightTwo_apply]; split_ifs <;> norm_num)
    (fun k ↦ by rw [erratumWeightTwo_apply]; split_ifs <;> norm_num)

private theorem prefixInterval_two : prefixInterval 2 = {1, 2} := by
  rw [prefixInterval_def]; decide

/-- Strict inequality in the log-convex interpolation bound at `p = 2`, `α = 1/2` on
`erratumWeightOne` and `erratumWeightTwo`. -/
theorem counterexample_lemma1_2_part2_lt :
    prefixApNorm 2 (fun k ↦
      (erratumWeightOne k) ^ (1 / 2 : ℝ) * (erratumWeightTwo k) ^ (1 - (1 / 2 : ℝ))) <
      (prefixApNorm 2 erratumWeightOne) ^ (1 / 2 : ℝ) *
        (prefixApNorm 2 erratumWeightTwo) ^ (1 - (1 / 2 : ℝ)) := by
  have hprod : (fun k ↦ (erratumWeightOne k) ^ (1 / 2 : ℝ) *
      (erratumWeightTwo k) ^ (1 - (1 / 2 : ℝ))) = fun _ ↦ 1 := by
    ext k; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, erratumWeightOne_apply,
      erratumWeightTwo_apply]; split_ifs <;> norm_num
  have hge₁ : (25 / 16 : ℝ) ≤ prefixApNorm 2 erratumWeightOne := by
    have hp := isPrefixAp_erratumWeightOne.pairing_le_norm (by norm_num : (1 : ℝ) < 2) 2
    rw [prefixInterval_two, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hp
    norm_num at hp; exact hp
  have hge₂ : (25 / 16 : ℝ) ≤ prefixApNorm 2 erratumWeightTwo := by
    have hp := isPrefixAp_erratumWeightTwo.pairing_le_norm (by norm_num : (1 : ℝ) < 2) 2
    rw [prefixInterval_two, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hp
    norm_num at hp; exact hp
  rw [hprod, prefixApNorm_const (by norm_num : (1 : ℝ) ≤ 2) one_pos,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hr₁ := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 25 / 16) hge₁
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hr₂ := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 25 / 16) hge₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hpow : ((25 / 16 : ℝ) ^ (1 / 2 : ℝ)) * ((25 / 16 : ℝ) ^ (1 / 2 : ℝ)) = 25 / 16 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  linarith [hpow ▸ mul_le_mul hr₁ hr₂ (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (zero_le_one.trans isPrefixAp_erratumWeightOne.one_le_norm) _)]

/-- Concrete counterexample refuting equality in the log-convex interpolation property for
`IsPrefixAp` weights. -/
theorem counterexample_lemma1_2_part2_eq :
    IsPrefixAp 2 erratumWeightOne ∧ IsPrefixAp 2 erratumWeightTwo ∧
      prefixApNorm 2 (fun k ↦
        (erratumWeightOne k) ^ (1 / 2 : ℝ) * (erratumWeightTwo k) ^ (1 - (1 / 2 : ℝ))) ≠
        (prefixApNorm 2 erratumWeightOne) ^ (1 / 2 : ℝ) *
          (prefixApNorm 2 erratumWeightTwo) ^ (1 - (1 / 2 : ℝ)) :=
  ⟨isPrefixAp_erratumWeightOne, isPrefixAp_erratumWeightTwo, counterexample_lemma1_2_part2_lt.ne⟩

/-- Antitonicity of `prefixApChar p w` in the exponent `p` for `1 ≤ p ≤ q`. -/
theorem prefixApChar_anti {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {p q : ℝ} (hp : 1 ≤ p)
    (hpq : p ≤ q) : prefixApChar q w ≤ prefixApChar p w := by
  rcases hpq.eq_or_lt with rfl | hpq_lt; · exact le_rfl
  rcases hp.eq_or_lt with rfl | hp_lt
  · rw [prefixApChar_one]
    by_cases htop : prefixA1Char w = ⊤; · rw [htop]; exact le_top
    have hw1 : IsPrefixA1 w := isPrefixA1_iff.mpr ⟨hw, lt_top_iff_ne_top.mpr htop⟩
    have hC₁ : 0 < prefixA1Norm w := lt_of_lt_of_le zero_lt_one hw1.one_le_norm
    rw [← hw1.ofReal_norm, prefixApChar_of_one_lt hpq_lt, iSup_le_iff]
    intro n; rw [prefixApTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hq1 : 0 < q - 1 := sub_pos.mpr hpq_lt
    let A : ℝ := (∑ j ∈ prefixInterval n, w j) / (n : ℝ)
    have hA_pos : 0 < A := div_pos (hw.sum_prefixInterval_pos n) hn_pos
    have hsum : ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (q - 1))) ≤
        ((prefixA1Norm w) ^ (1 / (q - 1)) * A ^ (-(1 / (q - 1)))) * (n : ℝ) :=
      (Finset.sum_le_sum fun k hk ↦ rpow_neg_le_of_div_le hA_pos hC₁
        (one_div_pos.mpr hq1).le ((div_le_iff₀' hC₁).mpr
          (hw1.avg_le_norm_mul (mem_prefixInterval.mp hk)))).trans_eq
        (by rw [sum_const_prefixInterval, mul_comm])
    have havg_nn : 0 ≤ (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (q - 1)))) / (n : ℝ) :=
      div_nonneg ((hw.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
    have hpow := Real.rpow_le_rpow havg_nn ((div_le_iff₀ hn_pos).mpr hsum) hq1.le
    rw [Real.mul_rpow (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hA_pos.le _),
      ← Real.rpow_mul hC₁.le, one_div_mul_cancel hq1.ne', Real.rpow_one,
      ← Real.rpow_mul hA_pos.le,
      show -(1 / (q - 1)) * (q - 1) = -1 by field_simp [hq1.ne'], Real.rpow_neg_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hA_pos.le).trans_eq
      (by rw [mul_comm (prefixA1Norm w), ← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul])
  · have hq_lt : 1 < q := hp_lt.trans hpq_lt
    rw [prefixApChar_of_one_lt hq_lt, prefixApChar_of_one_lt hp_lt]
    refine iSup_le fun n ↦ (?_ : prefixApTerm q w n ≤ prefixApTerm p w n).trans
      (le_iSup (prefixApTerm p w) n)
    rw [prefixApTerm_def, prefixApTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
    have hp1 : 0 < p - 1 := sub_pos.mpr hp_lt
    have hq1 : 0 < q - 1 := sub_pos.mpr hq_lt
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    let α : ℝ := (p - 1) / (q - 1)
    have hraw := avg_rpow_le_rpow_avg (div_pos hp1 hq1) ((div_lt_one hq1).mpr (by linarith))
      (hw.rpow (-(1 / (p - 1)))) n
    have hcongr : ∑ k ∈ prefixInterval n, ((w k) ^ (-(1 / (p - 1)))) ^ α =
        ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (q - 1))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_mul (hw.nonneg k)]; congr 1; dsimp [α]; field_simp [hp1.ne', hq1.ne']
    have hBq_nn : 0 ≤ (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (q - 1)))) / (n : ℝ) :=
      div_nonneg ((hw.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
    have hBp_nn : 0 ≤ (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ) :=
      div_nonneg ((hw.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
    have hpow := Real.rpow_le_rpow hBq_nn (hcongr ▸ hraw) hq1.le
    rw [← Real.rpow_mul hBp_nn,
      show α * (q - 1) = p - 1 by dsimp [α]; field_simp [hq1.ne']] at hpow
    exact mul_le_mul_of_nonneg_left hpow (div_nonneg (hw.sum_prefixInterval_nonneg n) hn_pos.le)

/-- Monotonicity of `IsPrefixAp` in the exponent: `IsPrefixAp p w → p ≤ q → IsPrefixAp q w`. -/
theorem IsPrefixAp.mono {p q : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hpq : p ≤ q) :
    IsPrefixAp q w :=
  isPrefixAp_iff.mpr ⟨hw.isPositiveWeight, hw.one_le.trans hpq,
    (prefixApChar_anti hw.isPositiveWeight hw.one_le hpq).trans_lt hw.char_lt_top⟩

/-- Antitonicity of `prefixApNorm` in the exponent `p ≤ q` when `IsPrefixAp p w`. -/
theorem prefixApNorm_le_of_le {p q : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hpq : p ≤ q) :
    prefixApNorm q w ≤ prefixApNorm p w := by
  rw [prefixApNorm_def, prefixApNorm_def]
  exact ENNReal.toReal_mono hw.char_lt_top.ne
    (prefixApChar_anti hw.isPositiveWeight hw.one_le hpq)

/-- Every `IsPrefixA1` weight belongs to `IsPrefixAp p` for all `1 ≤ p`. -/
theorem IsPrefixA1.isPrefixAp {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) {p : ℝ} (hp : 1 ≤ p) :
    IsPrefixAp p w :=
  (isPrefixAp_one_iff.mpr hw).mono hp

/-- Every `IsPrefixA1` weight satisfies `prefixApNorm p w ≤ prefixA1Norm w` for all `1 ≤ p`. -/
theorem IsPrefixA1.prefixApNorm_le {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) {p : ℝ} (hp : 1 ≤ p) :
    prefixApNorm p w ≤ prefixA1Norm w := by
  simpa only [prefixApNorm_one] using prefixApNorm_le_of_le (isPrefixAp_one_iff.mpr hw) hp

/-! ### Section 3: Power weights on `ℕ+` -/

/-- The discrete power weight `k ↦ (k : ℝ) ^ lam` on `ℕ+`. -/
noncomputable def powerWeight (lam : ℝ) (n : ℕ+) : ℝ := (n : ℝ) ^ lam

/-- Definitional unfolding of `powerWeight`. -/
theorem powerWeight_def (lam : ℝ) (n : ℕ+) : powerWeight lam n = (n : ℝ) ^ lam := rfl

/-- Evaluation lemma for `powerWeight`. -/
@[simp]
theorem powerWeight_apply (lam : ℝ) (n : ℕ+) : powerWeight lam n = (n : ℝ) ^ lam := rfl

/-- Every `powerWeight lam` is strictly positive on `ℕ+`. -/
theorem isPositiveWeight_powerWeight (lam : ℝ) : IsPositiveWeight (powerWeight lam) :=
  fun n ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) lam

/-- Asymptotic $\mathcal{A}_p$ constant $\Phi(p, \lambda) = \frac{1}{1+\lambda}
\left(\frac{p-1}{p-\lambda-1}\right)^{p-1}$ for power weights `k ^ lam`. -/
noncomputable def powerWeightAsympConst (p lam : ℝ) : ℝ :=
  (1 / (1 + lam)) * ((p - 1) / (p - lam - 1)) ^ (p - 1)

/-- Definitional unfolding of `powerWeightAsympConst`. -/
theorem powerWeightAsympConst_def (p lam : ℝ) :
    powerWeightAsympConst p lam = (1 / (1 + lam)) * ((p - 1) / (p - lam - 1)) ^ (p - 1) := rfl

/-- Positivity of `powerWeightAsympConst p lam` for `1 < p` and `-1 < lam < p - 1`. -/
theorem powerWeightAsympConst_pos {p lam : ℝ} (hp : 1 < p) (hlam0 : -1 < lam)
    (hlam1 : lam < p - 1) : 0 < powerWeightAsympConst p lam := by
  rw [powerWeightAsympConst_def]
  exact mul_pos (one_div_pos.mpr (by linarith))
    (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hp) (by linarith)) _)

/-- Right-hand limit of `powerWeightAsympConst p lam` as `p → 1⁺` when `-1 < lam < 0`. -/
theorem tendsto_powerWeightAsympConst_one_right {lam : ℝ} (hlam0 : -1 < lam)
    (hlam1 : lam < 0) :
    Filter.Tendsto (fun p ↦ powerWeightAsympConst p lam)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 / (1 + lam))) := by
  have h1lam : 1 + lam ≠ 0 := by linarith
  have heq : ∀ᶠ p in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      Real.exp ((p - 1) * Real.log (p - 1) - (p - 1) * Real.log (p - lam - 1)) =
      (1 + lam) * powerWeightAsympConst p lam := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : 1 < p)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hden : 0 < p - lam - 1 := by linarith
    rw [powerWeightAsympConst_def, ← mul_assoc, mul_one_div_cancel h1lam, one_mul,
      Real.rpow_def_of_pos (div_pos hp1 hden), Real.log_div hp1.ne' hden.ne',
      mul_comm _ (p - 1), mul_sub]
  have hsub : Filter.Tendsto (fun p : ℝ ↦ p - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
    (((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds).trans_eq (by simp)
  have h1 : Filter.Tendsto (fun p : ℝ ↦ (p - 1) * Real.log (p - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
    (zero_mul (Real.log 0)) ▸ (Real.continuous_mul_log.tendsto 0).comp hsub
  have hlog : Filter.Tendsto (fun p : ℝ ↦ Real.log (p - lam - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log (-lam))) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ Real.log (p - lam - 1)) 1 :=
      (Real.continuousAt_log (by linarith : (1 : ℝ) - lam - 1 ≠ 0)).comp
        (f := fun p : ℝ ↦ p - lam - 1) (by fun_prop)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun p : ℝ ↦ (p - 1) * Real.log (p - lam - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by simpa using hsub.mul hlog
  have ht : Filter.Tendsto (fun p ↦ (1 + lam) * powerWeightAsympConst p lam)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have hsub12 : Filter.Tendsto (fun p : ℝ ↦ (p - 1) * Real.log (p - 1) -
        (p - 1) * Real.log (p - lam - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      simpa using h1.sub h2
    have hexp := (Real.continuous_exp.tendsto 0).comp hsub12
    rw [Real.exp_zero] at hexp
    exact Filter.Tendsto.congr' heq hexp
  have hmul := ht.const_mul (1 / (1 + lam))
  simpa only [← mul_assoc, one_div_mul_cancel h1lam, one_mul, mul_one] using hmul

private theorem rpow_le_rpow_diff_div_of_neg {β : ℝ} (hβ₀ : -1 < β) (hβ₁ : β < 0)
    {a : ℝ} (ha : 0 < a) :
    (a + 1) ^ β ≤ ((a + 1) ^ (β + 1) - a ^ (β + 1)) / (β + 1) := by
  have hβ1_pos : 0 < β + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (β + 1)) (Set.Icc a (a + 1)) := fun x hx ↦
    (Real.continuousAt_rpow_const x (β + 1)
      (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1),
      HasDerivAt (fun x : ℝ ↦ x ^ (β + 1)) ((β + 1) * x ^ β) x := fun x hx ↦ by
    simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl (ha.trans hx.1).ne')
  obtain ⟨c, ⟨hc_gt, hc_lt⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (β + 1)) _ (by linarith) hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  exact (Real.rpow_le_rpow_of_nonpos (ha.trans hc_gt) hc_lt.le hβ₁.le).trans_eq
    (by rw [← hslope, mul_div_cancel_left₀ _ hβ1_pos.ne'])

private theorem sum_powerWeight_prefixInterval_le_of_neg {β : ℝ} (hβ₀ : -1 < β) (hβ₁ : β < 0)
    (n : ℕ+) :
    ∑ k ∈ prefixInterval n, (k : ℝ) ^ β ≤ (1 / (β + 1)) * (n : ℝ) ^ (β + 1) := by
  have hβ1_pos : 0 < β + 1 := by linarith
  suffices h : ∀ m : ℕ, ∑ k ∈ prefixInterval ⟨m + 1, Nat.succ_pos m⟩, (k : ℝ) ^ β ≤
      (1 / (β + 1)) * ((m + 1 : ℕ) : ℝ) ^ (β + 1) by
    have hn : (⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n :=
      Subtype.ext (Nat.sub_add_cancel n.pos)
    simpa [hn] using h ((n : ℕ) - 1)
  intro m; induction m with
  | zero =>
    have h1 : (⟨0 + 1, Nat.succ_pos 0⟩ : ℕ+) = (1 : ℕ+) := rfl
    rw [h1, prefixInterval_one, Finset.sum_singleton]; push_cast
    simp only [Real.one_rpow, mul_one]; exact one_le_one_div hβ1_pos (by linarith)
  | succ m ih =>
    let pm : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    let pm1 : ℕ+ := ⟨m + 2, Nat.succ_pos (m + 1)⟩
    have hsplit : prefixInterval pm1 = insert pm1 (prefixInterval pm) := by
      ext k; simp only [mem_prefixInterval, Finset.mem_insert]
      exact ⟨fun hk ↦ hk.eq_or_lt.imp id fun hlt ↦ Nat.lt_succ_iff.mp hlt,
        fun h ↦ h.elim (fun heq ↦ heq.le) fun hk ↦ hk.trans (Nat.le_succ _)⟩
    have hnot : pm1 ∉ prefixInterval pm := by
      rw [mem_prefixInterval, ← PNat.coe_le_coe]; simp [pm, pm1]
    rw [hsplit, Finset.sum_insert hnot]
    have hstep := rpow_le_rpow_diff_div_of_neg hβ₀ hβ₁ (by positivity : (0 : ℝ) < (m + 1 : ℕ))
    have hm_cast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [show (pm1 : ℝ) = ((m + 2 : ℕ) : ℝ) by rfl]
    exact (add_le_add (hm_cast ▸ hstep) ih).trans_eq (by rw [hm_cast]; ring)

private theorem sum_powerWeight_prefixInterval_le {β : ℝ} (hβ : -1 < β) (n : ℕ+) :
    ∑ k ∈ prefixInterval n, (k : ℝ) ^ β ≤ max 1 (1 / (β + 1)) * (n : ℝ) ^ (β + 1) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  rcases le_or_gt 0 β with hβ0 | hβ0
  · calc
      ∑ k ∈ prefixInterval n, (k : ℝ) ^ β ≤ ∑ _k ∈ prefixInterval n, (n : ℝ) ^ β :=
        Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (mem_prefixInterval.mp hk)) hβ0
      _ = (n : ℝ) ^ (β + 1) := by
        rw [sum_const_prefixInterval, ← Real.rpow_one_add' hn_pos.le (by linarith), add_comm 1 β]
      _ ≤ max 1 (1 / (β + 1)) * (n : ℝ) ^ (β + 1) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) (le_max_left _ _)
  · exact (sum_powerWeight_prefixInterval_le_of_neg hβ hβ0 n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))

private theorem avg_powerWeight_ge_half {β : ℝ} (hβ : 0 ≤ β) (m : ℕ+) :
    (1 / 2 : ℝ) * (m : ℝ) ^ β ≤
      (∑ k ∈ prefixInterval (2 * m), (k : ℝ) ^ β) / ((2 * m : ℕ+) : ℝ) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr m.pos
  let f : ℕ → ℕ+ := fun j ↦ ⟨(m : ℕ) + j, Nat.add_pos_left m.pos j⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab; dsimp [f] at hval; omega
  have hsub : (Finset.range (m : ℕ)).map ⟨f, hf_inj⟩ ⊆ prefixInterval (2 * m) := by
    intro k hk; obtain ⟨j, hj, hk_eq⟩ := Finset.mem_map.mp hk
    have hj_lt : j < (m : ℕ) := Finset.mem_range.mp hj
    have hjk : (k : ℕ) = (m : ℕ) + j := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hk_eq.symm
    have h2m : ((2 * m : ℕ+) : ℕ) = 2 * (m : ℕ) := rfl
    rw [mem_prefixInterval, ← PNat.coe_le_coe]; omega
  have hsum : (m : ℝ) * (m : ℝ) ^ β ≤ ∑ k ∈ prefixInterval (2 * m), (k : ℝ) ^ β := calc
    (m : ℝ) * (m : ℝ) ^ β = ∑ _j ∈ Finset.range (m : ℕ), (m : ℝ) ^ β := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (m : ℕ), ((f j : ℕ+) : ℝ) ^ β :=
      Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow hm_pos.le (by dsimp [f]; norm_cast; omega) hβ
    _ = ∑ k ∈ (Finset.range (m : ℕ)).map ⟨f, hf_inj⟩, (k : ℝ) ^ β := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ k ∈ prefixInterval (2 * m), (k : ℝ) ^ β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2m_eq : ((2 * m : ℕ+) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  rw [h2m_eq, le_div_iff₀ (by positivity)]; linarith

private theorem exists_pnat_rpow_gt {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ m : ℕ+, C < (m : ℝ) ^ α := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 ^ (1 / α))
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, ?_⟩
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (le_max_right C 0) _)
    (hm.trans (by push_cast; linarith : (m : ℝ) < ((m + 1 : ℕ) : ℝ))) hα
  rw [← Real.rpow_mul (le_max_right C 0), one_div_mul_cancel hα.ne', Real.rpow_one] at hr
  exact (le_max_left C 0).trans_lt hr

private theorem not_forall_prefixInterval_inv_sum_le (C : ℝ) :
    ¬ ∀ n : ℕ+, ∑ k ∈ prefixInterval n, (k : ℝ)⁻¹ ≤ C := by
  intro hbound; apply Real.not_summable_natCast_inv
  have hC1 : 1 ≤ C := by simpa [prefixInterval_one] using hbound 1
  have hsum_shift : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) := by
    refine summable_of_sum_range_le (c := C) (fun _ ↦ by positivity) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; linarith
    · let nN : ℕ+ := ⟨N, hN⟩
      let g : ℕ → ℕ+ := fun j ↦ ⟨j + 1, Nat.succ_pos j⟩
      have hg_inj : Function.Injective g := fun a b hab ↦ by
        have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab; dsimp [g] at hval; omega
      have him : (Finset.range N).map ⟨g, hg_inj⟩ = prefixInterval nN := by
        ext k; simp only [Finset.mem_map, Finset.mem_range, mem_prefixInterval, ← PNat.coe_le_coe]
        refine ⟨?_, fun hk ↦ ?_⟩
        · rintro ⟨j, hj, hk_eq⟩
          have hjk : (k : ℕ) = j + 1 := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hk_eq.symm
          have hnN : (nN : ℕ) = N := rfl; omega
        · have hkN : (k : ℕ) ≤ N := hk
          exact ⟨(k : ℕ) - 1, by omega, Subtype.ext (Nat.sub_add_cancel k.pos)⟩
      exact (show ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ)⁻¹ =
        ∑ k ∈ prefixInterval nN, (k : ℝ)⁻¹ by rw [← him, Finset.sum_map]; rfl) ▸ hbound nN
  exact (summable_nat_add_iff 1).mp (by simpa using hsum_shift)

/-- Complete characterization of discrete power weights `k ↦ k ^ lam` in `IsPrefixA1`. -/
theorem isPrefixA1_powerWeight_iff (lam : ℝ) :
    IsPrefixA1 (powerWeight lam) ↔ -1 < lam ∧ lam ≤ 0 := by
  constructor
  · intro hw
    have hlam_le : lam ≤ 0 := by
      by_contra hlt; push Not at hlt
      obtain ⟨m, hm⟩ := exists_pnat_rpow_gt hlt (2 * prefixA1Norm (powerWeight lam))
      have h2 : (∑ k ∈ prefixInterval (2 * m), (k : ℝ) ^ lam) / ((2 * m : ℕ+) : ℝ) ≤
          prefixA1Norm (powerWeight lam) := by
        simpa [powerWeight_apply] using hw.avg_le_norm_mul (k := 1) (n := 2 * m)
          (Nat.succ_le_of_lt (2 * m).pos)
      linarith [avg_powerWeight_ge_half hlt.le m |>.trans h2]
    have hlam_gt : -1 < lam := by
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with rfl | hlt
      · apply not_forall_prefixInterval_inv_sum_le (prefixA1Norm (powerWeight (-1)))
        intro n; have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
        have havg := hw.avg_le_norm_mul (k := n) (n := n) le_rfl
        simp only [powerWeight_apply, Real.rpow_neg_one] at havg
        exact ((div_le_iff₀ hn_pos).mp havg).trans_eq (by field_simp [hn_pos.ne'])
      · obtain ⟨m, hm⟩ := exists_pnat_rpow_gt (by linarith : 0 < -(lam + 1))
          (prefixA1Norm (powerWeight lam))
        have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr m.pos
        have hge : 1 ≤ ∑ k ∈ prefixInterval m, (k : ℝ) ^ lam := by
          simpa using Finset.single_le_sum (f := fun k : ℕ+ ↦ (k : ℝ) ^ lam)
            (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (one_mem_prefixInterval m)
        have h1m := (div_le_div_of_nonneg_right hge hm_pos.le).trans
          (hw.avg_le_norm_mul (k := m) (n := m) le_rfl)
        rw [powerWeight_apply] at h1m
        have h1le : 1 ≤ prefixA1Norm (powerWeight lam) * (m : ℝ) ^ (lam + 1) := by
          have := (div_le_iff₀ hm_pos).mp h1m
          rwa [mul_assoc, ← Real.rpow_add_one hm_pos.ne'] at this
        have hlt_one : prefixA1Norm (powerWeight lam) * (m : ℝ) ^ (lam + 1) < 1 := by
          rw [← neg_neg (lam + 1), Real.rpow_neg hm_pos.le, ← div_eq_mul_inv,
            div_lt_one (Real.rpow_pos_of_pos hm_pos _)]; exact hm
        linarith
    exact ⟨hlam_gt, hlam_le⟩
  · rintro ⟨hlam0, hlam1⟩
    let C : ℝ := 1 / (1 + lam)
    have hC : 0 ≤ C := one_div_nonneg.mpr (by linarith)
    have hchar : prefixA1Char (powerWeight lam) ≤ ENNReal.ofReal C := by
      rw [prefixA1Char_le_iff_avg (isPositiveWeight_powerWeight lam)]
      intro n k hkn; refine ENNReal.ofReal_le_ofReal ?_
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr k.pos
      have hsum : ∑ j ∈ prefixInterval n, powerWeight lam j ≤ C * (n : ℝ) ^ (lam + 1) := by
        rcases hlam1.eq_or_lt with rfl | hlam_lt
        · simp [powerWeight_apply, C]
        · dsimp [C]; rw [add_comm 1 lam]
          simpa [powerWeight_apply] using sum_powerWeight_prefixInterval_le_of_neg hlam0 hlam_lt n
      have havg : (∑ j ∈ prefixInterval n, powerWeight lam j) / (n : ℝ) ≤ C * (n : ℝ) ^ lam :=
        (div_le_iff₀ hn_pos).mpr (hsum.trans_eq (by rw [Real.rpow_add_one hn_pos.ne']; ring))
      exact (div_le_iff₀ (isPositiveWeight_powerWeight lam k)).mpr (havg.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk_pos
          (Nat.cast_le.mpr hkn) hlam1) hC))
    exact ⟨isPositiveWeight_powerWeight lam, lt_of_le_of_lt hchar ENNReal.ofReal_lt_top⟩

private theorem powerWeight_gt_neg_one_of_isPrefixAp {p : ℝ} (hp : 1 < p) {lam : ℝ}
    (hw : IsPrefixAp p (powerWeight lam)) : -1 < lam := by
  by_contra hle; push Not at hle
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hμ_pos : 0 < -(lam / (p - 1)) := by
    rw [neg_pos]; exact div_neg_of_neg_of_pos (by linarith) hp1
  have h2p : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (-p) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]; ring_nf
  have h_second : ∀ n : ℕ+, (1 / 2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (-lam) ≤
      ((∑ k ∈ prefixInterval (2 * n), (powerWeight lam k) ^ (-(1 / (p - 1)))) /
        ((2 * n : ℕ+) : ℝ)) ^ (p - 1) := fun n ↦ by
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have h2_raw := avg_powerWeight_ge_half hμ_pos.le n
    have hcongr : ∑ k ∈ prefixInterval (2 * n), (powerWeight lam k) ^ (-(1 / (p - 1))) =
        ∑ k ∈ prefixInterval (2 * n), (k : ℝ) ^ (-(lam / (p - 1))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [powerWeight_apply, ← Real.rpow_mul (Nat.cast_nonneg _), mul_neg, mul_one_div]
    have h2 := Real.rpow_le_rpow (by positivity) (hcongr ▸ h2_raw) hp1.le
    rwa [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show -(lam / (p - 1)) * (p - 1) = -lam by field_simp [hp1.ne']] at h2
  rcases hle.eq_or_lt with rfl | hlt
  · apply not_forall_prefixInterval_inv_sum_le (2 ^ p * prefixApNorm p (powerWeight (-1)))
    intro n; have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have h2n_eq : ((2 * n : ℕ+) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
    have h2n_pos : 0 < ((2 * n : ℕ+) : ℝ) := Nat.cast_pos.mpr (2 * n).pos
    have hprod : (2 : ℝ) ^ (-p) * ∑ k ∈ prefixInterval (2 * n), (k : ℝ)⁻¹ ≤
        prefixApNorm p (powerWeight (-1)) := by
      have hmul := mul_le_mul_of_nonneg_left (h_second n)
        (div_nonneg ((isPositiveWeight_powerWeight (-1)).sum_prefixInterval_nonneg (2 * n))
          h2n_pos.le)
      have hle_lhs : (2 : ℝ) ^ (-p) * ∑ k ∈ prefixInterval (2 * n), (k : ℝ)⁻¹ =
          (∑ k ∈ prefixInterval (2 * n), powerWeight (-1) k) / ((2 * n : ℕ+) : ℝ) *
            ((1 / 2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (-(-1 : ℝ))) := by
        simp only [powerWeight_apply, Real.rpow_neg_one, neg_neg, Real.rpow_one, h2n_eq]
        calc
          (2 : ℝ) ^ (-p) * ∑ k ∈ prefixInterval (2 * n), (k : ℝ)⁻¹
              = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1)) *
                  (∑ k ∈ prefixInterval (2 * n), (k : ℝ)⁻¹) * ((n : ℝ) / (n : ℝ)) := by
                rw [h2p, div_self hn_pos.ne', mul_one]
          _ = (∑ k ∈ prefixInterval (2 * n), (k : ℝ)⁻¹) / (2 * (n : ℝ)) *
                ((1 / 2 : ℝ) ^ (p - 1) * (n : ℝ)) := by ring
      exact hle_lhs.le.trans (hmul.trans (hw.pairing_le_norm hp (2 * n)))
    rw [Real.rpow_neg (by norm_num), inv_mul_eq_div, div_le_iff₀ (by positivity)] at hprod
    have hmono : ∑ k ∈ prefixInterval n, (k : ℝ)⁻¹ ≤ ∑ k ∈ prefixInterval (2 * n), (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (prefixInterval_mono (by rw [← PNat.coe_le_coe]; simp)) fun k _ _ ↦ by positivity
    linarith
  · obtain ⟨m, hm⟩ := exists_pnat_rpow_gt (by linarith : 0 < -(1 + lam))
      (2 ^ p * prefixApNorm p (powerWeight lam))
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have h2m_eq : ((2 * m : ℕ+) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
    have h2m_pos : 0 < ((2 * m : ℕ+) : ℝ) := Nat.cast_pos.mpr (2 * m).pos
    have h1_ge : 1 ≤ ∑ k ∈ prefixInterval (2 * m), powerWeight lam k := by
      simpa using Finset.single_le_sum (f := fun k : ℕ+ ↦ powerWeight lam k)
        (fun k _ ↦ (isPositiveWeight_powerWeight lam).nonneg k) (one_mem_prefixInterval (2 * m))
    have havg₁ : 1 / (2 * (m : ℝ)) ≤
        (∑ k ∈ prefixInterval (2 * m), powerWeight lam k) / ((2 * m : ℕ+) : ℝ) := by
      rw [h2m_eq]; exact div_le_div_of_nonneg_right h1_ge (by positivity)
    have hprod := (mul_le_mul havg₁ (h_second m) (by positivity)
      (div_nonneg ((isPositiveWeight_powerWeight lam).sum_prefixInterval_nonneg (2 * m))
        h2m_pos.le)).trans (hw.pairing_le_norm hp (2 * m))
    have hprod_eq : (1 / (2 * (m : ℝ))) * ((1 / 2 : ℝ) ^ (p - 1) * (m : ℝ) ^ (-lam)) =
        (2 : ℝ) ^ (-p) * (m : ℝ) ^ (-(1 + lam)) := by
      have hm_pow : (m : ℝ)⁻¹ * (m : ℝ) ^ (-lam) = (m : ℝ) ^ (-(1 + lam)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; ring_nf
      calc
        (1 / (2 * (m : ℝ))) * ((1 / 2 : ℝ) ^ (p - 1) * (m : ℝ) ^ (-lam))
            = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1)) * ((m : ℝ)⁻¹ * (m : ℝ) ^ (-lam)) := by ring
        _ = (2 : ℝ) ^ (-p) * (m : ℝ) ^ (-(1 + lam)) := by rw [h2p, hm_pow]
    rw [hprod_eq, Real.rpow_neg (by norm_num), inv_mul_eq_div, div_le_iff₀ (by positivity)] at hprod
    linarith

/-- Complete characterization of discrete power weights `k ↦ k ^ lam` in `IsPrefixAp p`
for `1 < p`. -/
theorem isPrefixAp_powerWeight_iff {p : ℝ} (hp : 1 < p) (lam : ℝ) :
    IsPrefixAp p (powerWeight lam) ↔ -1 < lam ∧ lam < p - 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  constructor
  · intro hw
    have h1 : -1 < lam := powerWeight_gt_neg_one_of_isPrefixAp hp hw
    have hp' : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
    have h_eq : (fun k ↦ (powerWeight lam k) ^ (-(1 / (p - 1)))) =
        powerWeight (-(lam / (p - 1))) := by
      ext k; rw [powerWeight_apply, powerWeight_apply, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_neg, mul_one_div]
    have h2 : -1 < -(lam / (p - 1)) := powerWeight_gt_neg_one_of_isPrefixAp hp'
      (h_eq ▸ (isPrefixAp_dual_iff' hp (isPositiveWeight_powerWeight lam)).mp hw)
    exact ⟨h1, (div_lt_one hp1).mp (by linarith)⟩
  · rintro ⟨hlam0, hlam1⟩
    have hμ0 : -1 < -(lam / (p - 1)) := by rw [neg_lt_neg_iff, div_lt_one hp1]; exact hlam1
    let C₁ := max (1 : ℝ) (1 / (lam + 1))
    let C₂ := max (1 : ℝ) (1 / (-(lam / (p - 1)) + 1))
    have hC₁ : 0 ≤ C₁ := le_trans zero_le_one (le_max_left _ _)
    have hC₂ : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
    refine (prefixApNorm_le_of_forall_le hp (isPositiveWeight_powerWeight lam)
      (C := C₁ * C₂ ^ (p - 1)) (mul_nonneg hC₁ (Real.rpow_nonneg hC₂ (p - 1))) fun n ↦ ?_).1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have havg₁ : (∑ k ∈ prefixInterval n, powerWeight lam k) / (n : ℝ) ≤ C₁ * (n : ℝ) ^ lam :=
      (div_le_iff₀ hn_pos).mpr ((sum_powerWeight_prefixInterval_le hlam0 n).trans_eq
        (by rw [Real.rpow_add_one hn_pos.ne']; ring))
    have hcongr₂ : ∑ k ∈ prefixInterval n, (powerWeight lam k) ^ (-(1 / (p - 1))) =
        ∑ k ∈ prefixInterval n, (k : ℝ) ^ (-(lam / (p - 1))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [powerWeight_apply, ← Real.rpow_mul (Nat.cast_nonneg _), mul_neg, mul_one_div]
    have havg₂_raw : (∑ k ∈ prefixInterval n, (powerWeight lam k) ^ (-(1 / (p - 1)))) / (n : ℝ) ≤
        C₂ * (n : ℝ) ^ (-(lam / (p - 1))) := (hcongr₂ ▸ (div_le_iff₀ hn_pos).mpr
      ((sum_powerWeight_prefixInterval_le hμ0 n).trans_eq
        (by rw [Real.rpow_add_one hn_pos.ne']; ring)))
    have havg₂_nn : 0 ≤ (∑ k ∈ prefixInterval n,
        (powerWeight lam k) ^ (-(1 / (p - 1)))) / (n : ℝ) :=
      div_nonneg (((isPositiveWeight_powerWeight lam).rpow _).sum_prefixInterval_nonneg n) hn_pos.le
    have havg₂ := Real.rpow_le_rpow havg₂_nn havg₂_raw hp1.le
    rw [Real.mul_rpow hC₂ (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show -(lam / (p - 1)) * (p - 1) = -lam by field_simp [hp1.ne']] at havg₂
    exact (mul_le_mul havg₁ havg₂ (Real.rpow_nonneg havg₂_nn _)
      (mul_nonneg hC₁ (Real.rpow_nonneg hn_pos.le _))).trans_eq (by
        rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one])

/-! ### Section 4: Inclusion hierarchy, Hruščev limit, and `A_∞` counterexample -/

/-- Extended characteristic bound `prefixAInftyChar w ≤ prefixApChar p w` for `1 < p` and any
positive weight `w` via Jensen's inequality on `Real.exp`. -/
theorem prefixAInftyChar_le_prefixApChar {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) : prefixAInftyChar w ≤ prefixApChar p w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [prefixAInftyChar_def, prefixApChar_of_one_lt hp]
  refine iSup_le fun n ↦ (?_ : prefixAInftyTerm w n ≤ prefixApTerm p w n).trans
    (le_iSup (prefixApTerm p w) n)
  rw [prefixAInftyTerm_def, prefixApTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hjensen := convexOn_exp.map_sum_le (t := prefixInterval n)
    (w := fun _ ↦ (1 : ℝ) / (n : ℝ)) (p := fun k ↦ (1 / (p - 1)) * Real.log (1 / w k))
    (fun _ _ ↦ by positivity) (by rw [sum_const_prefixInterval, mul_one_div_cancel hn_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, one_div_mul_eq_div] at hjensen
  have hcongr_lhs : ∑ k ∈ prefixInterval n, Real.log (1 / w k) / (p - 1) / (n : ℝ) =
      (1 / (p - 1)) * ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)) := by
    rw [← Finset.sum_div, ← Finset.sum_div, one_div_mul_eq_div, div_right_comm]
  have hcongr_rhs : ∑ k ∈ prefixInterval n,
      Real.exp (Real.log (1 / w k) / (p - 1)) / (n : ℝ) =
      (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ) := by
    rw [← Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div, Real.log_inv, Real.rpow_def_of_pos (hw k)]; congr 1; ring
  rw [hcongr_lhs, hcongr_rhs] at hjensen
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hjensen hp1.le
  rw [← Real.exp_mul, mul_comm, ← mul_assoc, mul_one_div_cancel hp1.ne', one_mul] at hpow
  exact mul_le_mul_of_nonneg_left hpow (div_nonneg (hw.sum_prefixInterval_nonneg n) hn_pos.le)

/-- Extended characteristic bound `prefixAInftyChar w ≤ prefixApChar p w` for all `1 ≤ p`. -/
theorem prefixAInftyChar_le_prefixApChar_of_one_le {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) : prefixAInftyChar w ≤ prefixApChar p w := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · exact (prefixAInftyChar_le_prefixApChar (by norm_num : (1 : ℝ) < 2) hw).trans
      (prefixApChar_anti hw le_rfl (by norm_num : (1 : ℝ) ≤ 2))
  · exact prefixAInftyChar_le_prefixApChar hp_lt hw

/-- Every `IsPrefixAp p` weight (`1 ≤ p`) belongs to `IsPrefixAInfty`. -/
theorem IsPrefixAp.isPrefixAInfty {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    IsPrefixAInfty w :=
  isPrefixAInfty_iff.mpr ⟨hw.isPositiveWeight,
    (prefixAInftyChar_le_prefixApChar_of_one_le hw.one_le hw.isPositiveWeight).trans_lt
      hw.char_lt_top⟩

/-- Norm bound `prefixAInftyNorm w ≤ prefixApNorm p w` for every `IsPrefixAp p` weight. -/
theorem prefixAInftyNorm_le_prefixApNorm {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    prefixAInftyNorm w ≤ prefixApNorm p w :=
  (prefixAInftyNorm_def w ▸ prefixApNorm_def p w ▸ ENNReal.toReal_mono hw.char_lt_top.ne
    (prefixAInftyChar_le_prefixApChar_of_one_le hw.one_le hw.isPositiveWeight))

/-- Inclusion $\bigcup_{p > 1} \mathcal{A}_p \subset \mathcal{A}_\infty$. -/
theorem iUnion_isPrefixAp_subset_isPrefixAInfty {w : ℕ+ → ℝ} :
    (∃ p : ℝ, 1 < p ∧ IsPrefixAp p w) → IsPrefixAInfty w
  | ⟨_, _, hw⟩ => hw.isPrefixAInfty

/-- Inclusion $\mathcal{A}_1 \subset \bigcap_{p > 1} \mathcal{A}_p$. -/
theorem isPrefixA1_subset_iInter_isPrefixAp {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) :
    ∀ p : ℝ, 1 < p → IsPrefixAp p w :=
  fun _ hp ↦ hw.isPrefixAp hp.le

private theorem exp_sub_one_sub_le (x : ℝ) :
    Real.exp x - 1 - x ≤ (x ^ 2 / 2) * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · let φ : ℝ → ℝ := fun t ↦ 1 - (1 + t) * Real.exp (-t) - t ^ 2 / 2
    have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt φ (t * (Real.exp (-t) - 1)) (interior (Set.Ici (0 : ℝ))) t :=
      fun t _ ↦ by
        have hd := ((hasDerivAt_const t 1).sub
          (((hasDerivAt_id t).const_add 1).mul (hasDerivAt_neg t).exp)).sub
          (by simpa using (hasDerivAt_pow 2 t).div_const 2 :
            HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t)
        exact ((by ring : 0 - (1 * Real.exp (-t) + (1 + t) * (Real.exp (-t) * -1)) - t =
          t * (Real.exp (-t) - 1)) ▸ hd).hasDerivWithinAt
    have hφ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by dsimp [φ]; fun_prop)
      hderiv (fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact mul_nonpos_of_nonneg_of_nonpos ht0.le
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    have hle : 1 - (1 + x) * Real.exp (-x) ≤ x ^ 2 / 2 := by
      have hφ0 : φ 0 = 0 := by simp [φ]
      rw [hφ0] at hφ; dsimp [φ] at hφ; linarith
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos x).le
    rw [sub_mul, one_mul, mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne',
      mul_one] at hmul
    rw [abs_of_nonneg hx]; linarith
  · let ψ : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - t ^ 2 / 2
    have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt ψ (-Real.exp (-t) + 1 - t) (interior (Set.Ici (0 : ℝ))) t :=
      fun t _ ↦ by
        have hd := (((hasDerivAt_neg t).exp.sub_const 1).add (hasDerivAt_id t)).sub
          (by simpa using (hasDerivAt_pow 2 t).div_const 2 :
            HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t)
        exact ((by ring : Real.exp (-t) * -1 + 1 - t =
          -Real.exp (-t) + 1 - t) ▸ hd).hasDerivWithinAt
    have hψ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by dsimp [ψ]; fun_prop)
      hderiv (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)])
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : 0 ≤ -x)) (by linarith : 0 ≤ -x)
    have hle : Real.exp x - 1 - x ≤ x ^ 2 / 2 := by
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      rw [hψ0] at hψ; dsimp [ψ] at hψ; rw [neg_neg, neg_sq] at hψ; linarith
    exact hle.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg x)))

/-- Hruščev limit theorem: for every weight `w` in `⋃_{p > 1} IsPrefixAp p`,
`prefixApNorm p w → prefixAInftyNorm w` as `p → ∞`. -/
theorem tendsto_prefixApNorm_atTop_of_isPrefixAp {p₀ : ℝ} (hp₀ : 1 < p₀) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p₀ w) :
    Filter.Tendsto (fun p : ℝ ↦ prefixApNorm p w) Filter.atTop (nhds (prefixAInftyNorm w)) := by
  have hwInf : IsPrefixAInfty w := hw.isPrefixAInfty
  have hInf_nn : 0 ≤ prefixAInftyNorm w := zero_le_one.trans hwInf.one_le_norm
  have hp₀1 : 0 < p₀ - 1 := sub_pos.mpr hp₀
  let α₀ : ℝ := 1 / (p₀ - 1)
  have hα₀ : 0 < α₀ := one_div_pos.mpr hp₀1
  let A : ℝ := prefixApNorm p₀ w
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hw.one_le_norm
  let δ : ℝ := min 1 α₀
  have hδ_pos : 0 < δ := lt_min one_pos hα₀
  have hδ1 : δ ≤ 1 := min_le_left 1 α₀
  have hδα₀ : δ ≤ α₀ := min_le_right 1 α₀
  let M : ℝ := 2 + A ^ α₀ + 2 * A
  have hbound : ∀ p : ℝ, max p₀ (1 + 2 / δ) < p →
      prefixAInftyNorm w ≤ prefixApNorm p w ∧
        prefixApNorm p w ≤ prefixAInftyNorm w * Real.exp (4 * M / (δ ^ 2 * (p - 1))) := by
    intro p hp_gt
    have hp₀p : p₀ ≤ p := (le_max_left _ _).trans hp_gt.le
    have hp : 1 < p := hp₀.trans_le hp₀p
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    let α : ℝ := 1 / (p - 1)
    have hα_pos : 0 < α := one_div_pos.mpr hp1
    have hα_le : α ≤ δ / 2 :=
      (one_div_le_one_div_of_le (by positivity)
        (by linarith [le_max_right p₀ (1 + 2 / δ)] : 2 / δ ≤ p - 1)).trans_eq (by field_simp)
    refine ⟨prefixAInftyNorm_le_prefixApNorm (hw.mono hp₀p),
      (prefixApNorm_le_of_forall_le hp hw.isPositiveWeight
        (mul_nonneg hInf_nn (Real.exp_pos _).le) ?_).2⟩
    intro n
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    let wbar : ℝ := (∑ k ∈ prefixInterval n, w k) / (n : ℝ)
    have hwbar_pos : 0 < wbar := div_pos (hw.isPositiveWeight.sum_prefixInterval_pos n) hn_pos
    let u : ℕ+ → ℝ := fun k ↦ w k / wbar
    have hu_pos : ∀ k : ℕ+, 0 < u k := fun k ↦ div_pos (hw.isPositiveWeight k) hwbar_pos
    have hu_avg : (∑ k ∈ prefixInterval n, u k) / (n : ℝ) = 1 := by
      simp only [u, ← Finset.sum_div, div_right_comm]; exact div_self hwbar_pos.ne'
    have hpair_u_eq : ∀ (q : ℝ) (hq : 1 < q),
        ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
            ((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (q - 1)))) / (n : ℝ)) ^ (q - 1) =
          ((∑ k ∈ prefixInterval n, (u k) ^ (-(1 / (q - 1)))) / (n : ℝ)) ^ (q - 1) := by
      intro q hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
      have hcongr : ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (q - 1))) =
          wbar ^ (-(1 / (q - 1))) * ∑ k ∈ prefixInterval n, (u k) ^ (-(1 / (q - 1))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hwk : w k = wbar * u k := (mul_div_cancel₀ (w k) hwbar_pos.ne').symm
        rw [hwk, Real.mul_rpow hwbar_pos.le (hu_pos k).le]
      rw [hcongr, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hwbar_pos.le _)
          (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hu_pos k).le _) hn_pos.le),
        ← Real.rpow_mul hwbar_pos.le,
        show -(1 / (q - 1)) * (q - 1) = -1 by field_simp [hq1.ne'], Real.rpow_neg_one,
        ← mul_assoc, mul_inv_cancel₀ hwbar_pos.ne', one_mul]
    have hu_α₀ : (∑ k ∈ prefixInterval n, (u k) ^ (-α₀)) / (n : ℝ) ≤ A ^ α₀ := by
      have hp0 := hw.pairing_le_norm hp₀ n; rw [hpair_u_eq p₀ hp₀] at hp0
      have hnn : 0 ≤ (∑ k ∈ prefixInterval n, (u k) ^ (-α₀)) / (n : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hu_pos k).le _) hn_pos.le
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hp0 hα₀.le
      rwa [← Real.rpow_mul hnn,
        show (p₀ - 1) * α₀ = 1 by dsimp [α₀]; field_simp [hp₀1.ne'], Real.rpow_one] at hr
    let L : ℝ := (∑ k ∈ prefixInterval n, Real.log (1 / u k)) / (n : ℝ)
    have hexpL_eq : Real.exp L =
        wbar * Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)) := by
      have hterm : ∀ k ∈ prefixInterval n,
          Real.log (1 / w k) = Real.log (1 / u k) - Real.log wbar := fun k _ ↦ by
        rw [show 1 / w k = (1 / u k) / wbar by dsimp [u]; field_simp [hwbar_pos.ne',
            (hw.isPositiveWeight k).ne'],
          Real.log_div (one_div_pos.mpr (hu_pos k)).ne' hwbar_pos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_const_prefixInterval,
        sub_div, mul_div_cancel_left₀ _ hn_pos.ne', Real.exp_sub, Real.exp_log hwbar_pos,
        mul_div_cancel₀ _ hwbar_pos.ne']
    have hexpL_le : Real.exp L ≤ prefixAInftyNorm w := hexpL_eq ▸ hwInf.term_le_norm n
    have hL_nn : 0 ≤ L := by
      rw [← Real.one_le_exp_iff, hexpL_eq]
      have h0 := one_le_prefixAInftyTerm hw.isPositiveWeight n
      rw [prefixAInftyTerm_def] at h0
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
      rwa [ENNReal.toReal_one,
        ENNReal.toReal_ofReal (mul_nonneg hwbar_pos.le (Real.exp_pos _).le)] at h1
    have hL_le_logA : L ≤ Real.log A := by
      have hjensen := convexOn_exp.map_sum_le (t := prefixInterval n)
        (w := fun _ ↦ (1 : ℝ) / (n : ℝ)) (p := fun k ↦ α₀ * Real.log (1 / u k))
        (fun _ _ ↦ by positivity) (by rw [sum_const_prefixInterval, mul_one_div_cancel hn_pos.ne'])
        (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul, one_div_mul_eq_div] at hjensen
      have hcongr1 : ∑ k ∈ prefixInterval n, α₀ * Real.log (1 / u k) / (n : ℝ) = α₀ * L := by
        rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      have hcongr2 : ∑ k ∈ prefixInterval n, Real.exp (α₀ * Real.log (1 / u k)) / (n : ℝ) =
          (∑ k ∈ prefixInterval n, (u k) ^ (-α₀)) / (n : ℝ) := by
        rw [← Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_div, Real.log_inv, mul_neg, ← neg_mul, Real.rpow_def_of_pos (hu_pos k), mul_comm]
      rw [hcongr1, hcongr2] at hjensen
      have hexp_le : Real.exp (α₀ * L) ≤ Real.exp (α₀ * Real.log A) := by
        conv_rhs => rw [mul_comm α₀ (Real.log A), Real.exp_mul, Real.exp_log hA_pos]
        exact hjensen.trans hu_α₀
      exact (mul_le_mul_iff_of_pos_left hα₀).mp (Real.exp_le_exp.mp hexp_le)
    let y : ℕ+ → ℝ := fun k ↦ Real.log (1 / u k) - L
    have hy_sum : ∑ k ∈ prefixInterval n, y k = 0 := by
      simp only [y, Finset.sum_sub_distrib, sum_const_prefixInterval]
      linarith [mul_div_cancel₀ (∑ k ∈ prefixInterval n, Real.log (1 / u k)) hn_pos.ne']
    have hexp_abs : ∀ k ∈ prefixInterval n,
        Real.exp (δ * |y k|) ≤ (1 + (u k) ^ (-α₀)) + A * (1 + u k) := fun k _ ↦ by
      have hpos_part : Real.exp (δ * y k) ≤ 1 + (u k) ^ (-α₀) := by
        have h1 : Real.exp (δ * y k) = Real.exp (δ * Real.log (1 / u k)) * Real.exp (-δ * L) := by
          rw [← Real.exp_add]; congr 1; dsimp [y]; ring
        have h3 : Real.exp (δ * Real.log (1 / u k)) = (1 / u k) ^ δ := by
          rw [Real.rpow_def_of_pos (one_div_pos.mpr (hu_pos k)), mul_comm]
        have h4 : (1 / u k) ^ δ ≤ 1 + (u k) ^ (-α₀) := by
          rcases le_or_gt (u k) 1 with huk | huk
          · have hsub : (1 / u k) ^ δ ≤ (u k) ^ (-α₀) :=
              (Real.rpow_le_rpow_of_exponent_le ((one_le_div (hu_pos k)).mpr huk) hδα₀).trans_eq
                (by rw [one_div, Real.inv_rpow (hu_pos k).le, ← Real.rpow_neg (hu_pos k).le])
            linarith
          · linarith [Real.rpow_le_one (one_div_pos.mpr (hu_pos k)).le
              ((div_le_one (hu_pos k)).mpr huk.le) hδ_pos.le, Real.rpow_nonneg (hu_pos k).le (-α₀)]
        exact h1 ▸ (mul_le_of_le_one_right (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (by nlinarith))).trans (h3 ▸ h4)
      have hneg_part : Real.exp (-δ * y k) ≤ A * (1 + u k) := by
        have h1 : Real.exp (-δ * y k) =
            Real.exp (-δ * Real.log (1 / u k)) * Real.exp (δ * L) := by
          rw [← Real.exp_add]; congr 1; dsimp [y]; ring
        have h2 : Real.exp (δ * L) ≤ A :=
          (Real.exp_le_exp.mpr ((mul_le_of_le_one_left hL_nn hδ1).trans hL_le_logA)).trans_eq
            (Real.exp_log hA_pos)
        have h3 : Real.exp (-δ * Real.log (1 / u k)) = (u k) ^ δ := by
          rw [one_div, Real.log_inv, mul_neg, neg_mul, neg_neg, Real.rpow_def_of_pos (hu_pos k),
            mul_comm]
        have h4 : (u k) ^ δ ≤ 1 + u k := by
          rcases le_or_gt (u k) 1 with huk | huk
          · linarith [Real.rpow_le_one (hu_pos k).le huk hδ_pos.le, hu_pos k]
          · have hpow := Real.rpow_le_rpow_of_exponent_le huk.le hδ1
            rw [Real.rpow_one] at hpow; linarith
        exact h1 ▸ (mul_le_mul (h3 ▸ h4) h2 (Real.exp_pos _).le
          (add_nonneg zero_le_one (hu_pos k).le)).trans_eq (mul_comm _ _)
      rcases le_or_gt 0 (y k) with hyk | hyk
      · exact (abs_of_nonneg hyk).symm ▸ hpos_part.trans (le_add_of_nonneg_right
          (mul_nonneg hA_pos.le (add_nonneg zero_le_one (hu_pos k).le)))
      · rw [abs_of_neg hyk, mul_neg, ← neg_mul]
        exact hneg_part.trans (le_add_of_nonneg_left
          (add_nonneg zero_le_one (Real.rpow_nonneg (hu_pos k).le _)))
    have hM_avg : (∑ k ∈ prefixInterval n, Real.exp (δ * |y k|)) / (n : ℝ) ≤ M := by
      have hdiv : (∑ k ∈ prefixInterval n, Real.exp (δ * |y k|)) / (n : ℝ) ≤
          (1 + (∑ k ∈ prefixInterval n, (u k) ^ (-α₀)) / (n : ℝ)) +
            A * (1 + (∑ k ∈ prefixInterval n, u k) / (n : ℝ)) :=
        (div_le_div_of_nonneg_right (Finset.sum_le_sum hexp_abs) hn_pos.le).trans_eq (by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const_prefixInterval, add_div,
            mul_div_assoc, mul_one, div_self hn_pos.ne'])
      calc
        (∑ k ∈ prefixInterval n, Real.exp (δ * |y k|)) / (n : ℝ)
            ≤ (1 + (∑ k ∈ prefixInterval n, (u k) ^ (-α₀)) / (n : ℝ)) +
                A * (1 + (∑ k ∈ prefixInterval n, u k) / (n : ℝ)) := hdiv
        _ ≤ (1 + A ^ α₀) + A * (1 + 1) := by rw [hu_avg]; gcongr
        _ ≤ M := by dsimp [M]; linarith
    have hpt_α : ∀ k ∈ prefixInterval n,
        Real.exp (α * y k) ≤ 1 + α * y k + (4 * α ^ 2 / δ ^ 2) * Real.exp (δ * |y k|) := by
      intro k _; have hexp_pt := exp_sub_one_sub_le (α * y k)
      have hdy : 0 ≤ (δ / 2) * |y k| :=
        mul_nonneg (div_nonneg hδ_pos.le (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg (y k))
      have hsq : ((δ / 2) * |y k|) ^ 2 / 2 ≤ Real.exp ((δ / 2) * |y k|) := by
        have hsum := Real.sum_le_exp_of_nonneg hdy 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
        norm_num at hsum; linarith [hdy]
      have hsq_bound : (α * y k) ^ 2 / 2 ≤ (4 * α ^ 2 / δ ^ 2) * Real.exp ((δ / 2) * |y k|) := by
        have hid : (α * y k) ^ 2 / 2 = (4 * α ^ 2 / δ ^ 2) * (((δ / 2) * |y k|) ^ 2 / 2) := by
          rw [mul_pow, mul_pow, sq_abs]; field_simp [hδ_pos.ne']; ring
        exact hid ▸ mul_le_mul_of_nonneg_left hsq (by positivity)
      have hexp_abs_le : Real.exp |α * y k| ≤ Real.exp ((δ / 2) * |y k|) := by
        rw [abs_mul, abs_of_pos hα_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_le (abs_nonneg _))
      have hmul := mul_le_mul hsq_bound hexp_abs_le (Real.exp_pos _).le (by positivity)
      have hcomb : (4 * α ^ 2 / δ ^ 2) * Real.exp ((δ / 2) * |y k|) *
          Real.exp ((δ / 2) * |y k|) = (4 * α ^ 2 / δ ^ 2) * Real.exp (δ * |y k|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith [hexp_pt, hmul, hcomb]
    have havg_y : (∑ k ∈ prefixInterval n, Real.exp (α * y k)) / (n : ℝ) ≤
        Real.exp (4 * M * α ^ 2 / δ ^ 2) := by
      have hsum_eval :
          (∑ k ∈ prefixInterval n, (1 + α * y k + (4 * α ^ 2 / δ ^ 2) * Real.exp (δ * |y k|))) /
              (n : ℝ) =
            1 + (4 * α ^ 2 / δ ^ 2) *
              ((∑ k ∈ prefixInterval n, Real.exp (δ * |y k|)) / (n : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, mul_zero, add_zero,
          sum_const_prefixInterval, mul_one, add_div, mul_div_assoc, div_self hn_pos.ne']
      calc
        (∑ k ∈ prefixInterval n, Real.exp (α * y k)) / (n : ℝ) ≤
            1 + (4 * α ^ 2 / δ ^ 2) *
              ((∑ k ∈ prefixInterval n, Real.exp (δ * |y k|)) / (n : ℝ)) :=
          hsum_eval ▸ div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_α) hn_pos.le
        _ ≤ 1 + (4 * α ^ 2 / δ ^ 2) * M := by gcongr
        _ ≤ Real.exp (4 * M * α ^ 2 / δ ^ 2) :=
          (by ring : 1 + (4 * α ^ 2 / δ ^ 2) * M = 4 * M * α ^ 2 / δ ^ 2 + 1) ▸
            Real.add_one_le_exp _
    have hu_sum_eq : (∑ k ∈ prefixInterval n, (u k) ^ (-α)) / (n : ℝ) =
        Real.exp (α * L) * ((∑ k ∈ prefixInterval n, Real.exp (α * y k)) / (n : ℝ)) := by
      rw [← mul_div_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_def_of_pos (hu_pos k), ← Real.exp_add]
      congr 1; dsimp [y]; rw [one_div, Real.log_inv]; ring
    have hu_α : (∑ k ∈ prefixInterval n, (u k) ^ (-α)) / (n : ℝ) ≤
        Real.exp (α * L) * Real.exp (4 * M * α ^ 2 / δ ^ 2) :=
      hu_sum_eq ▸ mul_le_mul_of_nonneg_left havg_y (Real.exp_pos _).le
    rw [hpair_u_eq p hp]
    have hpow := Real.rpow_le_rpow
      (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hu_pos k).le _) hn_pos.le)
      hu_α hp1.le
    have hrhs_eq : (Real.exp (α * L) * Real.exp (4 * M * α ^ 2 / δ ^ 2)) ^ (p - 1) =
        Real.exp L * Real.exp (4 * M / (δ ^ 2 * (p - 1))) := by
      rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
      congr 1; dsimp [α]; field_simp [hp1.ne', hδ_pos.ne']
    exact (hpow.trans_eq hrhs_eq).trans (mul_le_mul_of_nonneg_right hexpL_le (Real.exp_pos _).le)
  have hlim_top : Filter.Tendsto
      (fun p : ℝ ↦ prefixAInftyNorm w * Real.exp (4 * M / (δ ^ 2 * (p - 1))))
      Filter.atTop (nhds (prefixAInftyNorm w)) := by
    have hden : Filter.Tendsto (fun p : ℝ ↦ δ ^ 2 * (p - 1)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop
        (sq_pos_of_pos hδ_pos)
    simpa using ((Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop hden)).const_mul (prefixAInftyNorm w)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (max p₀ (1 + 2 / δ))] with p hp
    exact (hbound p hp).1
  · filter_upwards [Filter.eventually_gt_atTop (max p₀ (1 + 2 / δ))] with p hp
    exact (hbound p hp).2

/-- Dyadic exponential spike weight: `exp (-k)` when `k = 2 ^ m` (`m ≥ 1`), and `1` elsewhere. -/
noncomputable def dyadicExpSpikeWeight (k : ℕ+) : ℝ :=
  if 2 ≤ (k : ℕ) ∧ (k : ℕ) = 2 ^ Nat.log 2 (k : ℕ) then Real.exp (-(k : ℝ)) else 1

/-- Definitional unfolding of `dyadicExpSpikeWeight`. -/
theorem dyadicExpSpikeWeight_def (k : ℕ+) :
    dyadicExpSpikeWeight k =
      if 2 ≤ (k : ℕ) ∧ (k : ℕ) = 2 ^ Nat.log 2 (k : ℕ) then Real.exp (-(k : ℝ)) else 1 := rfl

private theorem isDyadicPow_iff (k : ℕ+) :
    (2 ≤ (k : ℕ) ∧ (k : ℕ) = 2 ^ Nat.log 2 (k : ℕ)) ↔ ∃ m : ℕ, 1 ≤ m ∧ (k : ℕ) = 2 ^ m := by
  refine ⟨fun ⟨hk2, hk⟩ ↦ ⟨Nat.log 2 (k : ℕ), (by decide : 1 = Nat.log 2 2) ▸
      Nat.log_mono_right hk2, hk⟩, fun ⟨m, hm, hk⟩ ↦ ⟨?_, by rw [hk, Nat.log_pow Nat.one_lt_two]⟩⟩
  exact hk ▸ (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right zero_lt_two hm

/-- Evaluation of `dyadicExpSpikeWeight` at `2 ^ m` for `1 ≤ m`. -/
theorem dyadicExpSpikeWeight_two_pow {m : ℕ} (hm : 1 ≤ m) :
    dyadicExpSpikeWeight ⟨2 ^ m, pow_pos zero_lt_two m⟩ = Real.exp (-((2 ^ m : ℕ) : ℝ)) := by
  let k : ℕ+ := ⟨2 ^ m, pow_pos zero_lt_two m⟩
  change dyadicExpSpikeWeight k = Real.exp (-(k : ℝ))
  rw [dyadicExpSpikeWeight_def]; split_ifs with h
  · rfl
  · exact absurd ((isDyadicPow_iff k).mpr ⟨m, hm, rfl⟩) h

/-- Evaluation of `dyadicExpSpikeWeight` at odd positive integers `2 * j + 1`. -/
theorem dyadicExpSpikeWeight_of_odd (j : ℕ) :
    dyadicExpSpikeWeight ⟨2 * j + 1, Nat.succ_pos _⟩ = 1 := by
  let k : ℕ+ := ⟨2 * j + 1, Nat.succ_pos _⟩
  change dyadicExpSpikeWeight k = 1
  rw [dyadicExpSpikeWeight_def]; split_ifs with h
  · exfalso; obtain ⟨m, hm, heq⟩ := (isDyadicPow_iff k).mp h
    have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    change 2 * j + 1 = 2 ^ m at heq; rw [← heq] at h2; omega
  · rfl

/-- Strict positivity of `dyadicExpSpikeWeight`. -/
theorem isPositiveWeight_dyadicExpSpikeWeight : IsPositiveWeight dyadicExpSpikeWeight := fun k ↦ by
  rw [dyadicExpSpikeWeight_def]; split_ifs <;> [exact Real.exp_pos _; exact one_pos]

/-- Membership of `dyadicExpSpikeWeight` in `IsPrefixAInfty` with norm bound `≤ exp 2`. -/
theorem isPrefixAInfty_dyadicExpSpikeWeight_and_norm :
    IsPrefixAInfty dyadicExpSpikeWeight ∧ prefixAInftyNorm dyadicExpSpikeWeight ≤ Real.exp 2 := by
  refine prefixAInftyNorm_le_of_forall_le isPositiveWeight_dyadicExpSpikeWeight
    (Real.exp_pos 2).le fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (∑ k ∈ prefixInterval n, dyadicExpSpikeWeight k) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
      rw [dyadicExpSpikeWeight_def]; split_ifs
      · exact Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      · exact le_rfl).trans_eq (by rw [sum_const_prefixInterval, mul_one]))
  let S := (prefixInterval n).filter
    (fun k : ℕ+ ↦ 2 ≤ (k : ℕ) ∧ (k : ℕ) = 2 ^ Nat.log 2 (k : ℕ))
  let N : ℕ := Nat.log 2 (n : ℕ)
  let g : ℕ → ℕ+ := fun m ↦ ⟨2 ^ m, pow_pos zero_lt_two m⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    Nat.pow_right_injective (by norm_num) (congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab)
  have hS_sub : S ⊆ (Finset.Icc 1 N).map ⟨g, hg_inj⟩ := by
    intro k hk; rw [Finset.mem_filter, mem_prefixInterval, ← PNat.coe_le_coe] at hk
    obtain ⟨hkn, hk2, hklog⟩ := hk
    obtain ⟨m, hm, hkm⟩ := (isDyadicPow_iff k).mp ⟨hk2, hklog⟩
    exact Finset.mem_map.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm,
      Nat.le_log_of_pow_le Nat.one_lt_two (hkm ▸ hkn)⟩, Subtype.ext (by dsimp [g]; exact hkm.symm)⟩
  have hlog_sum : ∑ k ∈ prefixInterval n, Real.log (1 / dyadicExpSpikeWeight k) ≤ 2 * (n : ℝ) := by
    have hterm : ∀ k ∈ prefixInterval n, Real.log (1 / dyadicExpSpikeWeight k) =
        if 2 ≤ (k : ℕ) ∧ (k : ℕ) = 2 ^ Nat.log 2 (k : ℕ) then (k : ℝ) else 0 := fun k _ ↦ by
      rw [dyadicExpSpikeWeight_def]; split_ifs
      · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hmap : ∑ k ∈ (Finset.Icc 1 N).map ⟨g, hg_inj⟩, (k : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ m := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [g]; norm_cast
    have h2N : (2 : ℝ) ^ N ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 n.ne_zero
    have hgeom : ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ m ≤ 2 * (n : ℝ) := calc
      ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ m ≤ ∑ m ∈ Finset.range (N + 1), (2 : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun _ _ _ ↦ by positivity
      _ = 2 ^ (N + 1) - 1 := by rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (N + 1)]; norm_num
      _ ≤ 2 * (2 : ℝ) ^ N := by rw [pow_succ']; linarith
      _ ≤ 2 * (n : ℝ) := by linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
      (hmap ▸ hgeom)
  have h2 : Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / dyadicExpSpikeWeight k)) / (n : ℝ)) ≤
      Real.exp 2 := by rw [Real.exp_le_exp, div_le_iff₀ hn_pos]; exact hlog_sum
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)

/-- `dyadicExpSpikeWeight` belongs to `IsPrefixAInfty`. -/
theorem isPrefixAInfty_dyadicExpSpikeWeight : IsPrefixAInfty dyadicExpSpikeWeight :=
  isPrefixAInfty_dyadicExpSpikeWeight_and_norm.1

/-- `dyadicExpSpikeWeight` does not belong to `IsPrefixAp p` for any `1 < p`. -/
theorem not_isPrefixAp_dyadicExpSpikeWeight {p : ℝ} (hp : 1 < p) :
    ¬ IsPrefixAp p dyadicExpSpikeWeight := by
  intro hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let C : ℝ := prefixApNorm p dyadicExpSpikeWeight
  obtain ⟨N, hN⟩ := exists_nat_ge p
  let F : ℝ := ((Nat.factorial (N + 1) : ℕ) : ℝ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * F * C) 2)
  have hm1 : 1 ≤ m := by
    have : 2 < m := by exact_mod_cast (le_max_right (2 * F * C) 2).trans_lt hm
    omega
  let n : ℕ+ := ⟨2 ^ m, pow_pos zero_lt_two m⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  let f_odd : ℕ → ℕ+ := fun j ↦ ⟨2 * j + 1, Nat.succ_pos _⟩
  have hf_inj : Function.Injective f_odd := fun a b hab ↦ by
    have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab; dsimp [f_odd] at hval; omega
  have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  have hsub : (Finset.range (2 ^ (m - 1))).map ⟨f_odd, hf_inj⟩ ⊆ prefixInterval n := by
    intro k hk; obtain ⟨j, hj, hk_eq⟩ := Finset.mem_map.mp hk
    have hj_lt : j < 2 ^ (m - 1) := Finset.mem_range.mp hj
    have hjk : (k : ℕ) = 2 * j + 1 := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hk_eq.symm
    have hn_val : (n : ℕ) = 2 * 2 ^ (m - 1) := hpow2
    rw [mem_prefixInterval, ← PNat.coe_le_coe]; omega
  have hsum_odd : (2 ^ (m - 1) : ℝ) ≤ ∑ k ∈ prefixInterval n, dyadicExpSpikeWeight k := calc
    (2 ^ (m - 1) : ℝ) = ∑ _j ∈ Finset.range (2 ^ (m - 1)), (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j ∈ Finset.range (2 ^ (m - 1)), dyadicExpSpikeWeight (f_odd j) :=
      Finset.sum_congr rfl fun j _ ↦ (dyadicExpSpikeWeight_of_odd j).symm
    _ = ∑ k ∈ (Finset.range (2 ^ (m - 1))).map ⟨f_odd, hf_inj⟩, dyadicExpSpikeWeight k := by
      rw [Finset.sum_map]; rfl
    _ ≤ ∑ k ∈ prefixInterval n, dyadicExpSpikeWeight k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        isPositiveWeight_dyadicExpSpikeWeight.nonneg k
  have hpow_n : (n : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by
    simp only [n, PNat.mk_coe]; exact_mod_cast hpow2
  have h1 : (1 / 2 : ℝ) ≤ (∑ k ∈ prefixInterval n, dyadicExpSpikeWeight k) / (n : ℝ) := by
    rw [hpow_n, le_div_iff₀ (by positivity)]; linarith
  have hterm_n : Real.exp ((n : ℝ) / (p - 1)) ≤
      ∑ k ∈ prefixInterval n, (dyadicExpSpikeWeight k) ^ (-(1 / (p - 1))) := by
    have heq : (dyadicExpSpikeWeight n) ^ (-(1 / (p - 1))) = Real.exp ((n : ℝ) / (p - 1)) := by
      dsimp [n]; rw [dyadicExpSpikeWeight_two_pow hm1, ← Real.exp_mul]; congr 1; simp; ring
    exact heq ▸ Finset.single_le_sum (f := fun k ↦ (dyadicExpSpikeWeight k) ^ (-(1 / (p - 1))))
      (fun k _ ↦ Real.rpow_nonneg (isPositiveWeight_dyadicExpSpikeWeight.nonneg k) _)
      (self_mem_prefixInterval n)
  have h2 : Real.exp (n : ℝ) / (n : ℝ) ^ (p - 1) ≤
      ((∑ k ∈ prefixInterval n,
        (dyadicExpSpikeWeight k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1) := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hterm_n hn_pos.le) hp1.le
    rwa [Real.div_rpow (Real.exp_pos _).le hn_pos.le, ← Real.exp_mul,
      div_mul_cancel₀ _ hp1.ne'] at hpow
  have hprod : (1 / 2 : ℝ) * (Real.exp (n : ℝ) / (n : ℝ) ^ (p - 1)) ≤ C :=
    (mul_le_mul h1 h2 (by positivity) (div_nonneg
      (isPositiveWeight_dyadicExpSpikeWeight.sum_prefixInterval_nonneg n) hn_pos.le)).trans
      (hw.pairing_le_norm hp n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    simp only [n, PNat.mk_coe]; exact_mod_cast Nat.one_le_pow m 2 zero_lt_two
  have hdiv1 : (n : ℝ) / F ≤ Real.exp (n : ℝ) / (n : ℝ) ^ (N : ℝ) := by
    have hsum_exp : (n : ℝ) ^ (N + 1) / F ≤ Real.exp (n : ℝ) :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))).trans
        (Real.sum_le_exp_of_nonneg hn_pos.le (N + 2))
    rw [div_le_div_iff₀ hF_pos (Real.rpow_pos_of_pos hn_pos _), mul_comm (n : ℝ),
      Real.rpow_natCast, ← pow_succ]
    exact (div_le_iff₀ hF_pos).mp hsum_exp
  have hn_div : (n : ℝ) / (2 * F) ≤ C := calc
    (n : ℝ) / (2 * F) = (1 / 2 : ℝ) * ((n : ℝ) / F) := by ring
    _ ≤ (1 / 2 : ℝ) * (Real.exp (n : ℝ) / (n : ℝ) ^ (N : ℝ)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (Real.exp (n : ℝ) / (n : ℝ) ^ (p - 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))) (by norm_num)
    _ ≤ C := hprod
  have hn_le_K : (n : ℝ) ≤ 2 * F * C :=
    ((div_le_iff₀ (by positivity)).mp hn_div).trans_eq (by ring)
  have hm_lt_n : (m : ℝ) < (n : ℝ) := by
    simp only [n, PNat.mk_coe]; exact_mod_cast Nat.lt_pow_self Nat.one_lt_two
  linarith [(le_max_left (2 * F * C) 2).trans_lt hm]

/-- Counterexample showing `IsPrefixAInfty` is strictly larger than `⋃_{p > 1} IsPrefixAp p`
for discrete prefix weights on `ℕ+`. -/
theorem counterexample_theorem3_5_part3 :
    IsPrefixAInfty dyadicExpSpikeWeight ∧ ∀ p : ℝ, 1 < p → ¬ IsPrefixAp p dyadicExpSpikeWeight :=
  ⟨isPrefixAInfty_dyadicExpSpikeWeight, fun _ hp ↦ not_isPrefixAp_dyadicExpSpikeWeight hp⟩

end Papers.arxiv_2304_14250
