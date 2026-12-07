/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v3),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00452.PortfolioOptimization

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv

/-!
# $f$-Divergence Generators and Fenchel Conjugates (Tables 1 & 2)

This module formalizes the $f$-divergence generators of Section 2 Table 1, their exact
$[0, \infty)$-restricted Fenchel conjugates of Table 2 (including boundary clamping and domain
endpoints on all `t : ℝ`), and the linear-shift conjugate sign witness of Rui Ding, *"f-Betas
and Portfolio Optimization with f-Divergence induced Risk Measures"* (`arXiv:2302.00452v3`).
Entropic Value-at-Risk lives in `Papers.arxiv_2302_00452.DivergenceEVaR` and Table 1 / Section 5
divergence bridges live in `Papers.arxiv_2302_00452.DivergenceBounds`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_00452

/-! ### Section 2 Tables 1 & 2: Extended-real generators on $[0, \infty)$ and exact conjugates -/

/-- Total Variation generator $\phi_{\mathrm{TV}}(u) = \frac{1}{2}|u - 1|$ on $[0, \infty)$ (`⊤`
on $(-\infty, 0)$). -/
noncomputable def tvGen (u : ℝ) : EReal :=
  if u < 0 then ⊤ else ((|u - 1| / 2 : ℝ) : EReal)

/-- Pointwise evaluation of `tvGen`. -/
@[simp, grind =]
lemma tvGen_apply (u : ℝ) :
    tvGen u = if u < 0 then ⊤ else ((|u - 1| / 2 : ℝ) : EReal) := by rfl

/-- Kullback--Leibler generator $\phi_{\mathrm{KL}}(u) = u \log u$ on $(0, \infty)$ (`0` at `0`,
`⊤` on $(-\infty, 0)$). -/
noncomputable def klGen (u : ℝ) : EReal :=
  if u < 0 then ⊤ else ((u * Real.log u : ℝ) : EReal)

/-- Pointwise evaluation of `klGen`. -/
@[simp, grind =]
lemma klGen_apply (u : ℝ) :
    klGen u = if u < 0 then ⊤ else ((u * Real.log u : ℝ) : EReal) := by rfl

/-- Reverse Kullback--Leibler generator $\phi_{\mathrm{RKL}}(u) = -\log u$ on $(0, \infty)$ (`⊤`
on $(-\infty, 0]$). -/
noncomputable def revKlGen (u : ℝ) : EReal :=
  if u ≤ 0 then ⊤ else ((-Real.log u : ℝ) : EReal)

/-- Pointwise evaluation of `revKlGen`. -/
@[simp, grind =]
lemma revKlGen_apply (u : ℝ) :
    revKlGen u = if u ≤ 0 then ⊤ else ((-Real.log u : ℝ) : EReal) := by rfl

/-- Pearson $\chi^2$ generator $\phi_{\chi^2}(u) = (u - 1)^2$ on $[0, \infty)$ (`⊤` on
$(-\infty, 0)$). -/
noncomputable def pearsonChiSqGen (u : ℝ) : EReal :=
  if u < 0 then ⊤ else (((u - 1) ^ 2 : ℝ) : EReal)

/-- Pointwise evaluation of `pearsonChiSqGen`. -/
@[simp, grind =]
lemma pearsonChiSqGen_apply (u : ℝ) :
    pearsonChiSqGen u = if u < 0 then ⊤ else (((u - 1) ^ 2 : ℝ) : EReal) := by rfl

/-- Neyman $\chi^2$ generator $\phi_{\mathrm{N}\chi^2}(u) = \frac{(u - 1)^2}{u}$ on $(0, \infty)$
(`⊤` on $(-\infty, 0]$). -/
noncomputable def neymanChiSqGen (u : ℝ) : EReal :=
  if u ≤ 0 then ⊤ else ((((u - 1) ^ 2 / u) : ℝ) : EReal)

/-- Pointwise evaluation of `neymanChiSqGen`. -/
@[simp, grind =]
lemma neymanChiSqGen_apply (u : ℝ) :
    neymanChiSqGen u = if u ≤ 0 then ⊤ else ((((u - 1) ^ 2 / u) : ℝ) : EReal) := by rfl

/-- Unnormalized Squared Hellinger generator $\phi_{H^2,\mathrm{tab}}(u) = (\sqrt{u} - 1)^2$ on
$[0, \infty)$ (`⊤` on $(-\infty, 0)$), equal to twice `hellingerHalfGen`. -/
noncomputable def hellingerTableGen (u : ℝ) : EReal :=
  if u < 0 then ⊤ else (((Real.sqrt u - 1) ^ 2 : ℝ) : EReal)

/-- Pointwise evaluation of `hellingerTableGen`. -/
@[simp, grind =]
lemma hellingerTableGen_apply (u : ℝ) :
    hellingerTableGen u = if u < 0 then ⊤ else (((Real.sqrt u - 1) ^ 2 : ℝ) : EReal) := by rfl

/-- Jensen--Shannon generator $\phi_{\mathrm{JS}}(u) = -(u + 1)\log\frac{1 + u}{2} + u\log u$ on
$[0, \infty)$ (`⊤` on $(-\infty, 0)$). -/
noncomputable def jensenShannonGen (u : ℝ) : EReal :=
  if u < 0 then ⊤
  else ((-(u + 1) * Real.log ((1 + u) / 2) + u * Real.log u : ℝ) : EReal)

/-- Pointwise evaluation of `jensenShannonGen`. -/
@[simp, grind =]
lemma jensenShannonGen_apply (u : ℝ) :
    jensenShannonGen u =
      if u < 0 then ⊤
      else ((-(u + 1) * Real.log ((1 + u) / 2) + u * Real.log u : ℝ) : EReal) := by rfl

/-- $\alpha$-Divergence generator ($\alpha \notin \{0, 1\}$)
$\phi_\alpha(u) = \frac{1}{\alpha(\alpha - 1)}(u^\alpha - 1 - \alpha(u - 1))$ on $(0, \infty)$,
extended to $\frac{1}{\alpha}$ at $u = 0$ when $\alpha > 0$ and `⊤` when $\alpha < 0$. -/
noncomputable def alphaDivGen (α u : ℝ) : EReal :=
  if u < 0 then ⊤
  else if u = 0 then
    if 0 < α then ((1 / α : ℝ) : EReal) else ⊤
  else (((u ^ α - 1 - α * (u - 1)) / (α * (α - 1)) : ℝ) : EReal)

/-- Pointwise evaluation of `alphaDivGen`. -/
@[simp, grind =]
lemma alphaDivGen_apply (α u : ℝ) :
    alphaDivGen α u =
      if u < 0 then ⊤
      else if u = 0 then
        if 0 < α then ((1 / α : ℝ) : EReal) else ⊤
      else (((u ^ α - 1 - α * (u - 1)) / (α * (α - 1)) : ℝ) : EReal) := by rfl

/-- Every standard $f$-divergence generator in Table 1 vanishes at `1` (`α ∉ {0, 1}`). -/
theorem table1_generators_at_one {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    tvGen 1 = 0 ∧ klGen 1 = 0 ∧ revKlGen 1 = 0 ∧ pearsonChiSqGen 1 = 0 ∧
      neymanChiSqGen 1 = 0 ∧ hellingerTableGen 1 = 0 ∧ hellingerHalfGen 1 = 0 ∧
      jensenShannonGen 1 = 0 ∧ alphaDivGen α 1 = 0 := by
  refine ⟨by simp [tvGen], by simp [klGen], by simp [revKlGen], by simp [pearsonChiSqGen],
    by simp [neymanChiSqGen], by simp [hellingerTableGen], by simp [hellingerHalfGen_apply],
    by simp [jensenShannonGen], ?_⟩
  rw [alphaDivGen_apply, ite_eq_right (by norm_num), ite_eq_right one_ne_zero, Real.one_rpow,
    show (1 - 1 - α * (1 - 1) : ℝ) = 0 * (α * (α - 1)) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero hα0 (sub_ne_zero.mpr hα1)), EReal.coe_zero]

/-- **Fenchel Conjugate — Total Variation**: on $[-1/2, 1/2]$, `divConjugate tvGen t = t`; for
$t < -1/2$ the $[0, \infty)$-domain clamps the conjugate at $-1/2$, and for $t > 1/2$ it is `⊤`. -/
theorem divConjugate_tvGen (t : ℝ) :
    divConjugate tvGen t =
      if 1 / 2 < t then ⊤ else ((max t (-1 / 2) : ℝ) : EReal) := by
  by_cases ht : 1 / 2 < t
  · simp only [ht, ↓reduceIte, EReal.eq_top_iff_forall_lt]
    intro M
    have hd : 0 < t - 1 / 2 := sub_pos.mpr ht
    set z : ℝ := max 1 ((|M| + 2) / (t - 1 / 2))
    have hz1 : 1 ≤ z := le_max_left _ _
    have hz_nn : ¬ z < 0 := not_lt.mpr (by linarith)
    have hsub := sub_le_divConjugate tvGen z t
    have hval : ((z * t : ℝ) : EReal) - tvGen z = ((z * (t - 1 / 2) + 1 / 2 : ℝ) : EReal) := by
      simp only [tvGen, hz_nn, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hz1), ← EReal.coe_sub]
      congr 1; ring
    have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((|M| + 2) / (t - 1 / 2))) hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at hm
    have hgt : M < z * (t - 1 / 2) + 1 / 2 := by linarith [le_abs_self M]
    exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le (hval ▸ hsub)
  · simp only [ht, ↓reduceIte]
    have ht_le : t ≤ 1 / 2 := not_lt.mp ht
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]
      intro z
      by_cases hz : z < 0
      · simp [tvGen, hz]
      · have hz0 : 0 ≤ z := not_lt.mp hz
        simp only [tvGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        by_cases hz1 : z ≤ 1
        · rw [abs_of_nonpos (sub_nonpos.mpr hz1)]
          by_cases ht_low : -1 / 2 ≤ t
          · rw [max_eq_left ht_low]; nlinarith
          · rw [max_eq_right (not_le.mp ht_low).le]; nlinarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hz1).le)]
          by_cases ht_low : -1 / 2 ≤ t
          · rw [max_eq_left ht_low]; nlinarith
          · rw [max_eq_right (not_le.mp ht_low).le]; nlinarith
    · by_cases ht_low : -1 / 2 ≤ t
      · rw [max_eq_left ht_low]; exact id_le_divConjugate (by simp [tvGen]) t
      · rw [max_eq_right (not_le.mp ht_low).le]
        have hsub := sub_le_divConjugate tvGen 0 t
        have h0 : ((0 * t : ℝ) : EReal) - tvGen 0 = ((-1 / 2 : ℝ) : EReal) := by
          simp only [tvGen, lt_irrefl, ↓reduceIte, zero_mul, ← EReal.coe_sub]; congr 1; norm_num
        rwa [h0] at hsub

/-- **Fenchel Conjugate — Kullback--Leibler**: `divConjugate klGen t = exp (t - 1)`. -/
theorem divConjugate_klGen (t : ℝ) :
    divConjugate klGen t = ((Real.exp (t - 1) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [divConjugate_le_iff]
    intro z
    by_cases hz : z < 0
    · simp [klGen, hz]
    · rcases (not_lt.mp hz).eq_or_lt with rfl | hz_pos
      · simp only [klGen, lt_irrefl, ↓reduceIte, zero_mul, EReal.coe_zero, sub_zero]
        exact EReal.coe_nonneg.mpr (Real.exp_pos _).le
      · simp only [klGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        set y := Real.exp (t - 1)
        have hy : 0 < y := Real.exp_pos _
        have h := Real.add_one_le_exp (Real.log (y / z))
        rw [Real.exp_log (div_pos hy hz_pos), Real.log_div hy.ne' hz_pos.ne', Real.log_exp] at h
        have hm := mul_le_mul_of_nonneg_left h hz_pos.le
        have hcancel : z * (y / z) = y := mul_div_cancel₀ y hz_pos.ne'
        nlinarith
  · set z := Real.exp (t - 1)
    have hz_nn : ¬ z < 0 := not_lt.mpr (Real.exp_pos _).le
    have hsub := sub_le_divConjugate klGen z t
    have hval : ((z * t : ℝ) : EReal) - klGen z = (z : EReal) := by
      simp only [klGen, hz_nn, ↓reduceIte, ← EReal.coe_sub]
      congr 1; dsimp [z]; rw [Real.log_exp]; ring
    rwa [hval] at hsub

/-- **Fenchel Conjugate — Reverse Kullback--Leibler**: `-1 - log (-t)` for `t < 0` and `⊤` for
`t ≥ 0`. -/
theorem divConjugate_revKlGen (t : ℝ) :
    divConjugate revKlGen t =
      if t < 0 then ((-1 - Real.log (-t) : ℝ) : EReal) else ⊤ := by
  by_cases ht : t < 0
  · simp only [ht, ↓reduceIte]
    have hnt_pos : 0 < -t := neg_pos.mpr ht
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]
      intro z
      by_cases hz : z ≤ 0
      · simp [revKlGen, hz]
      · have hz_pos : 0 < z := not_le.mp hz
        simp only [revKlGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have h := Real.log_le_sub_one_of_pos (mul_pos hz_pos hnt_pos)
        rw [Real.log_mul hz_pos.ne' hnt_pos.ne'] at h; linarith
    · set z := (-t)⁻¹
      have hz_nle : ¬ z ≤ 0 := not_le.mpr (inv_pos.mpr hnt_pos)
      have hsub := sub_le_divConjugate revKlGen z t
      have hzt : z * t = -1 := by dsimp [z]; field_simp [ht.ne]
      have hval : ((z * t : ℝ) : EReal) - revKlGen z = ((-1 - Real.log (-t) : ℝ) : EReal) := by
        simp only [revKlGen, hz_nle, ↓reduceIte, ← EReal.coe_sub]
        congr 1; rw [hzt]; dsimp [z]; rw [Real.log_inv]; ring
      rwa [hval] at hsub
  · simp only [ht, ↓reduceIte, EReal.eq_top_iff_forall_lt]
    intro M
    have ht_nn : 0 ≤ t := not_lt.mp ht
    set z := Real.exp (|M| + 1)
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_nle : ¬ z ≤ 0 := not_le.mpr hz_pos
    have hsub := sub_le_divConjugate revKlGen z t
    have hzt_nn : 0 ≤ z * t := mul_nonneg hz_pos.le ht_nn
    have hval : M < z * t - (-Real.log z) := by
      have hlogz : Real.log z = |M| + 1 := Real.log_exp _
      linarith [le_abs_self M]
    exact (EReal.coe_lt_coe_iff.mpr hval).trans_le
      (by simpa only [revKlGen, hz_nle, ↓reduceIte, ← EReal.coe_sub] using hsub)

/-- **Fenchel Conjugate — Pearson $\chi^2$**: `t^2 / 4 + t` for $t \ge -2$ and `-1` for $t < -2$
(clamped at $z = 0$ of $\mathrm{dom}(\phi) = [0, \infty)$). -/
theorem divConjugate_pearsonChiSqGen (t : ℝ) :
    divConjugate pearsonChiSqGen t =
      if -2 ≤ t then (((t ^ 2 / 4 + t) : ℝ) : EReal) else (-1 : EReal) := by
  by_cases ht : -2 ≤ t
  · simp only [ht, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]
      intro z
      by_cases hz : z < 0
      · simp [pearsonChiSqGen, hz]
      · simp only [pearsonChiSqGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg (z - (1 + t / 2))]
    · set z := 1 + t / 2
      have hz_nn : ¬ z < 0 := not_lt.mpr (by dsimp [z]; linarith)
      have hsub := sub_le_divConjugate pearsonChiSqGen z t
      simpa only [pearsonChiSqGen, hz_nn, ↓reduceIte, ← EReal.coe_sub,
        show z * t - (z - 1) ^ 2 = t ^ 2 / 4 + t by dsimp [z]; ring] using hsub
  · simp only [ht, ↓reduceIte]
    have ht_lt : t < -2 := not_le.mp ht
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]
      intro z
      by_cases hz : z < 0
      · simp [pearsonChiSqGen, hz]
      · have hz0 : 0 ≤ z := not_lt.mp hz
        simp only [pearsonChiSqGen, hz, ↓reduceIte, ← EReal.coe_sub]
        change ((z * t - (z - 1) ^ 2 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff]; nlinarith [sq_nonneg z]
    · simpa [pearsonChiSqGen] using sub_le_divConjugate pearsonChiSqGen 0 t

/-- **Fenchel Conjugate — Neyman $\chi^2$**: `2 - 2√(1 - t)` for $t \le 1$ (`2` at $t = 1$) and
`⊤` for $t > 1$. -/
theorem divConjugate_neymanChiSqGen (t : ℝ) :
    divConjugate neymanChiSqGen t =
      if t ≤ 1 then (((2 - 2 * Real.sqrt (1 - t)) : ℝ) : EReal) else ⊤ := by
  by_cases ht : t ≤ 1
  · simp only [ht, ↓reduceIte]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]
      intro z
      by_cases hz : z ≤ 0
      · simp [neymanChiSqGen, hz]
      · have hz_pos : 0 < z := not_le.mp hz
        simp only [neymanChiSqGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hid : 2 - 2 * Real.sqrt (1 - t) - (z * t - (z - 1) ^ 2 / z) =
            (z * Real.sqrt (1 - t) - 1) ^ 2 / z := by
          field_simp [hz_pos.ne']; nlinarith [Real.sq_sqrt h1t]
        linarith [div_nonneg (sq_nonneg (z * Real.sqrt (1 - t) - 1)) hz_pos.le]
    · rcases ht.eq_or_lt with rfl | ht_lt
      · simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero]
        by_contra hlt
        push Not at hlt
        rcases eq_or_ne (divConjugate neymanChiSqGen 1) ⊥ with hbot | hnbot
        · have hsub1 := sub_le_divConjugate neymanChiSqGen 1 1
          rw [hbot] at hsub1
          have h10 : ((1 * 1 : ℝ) : EReal) - neymanChiSqGen 1 = (1 : EReal) := by
            simp [neymanChiSqGen, not_le.mpr zero_lt_one]
          rw [h10] at hsub1; exact not_lt_of_ge hsub1 (EReal.bot_lt_coe 1)
        · have htop : divConjugate neymanChiSqGen 1 ≠ ⊤ := (hlt.trans_le le_top).ne
          set b := (divConjugate neymanChiSqGen 1).toReal
          have hb_eq : (b : EReal) = divConjugate neymanChiSqGen 1 := EReal.coe_toReal htop hnbot
          rw [← hb_eq, EReal.coe_lt_coe_iff] at hlt
          set ε := 2 - b
          have hε : 0 < ε := sub_pos.mpr hlt
          set z := max 1 (2 / ε)
          have hz_pos : 0 < z := by positivity
          have hz_nle : ¬ z ≤ 0 := not_le.mpr hz_pos
          have hsub := sub_le_divConjugate neymanChiSqGen z 1
          rw [← hb_eq] at hsub
          simp only [neymanChiSqGen, hz_nle, ↓reduceIte, mul_one, ← EReal.coe_sub,
            EReal.coe_le_coe_iff] at hsub
          have hval : z - (z - 1) ^ 2 / z = 2 - 1 / z := by field_simp [hz_pos.ne']; ring
          have hinv : 1 / z ≤ ε / 2 := by
            have := one_div_le_one_div_of_le (by positivity : 0 < 2 / ε) (le_max_right 1 (2 / ε))
            rwa [one_div_div] at this
          linarith
      · have h1t_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht_lt)
        set z := (Real.sqrt (1 - t))⁻¹
        have hz_nle : ¬ z ≤ 0 := not_le.mpr (inv_pos.mpr h1t_pos)
        have hsub := sub_le_divConjugate neymanChiSqGen z t
        have hval : z * t - (z - 1) ^ 2 / z = 2 - 2 * Real.sqrt (1 - t) := by
          dsimp [z]; have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t
          field_simp [h1t_pos.ne']; nlinarith
        simpa only [neymanChiSqGen, hz_nle, ↓reduceIte, ← EReal.coe_sub, hval] using hsub
  · simp only [ht, ↓reduceIte, EReal.eq_top_iff_forall_lt]
    intro M
    have ht1 : 0 < t - 1 := sub_pos.mpr (not_le.mp ht)
    set z := max 1 ((|M| + 2) / (t - 1))
    have hz_pos : 0 < z := by positivity
    have hz_nle : ¬ z ≤ 0 := not_le.mpr hz_pos
    have hsub := sub_le_divConjugate neymanChiSqGen z t
    have hval : z * t - (z - 1) ^ 2 / z = z * (t - 1) + 2 - 1 / z := by
      field_simp [hz_pos.ne']; ring
    have hinv_le : 1 / z ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) hz_pos.le
    have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((|M| + 2) / (t - 1))) ht1.le
    rw [div_mul_cancel₀ _ ht1.ne'] at hm
    have hgt : M < z * t - (z - 1) ^ 2 / z := by linarith [le_abs_self M]
    exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le
      (by simpa only [neymanChiSqGen, hz_nle, ↓reduceIte, ← EReal.coe_sub] using hsub)

/-- **Fenchel Conjugate — Unnormalized Squared Hellinger**: `t / (1 - t)` for $t < 1$ and `⊤`
for $t \ge 1$. -/
theorem divConjugate_hellingerTableGen (t : ℝ) :
    divConjugate hellingerTableGen t =
      if t < 1 then (((t / (1 - t)) : ℝ) : EReal) else ⊤ := by
  by_cases ht : t < 1
  · simp only [ht, ↓reduceIte]
    have h1t : 0 < 1 - t := sub_pos.mpr ht
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]
      intro z
      by_cases hz : z < 0
      · simp [hellingerTableGen, hz]
      · have hz0 : 0 ≤ z := not_lt.mp hz
        simp only [hellingerTableGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        set s := Real.sqrt z
        have hid : t / (1 - t) - (z * t - (s - 1) ^ 2) = ((1 - t) * s - 1) ^ 2 / (1 - t) := by
          rw [← Real.sq_sqrt hz0]; field_simp [h1t.ne']; ring
        linarith [div_nonneg (sq_nonneg ((1 - t) * s - 1)) h1t.le]
    · have hz_nn : ¬ ((1 - t) ^ 2)⁻¹ < 0 := not_lt.mpr (by positivity)
      have hsub := sub_le_divConjugate hellingerTableGen ((1 - t) ^ 2)⁻¹ t
      have hsqrt : Real.sqrt ((1 - t) ^ 2)⁻¹ = (1 - t)⁻¹ := by
        rw [Real.sqrt_inv, Real.sqrt_sq h1t.le]
      have hval : ((1 - t) ^ 2)⁻¹ * t - (Real.sqrt ((1 - t) ^ 2)⁻¹ - 1) ^ 2 = t / (1 - t) := by
        rw [hsqrt]; field_simp [h1t.ne']; ring
      simpa only [hellingerTableGen, hz_nn, ↓reduceIte, ← EReal.coe_sub, hval] using hsub
  · simp only [ht, ↓reduceIte, EReal.eq_top_iff_forall_lt]
    intro M
    have ht1 : 1 ≤ t := not_lt.mp ht
    set s := max 2 (|M| + 2)
    have hs_pos : 0 < s := by positivity
    set z := s ^ 2
    have hz_nn : ¬ z < 0 := not_lt.mpr (sq_nonneg s)
    have hsub := sub_le_divConjugate hellingerTableGen z t
    have hzt : s ^ 2 ≤ z * t := by dsimp [z]; nlinarith [sq_nonneg s]
    have hgt : M < z * t - (Real.sqrt z - 1) ^ 2 := by
      rw [Real.sqrt_sq hs_pos.le]; have hs_ge : |M| + 2 ≤ s := le_max_right _ _
      nlinarith [le_abs_self M]
    exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le
      (by simpa only [hellingerTableGen, hz_nn, ↓reduceIte, ← EReal.coe_sub] using hsub)

/-- **Fenchel Conjugate — Half-Normalized Squared Hellinger**: `t / (1 - 2 * t)` for $t < 1/2$
and `⊤` for $t \ge 1/2$. -/
theorem divConjugate_hellingerHalfGen (t : ℝ) :
    divConjugate hellingerHalfGen t =
      if t < 1 / 2 then (((t / (1 - 2 * t)) : ℝ) : EReal) else ⊤ := by
  have hscale : divConjugate hellingerHalfGen t =
      ((1 / 2 : ℝ) : EReal) * divConjugate hellingerTableGen (2 * t) := by
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]; intro z
      by_cases hz : z < 0
      · simp [hellingerHalfGen_apply, hz]
      · have hsub := sub_le_divConjugate hellingerTableGen z (2 * t)
        simp only [hellingerTableGen, hellingerHalfGen_apply, hz, ↓reduceIte, ← EReal.coe_sub]
          at hsub ⊢
        have hm := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : EReal) ≤ ((1/2 : ℝ) : EReal))
        rwa [← EReal.coe_mul, show (1 / 2 : ℝ) * (z * (2 * t) - (Real.sqrt z - 1) ^ 2) =
          z * t - (Real.sqrt z - 1) ^ 2 / 2 by ring] at hm
    · have hle2 : divConjugate hellingerTableGen (2 * t) ≤
          ((2 : ℝ) : EReal) * divConjugate hellingerHalfGen t := by
        rw [divConjugate_le_iff]; intro z
        by_cases hz : z < 0
        · simp [hellingerTableGen, hz]
        · have hsub := sub_le_divConjugate hellingerHalfGen z t
          simp only [hellingerTableGen, hellingerHalfGen_apply, hz, ↓reduceIte, ← EReal.coe_sub]
            at hsub ⊢
          have hm := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : EReal) ≤ ((2 : ℝ) : EReal))
          rwa [← EReal.coe_mul, show (2 : ℝ) * (z * t - (Real.sqrt z - 1) ^ 2 / 2) =
            z * (2 * t) - (Real.sqrt z - 1) ^ 2 by ring] at hm
      have hm := mul_le_mul_of_nonneg_left hle2 (by norm_num : (0 : EReal) ≤ ((1/2 : ℝ) : EReal))
      rwa [← mul_assoc, ← EReal.coe_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, EReal.coe_one,
        one_mul] at hm
  rw [hscale, divConjugate_hellingerTableGen]
  by_cases ht : t < 1 / 2
  · have h2t : 2 * t < 1 := by linarith
    simp only [ht, h2t, ↓reduceIte, ← EReal.coe_mul]; congr 1; ring
  · have h2t : ¬ 2 * t < 1 := by linarith
    simp only [ht, h2t, ↓reduceIte, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- **Fenchel Conjugate — Jensen--Shannon**: `-log (2 - exp t)` for $t < \log 2$ and `⊤` for
$t \ge \log 2$. -/
theorem divConjugate_jensenShannonGen (t : ℝ) :
    divConjugate jensenShannonGen t =
      if t < Real.log 2 then ((-Real.log (2 - Real.exp t) : ℝ) : EReal) else ⊤ := by
  by_cases ht : t < Real.log 2
  · simp only [ht, ↓reduceIte]
    have hexp_lt : Real.exp t < 2 := by
      simpa only [Real.exp_log (by positivity : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ht
    have h2e : 0 < 2 - Real.exp t := sub_pos.mpr hexp_lt
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]; intro z
      by_cases hz : z < 0
      · simp [jensenShannonGen, hz]
      · rcases (not_lt.mp hz).eq_or_lt with rfl | hz_pos
        · simp only [jensenShannonGen, lt_irrefl, ↓reduceIte, zero_mul, zero_add, add_zero,
            ← EReal.coe_sub, EReal.coe_le_coe_iff]
          have hle := Real.log_le_log h2e (by linarith [Real.exp_pos t] : 2 - Real.exp t ≤ 2)
          have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
          linarith
        · simp only [jensenShannonGen, hz, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          set p1 : ℝ := z / (1 + z); set p2 : ℝ := 1 / (1 + z)
          set q1 : ℝ := Real.exp t / 2; set q2 : ℝ := (2 - Real.exp t) / 2
          have hz1_pos : 0 < 1 + z := by linarith
          have hp1 : 0 < p1 := div_pos hz_pos hz1_pos
          have hp2 : 0 < p2 := div_pos one_pos hz1_pos
          have hq1 : 0 < q1 := div_pos (Real.exp_pos t) two_pos
          have hq2 : 0 < q2 := div_pos h2e two_pos
          have hkl1 := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hq1 hp1)) hp1.le
          have hkl2 := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hq2 hp2)) hp2.le
          have hsum_one : p1 * (q1 / p1 - 1) + p2 * (q2 / p2 - 1) = 0 := by
            rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp1.ne', mul_div_cancel₀ _ hp2.ne']
            dsimp [p1, p2, q1, q2]; field_simp [hz1_pos.ne']; ring
          have hm := mul_le_mul_of_nonneg_left
            (by linarith : p1 * Real.log (q1 / p1) + p2 * Real.log (q2 / p2) ≤ 0) hz1_pos.le
          rw [mul_zero] at hm
          have hexpand : (1 + z) * (p1 * Real.log (q1 / p1) + p2 * Real.log (q2 / p2)) =
              z * t - (-(z + 1) * Real.log ((1 + z) / 2) + z * Real.log z) +
                Real.log (2 - Real.exp t) := by
            dsimp [p1, p2, q1, q2]
            have hp1c : (1 + z) * (z / (1 + z) * Real.log (Real.exp t / 2 / (z / (1 + z)))) =
                z * Real.log (Real.exp t / 2 / (z / (1 + z))) := by field_simp [hz1_pos.ne']
            have hp2c : (1 + z) * (1 / (1 + z) * Real.log ((2 - Real.exp t) / 2 / (1 / (1 + z)))) =
                Real.log ((2 - Real.exp t) / 2 / (1 / (1 + z))) := by field_simp [hz1_pos.ne']
            rw [mul_add, hp1c, hp2c, Real.log_div hq1.ne' hp1.ne',
              Real.log_div (Real.exp_pos t).ne' two_ne_zero, Real.log_exp,
              Real.log_div hz_pos.ne' hz1_pos.ne', Real.log_div hq2.ne' hp2.ne',
              Real.log_div h2e.ne' two_ne_zero, Real.log_div one_ne_zero hz1_pos.ne',
              Real.log_one, Real.log_div hz1_pos.ne' two_ne_zero]
            ring
          linarith
    · set z := Real.exp t / (2 - Real.exp t)
      have hz_nn : ¬ z < 0 := not_lt.mpr (div_pos (Real.exp_pos t) h2e).le
      have hsub := sub_le_divConjugate jensenShannonGen z t
      have h1z : (1 + z) / 2 = (2 - Real.exp t)⁻¹ := by dsimp [z]; field_simp [h2e.ne']; ring
      have hval : z * t - (-(z + 1) * Real.log ((1 + z) / 2) + z * Real.log z) =
          -Real.log (2 - Real.exp t) := by
        rw [h1z, Real.log_inv, Real.log_div (Real.exp_pos t).ne' h2e.ne', Real.log_exp]
        dsimp [z]; field_simp [h2e.ne']; ring
      simpa only [jensenShannonGen, hz_nn, ↓reduceIte, ← EReal.coe_sub, hval] using hsub
  · simp only [ht, ↓reduceIte, EReal.eq_top_iff_forall_lt]
    intro M
    have ht_ge : Real.log 2 ≤ t := not_lt.mp ht
    set z := Real.exp (|M| + 2)
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_nn : ¬ z < 0 := not_lt.mpr hz_pos.le
    have hsub := sub_le_divConjugate jensenShannonGen z t
    have hlog_mono : Real.log z < Real.log (1 + z) := Real.log_lt_log hz_pos (by linarith)
    have hdiff : z * t - (-(z + 1) * Real.log ((1 + z) / 2) + z * Real.log z) =
        z * (t - Real.log 2) + z * (Real.log (1 + z) - Real.log z) +
          Real.log (1 + z) - Real.log 2 := by
      rw [Real.log_div (by positivity) two_ne_zero]; ring
    have hlog1z : |M| + 2 < Real.log (1 + z) := by simpa [z, Real.log_exp] using hlog_mono
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hgt : M < z * t - (-(z + 1) * Real.log ((1 + z) / 2) + z * Real.log z) := by
      rw [hdiff]
      have h1 : 0 ≤ z * (t - Real.log 2) := mul_nonneg hz_pos.le (sub_nonneg.mpr ht_ge)
      have h2 : 0 ≤ z * (Real.log (1 + z) - Real.log z) :=
        mul_nonneg hz_pos.le (sub_nonneg.mpr hlog_mono.le)
      linarith [le_abs_self M]
    exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le
      (by simpa only [jensenShannonGen, hz_nn, ↓reduceIte, ← EReal.coe_sub] using hsub)

private lemma young_alpha_ineq {α u w : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hu : 0 < u) (hw : 0 < w) :
    u * w / (α - 1) ≤ u ^ α / (α * (α - 1)) + w ^ (α / (α - 1)) / α := by
  have hexp_pos : 0 < u ^ α / w ^ (α / (α - 1)) :=
    div_pos (Real.rpow_pos_of_pos hu α) (Real.rpow_pos_of_pos hw _)
  have hlog : Real.log (u ^ α / w ^ (α / (α - 1))) = α * Real.log (u / w ^ (1 / (α - 1))) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hu α).ne' (Real.rpow_pos_of_pos hw _).ne',
      Real.log_rpow hu, Real.log_rpow hw, Real.log_div hu.ne' (Real.rpow_pos_of_pos hw _).ne',
      Real.log_rpow hw]; ring
  set s := Real.log (u / w ^ (1 / (α - 1)))
  have hs_exp : Real.exp s = u / w ^ (1 / (α - 1)) :=
    Real.exp_log (div_pos hu (Real.rpow_pos_of_pos hw _))
  have hαs_exp : Real.exp (α * s) = u ^ α / w ^ (α / (α - 1)) := by
    rw [← hlog, Real.exp_log hexp_pos]
  set B := w ^ (α / (α - 1))
  have hB : 0 < B := Real.rpow_pos_of_pos hw _
  have hprod : B * Real.exp s = u * w := by
    rw [hs_exp]; dsimp [B]
    have hw_split : w ^ (α / (α - 1)) / w ^ (1 / (α - 1)) = w := by
      rw [← Real.rpow_sub hw, show α / (α - 1) - 1 / (α - 1) = 1 by
        field_simp [sub_ne_zero.mpr hα1], Real.rpow_one]
    calc w ^ (α / (α - 1)) * (u / w ^ (1 / (α - 1)))
        = u * (w ^ (α / (α - 1)) / w ^ (1 / (α - 1))) := by ring
      _ = u * w := by rw [hw_split]
  have hB_exp : B * Real.exp (α * s) = u ^ α := by
    rw [hαs_exp]; dsimp [B]; exact mul_div_cancel₀ _ hB.ne'
  suffices hnn : 0 ≤ (Real.exp (α * s) - 1 - α * (Real.exp s - 1)) / (α * (α - 1)) by
    have hm := mul_nonneg hB.le hnn
    have hid : B * ((Real.exp (α * s) - 1 - α * (Real.exp s - 1)) / (α * (α - 1))) =
        u ^ α / (α * (α - 1)) + B / α - u * w / (α - 1) := by
      have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      calc B * ((Real.exp (α * s) - 1 - α * (Real.exp s - 1)) / (α * (α - 1)))
          = (B * Real.exp (α * s) - B - α * (B * Real.exp s - B)) / (α * (α - 1)) := by ring
        _ = (u ^ α - B - α * (u * w - B)) / (α * (α - 1)) := by rw [hB_exp, hprod]
        _ = u ^ α / (α * (α - 1)) + B / α - u * w / (α - 1) := by
            field_simp [hα0, hα1_ne]; ring
    linarith
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have h1a : 1 - α ≠ 0 := by linarith
    have hw1 : 0 ≤ -α / (1 - α) := div_nonneg (neg_nonneg.mpr hα_neg.le) (by linarith)
    have hw2 : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one (by linarith)
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.exp_pos s).le (Real.exp_pos (α * s)).le (by field_simp [h1a]; ring)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
      show s * (-α / (1 - α)) + α * s * (1 / (1 - α)) = 0 by field_simp [h1a]; ring,
      Real.exp_zero] at ham
    have h1a_pos : 0 < 1 - α := by linarith
    have hm := mul_le_mul_of_nonneg_left ham h1a_pos.le
    rw [mul_one, show (1 - α) * (-α / (1 - α) * Real.exp s + 1 / (1 - α) * Real.exp (α * s)) =
      -α * Real.exp s + Real.exp (α * s) by field_simp [h1a_pos.ne']] at hm
    exact div_nonneg (by linarith) (mul_pos_of_neg_of_neg hα_neg (by linarith)).le
  · exact absurd rfl hα0
  · rcases lt_trichotomy α 1 with hα_lt1 | rfl | hα_gt1
    · have ham := Real.geom_mean_le_arith_mean2_weighted hα_pos.le (sub_nonneg.mpr hα_lt1.le)
        (Real.exp_pos s).le zero_le_one (by ring)
      rw [← Real.exp_mul, mul_comm s α, Real.one_rpow, mul_one, mul_one] at ham
      exact div_nonneg_of_nonpos (by linarith)
        (mul_neg_of_pos_of_neg hα_pos (sub_neg.mpr hα_lt1)).le
    · exact absurd rfl hα1
    · have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / α)
        (div_nonneg (sub_nonneg.mpr hα_gt1.le) hα_pos.le) (Real.exp_pos (α * s)).le zero_le_one
        (by field_simp [hα_pos.ne']; ring)
      rw [← Real.exp_mul, show α * s * (1 / α) = s by field_simp [hα_pos.ne'],
        Real.one_rpow, mul_one, mul_one] at ham
      have hm := mul_le_mul_of_nonneg_left ham hα_pos.le
      rw [show α * (1 / α * Real.exp (α * s) + (α - 1) / α) = Real.exp (α * s) + (α - 1) by
        field_simp [hα_pos.ne']] at hm
      exact div_nonneg (by linarith) (mul_pos hα_pos (sub_pos.mpr hα_gt1)).le

private lemma divConjugate_alphaDivGen_interior {α t : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hw_pos : 0 < t * (α - 1) + 1) :
    divConjugate (alphaDivGen α) t =
      ((((t * (α - 1) + 1) ^ (α / (α - 1)) - 1) / α : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [divConjugate_le_iff]; intro z
    by_cases hz : z < 0
    · simp [alphaDivGen, hz]
    · rcases (not_lt.mp hz).eq_or_lt with rfl | hz_pos
      · by_cases hα_pos : 0 < α
        · simp only [alphaDivGen, lt_irrefl, ↓reduceIte, hα_pos, zero_mul, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          have : 0 ≤ (t * (α - 1) + 1) ^ (α / (α - 1)) / α :=
            div_nonneg (Real.rpow_pos_of_pos hw_pos _).le hα_pos.le
          rw [sub_div]; linarith
        · simp [alphaDivGen, hα_pos]
      · simp only [alphaDivGen, hz, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hy := young_alpha_ineq hα0 hα1 hz_pos hw_pos
        have hlhs : z * t - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
            z * (t * (α - 1) + 1) / (α - 1) - z ^ α / (α * (α - 1)) - 1 / α := by
          have ha1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1; field_simp [hα0, ha1]; ring
        rw [hlhs, sub_div]; linarith
  · set w := t * (α - 1) + 1; set z := w ^ (1 / (α - 1))
    have hz_pos : 0 < z := Real.rpow_pos_of_pos hw_pos _
    have hz_nn : ¬ z < 0 := not_lt.mpr hz_pos.le
    have hsub := sub_le_divConjugate (alphaDivGen α) z t
    have hz_pow : z ^ α = w ^ (α / (α - 1)) := by
      dsimp [z]; rw [← Real.rpow_mul hw_pos.le, one_div_mul_eq_div]
    have hzw : z * w = w ^ (α / (α - 1)) := by
      dsimp [z]
      calc w ^ (1 / (α - 1)) * w = w ^ (1 / (α - 1)) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = w ^ (1 / (α - 1) + 1) := (Real.rpow_add hw_pos _ _).symm
        _ = w ^ (α / (α - 1)) := by congr 1; field_simp [sub_ne_zero.mpr hα1]; ring
    have hval : z * t - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
        (w ^ (α / (α - 1)) - 1) / α := by
      have ha1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      rw [show t = (w - 1) / (α - 1) by dsimp [w]; field_simp [ha1]; ring, hz_pow]
      calc z * ((w - 1) / (α - 1)) - (w ^ (α / (α - 1)) - 1 - α * (z - 1)) / (α * (α - 1))
          = (α * (z * w - z) - (w ^ (α / (α - 1)) - 1 - α * (z - 1))) / (α * (α - 1)) := by
            field_simp [hα0, ha1]
        _ = (α * (w ^ (α / (α - 1)) - z) - (w ^ (α / (α - 1)) - 1 - α * (z - 1))) /
            (α * (α - 1)) := by rw [hzw]
        _ = (w ^ (α / (α - 1)) - 1) / α := by field_simp [hα0, ha1]; ring
    simpa only [alphaDivGen, hz_nn, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub, hval] using hsub

private lemma alphaDiv_crit_eq {α z t : ℝ} (hα0 : α ≠ 0) (hα1 : α < 1) :
    z * t - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
      z * (t - 1 / (1 - α)) + z ^ α / (α * (1 - α)) - 1 / α := by
  have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  rw [show α * (α - 1) = -(α * (1 - α)) by ring]
  field_simp [hα0, h1a]
  ring

/-- **Fenchel Conjugate — $\alpha$-Divergence for $\alpha < 1, \alpha \ne 0$** on all `t : ℝ`:
`((t * (α - 1) + 1) ^ (α / (α - 1)) - 1) / α` for $t < \frac{1}{1 - \alpha}$, `-1 / α` at
$t = \frac{1}{1 - \alpha}$ when $\alpha < 0$, and `⊤` at $t = \frac{1}{1 - \alpha}$ ($0 < \alpha$)
and for all $t > \frac{1}{1 - \alpha}$. -/
theorem divConjugate_alphaDivGen_of_lt_one {α : ℝ} (hα0 : α ≠ 0) (hα1 : α < 1) (t : ℝ) :
    divConjugate (alphaDivGen α) t =
      if t < 1 / (1 - α) then
        ((((t * (α - 1) + 1) ^ (α / (α - 1)) - 1) / α : ℝ) : EReal)
      else if t = 1 / (1 - α) ∧ α < 0 then
        ((-1 / α : ℝ) : EReal)
      else ⊤ := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  rcases lt_trichotomy t (1 / (1 - α)) with ht | rfl | ht
  · simp only [ht, ↓reduceIte]
    exact divConjugate_alphaDivGen_interior hα0 hα1.ne (by linarith [(lt_div_iff₀ h1a).mp ht])
  · rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · have hnot : ¬ (1 / (1 - α) < 1 / (1 - α)) := lt_irrefl _
      simp only [hnot, hα_neg, and_self, ↓reduceIte]
      have hcrit : ∀ z : ℝ,
          z * (1 / (1 - α)) - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
            z ^ α / (α * (1 - α)) - 1 / α := fun z ↦ by
        rw [alphaDiv_crit_eq hα0 hα1, sub_self, mul_zero, zero_add]
      have hden_neg : α * (1 - α) < 0 := mul_neg_of_neg_of_pos hα_neg h1a
      refine le_antisymm ?_ ?_
      · rw [divConjugate_le_iff]; intro z
        by_cases hz : z < 0
        · simp [alphaDivGen, hz]
        · rcases (not_lt.mp hz).eq_or_lt with rfl | hz_pos
          · simp [alphaDivGen, hα_neg.not_gt]
          · simp only [alphaDivGen, hz, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub,
              EReal.coe_le_coe_iff, hcrit z]
            have hle : z ^ α / (α * (1 - α)) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hz_pos α).le hden_neg.le
            rw [neg_div]; linarith
      · by_contra hlt; push Not at hlt
        have hnbot : divConjugate (alphaDivGen α) (1 / (1 - α)) ≠ ⊥ :=
          divConjugate_ne_bot (z₀ := 1) (by simp [alphaDivGen]) _
        have hntop : divConjugate (alphaDivGen α) (1 / (1 - α)) ≠ ⊤ := (hlt.trans_le le_top).ne
        set b := (divConjugate (alphaDivGen α) (1 / (1 - α))).toReal
        have hb_eq : (b : EReal) = divConjugate (alphaDivGen α) (1 / (1 - α)) :=
          EReal.coe_toReal hntop hnbot
        rw [← hb_eq, EReal.coe_lt_coe_iff] at hlt
        set ε := -1 / α - b
        have hε : 0 < ε := by linarith
        have hdp : 0 < -(α * (1 - α)) * ε := mul_pos (neg_pos.mpr hden_neg) hε
        set C := (-(α * (1 - α)) * ε)⁻¹ + 1
        have hC_pos : 0 < C := add_pos (inv_pos.mpr hdp) zero_lt_one
        set z := C ^ (1 / (-α))
        have hz_pos : 0 < z := Real.rpow_pos_of_pos hC_pos _
        have hz_nn : ¬ z < 0 := not_lt.mpr hz_pos.le
        have hsub := sub_le_divConjugate (alphaDivGen α) z (1 / (1 - α))
        rw [← hb_eq] at hsub
        simp only [alphaDivGen, hz_nn, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub,
          EReal.coe_le_coe_iff, hcrit z] at hsub
        have hza : z ^ α = C⁻¹ := by
          dsimp [z]
          rw [← Real.rpow_mul hC_pos.le,
            show 1 / (-α) * α = -1 by field_simp [hα_neg.ne'], Real.rpow_neg_one]
        have hC_gt : (-(α * (1 - α)) * ε)⁻¹ < C := by linarith
        have hz_lt : z ^ α < -(α * (1 - α)) * ε := by
          rw [hza]; exact inv_lt_of_inv_lt₀ hdp hC_gt
        have hdiv_gt : -ε < z ^ α / (α * (1 - α)) := by
          have hm := mul_lt_mul_of_neg_right hz_lt (inv_neg''.mpr hden_neg)
          have hlhs : -(α * (1 - α)) * ε * (α * (1 - α))⁻¹ = -ε := by
            field_simp [hden_neg.ne']
          rw [hlhs, ← div_eq_mul_inv] at hm
          exact hm
        have heps_def : ε = -(1 / α) - b := by dsimp [ε]; ring
        linarith
    · exact absurd rfl hα0
    · have hnot : ¬ (1 / (1 - α) < 1 / (1 - α)) := lt_irrefl _
      simp only [hnot, hα_pos.not_gt, and_false, ↓reduceIte, EReal.eq_top_iff_forall_lt]
      intro M
      have hden_pos : 0 < α * (1 - α) := mul_pos hα_pos h1a
      set C := max 1 ((|M| + |1 / α| + 1) * (α * (1 - α)))
      have hC_pos : 0 < C := by positivity
      set z := C ^ (1 / α)
      have hz_pos : 0 < z := Real.rpow_pos_of_pos hC_pos _
      have hz_nn : ¬ z < 0 := not_lt.mpr hz_pos.le
      have hsub := sub_le_divConjugate (alphaDivGen α) z (1 / (1 - α))
      have hza : z ^ α = C := by
        dsimp [z]; rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      have hval : z * (1 / (1 - α)) - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
          C / (α * (1 - α)) - 1 / α := by
        rw [alphaDiv_crit_eq hα0 hα1, sub_self, mul_zero, zero_add, hza]
      have hC_ge : (|M| + |1 / α| + 1) * (α * (1 - α)) ≤ C := le_max_right _ _
      have hdiv_ge : |M| + |1 / α| + 1 ≤ C / (α * (1 - α)) := (le_div_iff₀ hden_pos).mpr hC_ge
      have hgt : M < z * (1 / (1 - α)) - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) := by
        rw [hval]; linarith [le_abs_self M, le_abs_self (1 / α)]
      exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le (by
        simpa only [alphaDivGen, hz_nn, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub] using hsub)
  · have hnot1 : ¬ t < 1 / (1 - α) := ht.not_gt
    have hnot2 : ¬ (t = 1 / (1 - α) ∧ α < 0) := fun h ↦ ht.ne h.1.symm
    simp only [hnot1, hnot2, ↓reduceIte, EReal.eq_top_iff_forall_lt]
    intro M
    have hd_pos : 0 < t - 1 / (1 - α) := sub_pos.mpr ht
    have hneg_dom : ∀ z < 0, alphaDivGen α z = ⊤ := fun z hz ↦ by simp [alphaDivGen, hz]
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · have hden_neg : α * (1 - α) < 0 := mul_neg_of_neg_of_pos hα_neg h1a
      set z := max 1 ((|M| + |1 / α| + |1 / (α * (1 - α))| + 1) / (t - 1 / (1 - α)))
      have hz1 : 1 ≤ z := le_max_left _ _
      have hz_pos : 0 < z := zero_lt_one.trans_le hz1
      have hz_nn : ¬ z < 0 := not_lt.mpr hz_pos.le
      have hsub := sub_le_divConjugate (alphaDivGen α) z t
      have hza_le : z ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 hα_neg.le
      have hza_div : 1 / (α * (1 - α)) ≤ z ^ α / (α * (1 - α)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hza_le (inv_nonpos.mpr hden_neg.le)
      have hsplit : z * t - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
          z * (t - 1 / (1 - α)) + z ^ α / (α * (1 - α)) - 1 / α :=
        alphaDiv_crit_eq hα0 hα1
      have hm := mul_le_mul_of_nonneg_right
        (le_max_right 1 ((|M| + |1 / α| + |1 / (α * (1 - α))| + 1) / (t - 1 / (1 - α)))) hd_pos.le
      rw [div_mul_cancel₀ _ hd_pos.ne'] at hm
      have hgt : M < z * t - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) := by
        rw [hsplit]
        linarith [le_abs_self M, le_abs_self (1 / α), neg_le_abs (1 / (α * (1 - α)))]
      exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le (by
        simpa only [alphaDivGen, hz_nn, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub] using hsub)
    · exact absurd rfl hα0
    · have htop_crit : M < divConjugate (alphaDivGen α) (1 / (1 - α)) := by
        have hden_pos' : 0 < α * (1 - α) := mul_pos hα_pos h1a
        set C := max 1 ((|M| + |1 / α| + 1) * (α * (1 - α)))
        set z' := C ^ (1 / α)
        have hC_pos : 0 < C := by positivity
        have hz'_pos : 0 < z' := Real.rpow_pos_of_pos hC_pos _
        have hz'_nn : ¬ z' < 0 := not_lt.mpr hz'_pos.le
        have hsub' := sub_le_divConjugate (alphaDivGen α) z' (1 / (1 - α))
        have hz'a : z' ^ α = C := by
          dsimp [z']; rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        have hval : z' * (1 / (1 - α)) - (z' ^ α - 1 - α * (z' - 1)) / (α * (α - 1)) =
            C / (α * (1 - α)) - 1 / α := by
          rw [alphaDiv_crit_eq hα0 hα1, sub_self, mul_zero, zero_add, hz'a]
        have hdiv_ge : |M| + |1 / α| + 1 ≤ C / (α * (1 - α)) :=
          (le_div_iff₀ hden_pos').mpr (le_max_right _ _)
        have hgt : M < z' * (1 / (1 - α)) - (z' ^ α - 1 - α * (z' - 1)) / (α * (α - 1)) := by
          rw [hval]; linarith [le_abs_self M, le_abs_self (1 / α)]
        exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le (by
          simpa only [alphaDivGen, hz'_nn, hz'_pos.ne', ↓reduceIte, ← EReal.coe_sub] using hsub')
      exact htop_crit.trans_le (monotone_divConjugate hneg_dom ht.le)

/-- **Fenchel Conjugate — $\alpha$-Divergence for $\alpha > 1$**: `((t*(α-1)+1)^(α/(α-1)) - 1)/α`
for $t \ge -\frac{1}{\alpha - 1}$ and `-1 / α` (clamped at $z = 0$) for
$t < -\frac{1}{\alpha - 1}$. -/
theorem divConjugate_alphaDivGen_of_one_lt {α : ℝ} (hα : 1 < α) (t : ℝ) :
    divConjugate (alphaDivGen α) t =
      if -1 / (α - 1) ≤ t then
        ((((t * (α - 1) + 1) ^ (α / (α - 1)) - 1) / α : ℝ) : EReal)
      else ((-1 / α : ℝ) : EReal) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα0 : α ≠ 0 := hα_pos.ne'
  have ha1_pos : 0 < α - 1 := sub_pos.mpr hα
  by_cases ht : -1 / (α - 1) ≤ t
  · simp only [ht, ↓reduceIte]
    have hw_nn : 0 ≤ t * (α - 1) + 1 := by linarith [(div_le_iff₀ ha1_pos).mp ht]
    rcases hw_nn.eq_or_lt with hw0 | hw_pos
    · rw [← hw0, Real.zero_rpow (div_pos hα_pos ha1_pos).ne']
      refine le_antisymm ?_ ?_
      · rw [divConjugate_le_iff]; intro z
        by_cases hz : z < 0
        · simp [alphaDivGen, hz]
        · rcases (not_lt.mp hz).eq_or_lt with rfl | hz_pos
          · simp [alphaDivGen, hα_pos]; ring_nf; rfl
          · simp only [alphaDivGen, hz, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub,
              EReal.coe_le_coe_iff]
            rw [show t = -1 / (α - 1) from eq_div_of_mul_eq ha1_pos.ne' (by linarith)]
            have hlhs : z * (-1 / (α - 1)) - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
                -(z ^ α / (α * (α - 1))) - 1 / α := by field_simp [hα0, ha1_pos.ne']; ring
            have hrhs : (0 - 1) / α = -(1 / α) := by ring
            have hnn := div_nonneg (Real.rpow_nonneg hz_pos.le α) (mul_pos hα_pos ha1_pos).le
            rw [hlhs, hrhs]; linarith
      · have hsub := sub_le_divConjugate (alphaDivGen α) 0 t
        have hval : ((0 * t : ℝ) : EReal) - alphaDivGen α 0 = (((0 - 1) / α : ℝ) : EReal) := by
          simp only [alphaDivGen, lt_irrefl, ↓reduceIte, hα_pos, zero_mul, ← EReal.coe_sub]
          congr 1; ring
        rwa [hval] at hsub
    · exact divConjugate_alphaDivGen_interior hα0 hα.ne' hw_pos
  · simp only [ht, ↓reduceIte]
    have hw_neg : t * (α - 1) + 1 < 0 := by
      linarith [(lt_div_iff₀ ha1_pos).mp (not_le.mp ht)]
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]; intro z
      by_cases hz : z < 0
      · simp [alphaDivGen, hz]
      · rcases (not_lt.mp hz).eq_or_lt with rfl | hz_pos
        · simp [alphaDivGen, hα_pos, neg_div]
        · simp only [alphaDivGen, hz, hz_pos.ne', ↓reduceIte, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          have hlhs : z * t - (z ^ α - 1 - α * (z - 1)) / (α * (α - 1)) =
              z * (t * (α - 1) + 1) / (α - 1) - z ^ α / (α * (α - 1)) + (-1 / α) := by
            field_simp [hα0, ha1_pos.ne']; ring
          have h1_neg : z * (t * (α - 1) + 1) / (α - 1) < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz_pos hw_neg) ha1_pos
          have h2_nn : 0 ≤ z ^ α / (α * (α - 1)) :=
            div_nonneg (Real.rpow_nonneg hz_pos.le α) (mul_pos hα_pos ha1_pos).le
          linarith
    · have hsub := sub_le_divConjugate (alphaDivGen α) 0 t
      have hval : ((0 * t : ℝ) : EReal) - alphaDivGen α 0 = ((-1 / α : ℝ) : EReal) := by
        simp only [alphaDivGen, lt_irrefl, ↓reduceIte, hα_pos, zero_mul, ← EReal.coe_sub]
        congr 1; ring
      rwa [hval] at hsub

/-- **Linear-Shift Conjugate Sign Witness**: for $\tilde\phi(z) = \phi_{\mathrm{KL}}(z) + (z - 1)$,
the true Fenchel conjugate at $x = 1$ is $\psi_{\mathrm{KL}}(1 - 1) + 1 = e^{-1} + 1$, strictly
differing from $\psi_{\mathrm{KL}}(1 + 1) - 1 = e - 1$. -/
theorem klGen_shift_conjugate_discrepancy :
    let φTilde : ℝ → EReal := fun z ↦ klGen z + ((1 * (z - 1) : ℝ) : EReal)
    divConjugate φTilde 1 = ((Real.exp (-1) + 1 : ℝ) : EReal) ∧
      divConjugate φTilde 1 ≠ ((Real.exp (1 + 1 - 1) - 1 : ℝ) : EReal) := by
  refine ⟨?_, ?_⟩
  · rw [divConjugate_add_linear, divConjugate_klGen, ← EReal.coe_add]; congr 1; ring_nf
  · rw [divConjugate_add_linear, divConjugate_klGen, ← EReal.coe_add]
    intro heq; rw [EReal.coe_eq_coe_iff] at heq
    have he1 : Real.exp (1 + 1 - 1) = Real.exp 1 := by ring_nf
    rw [show (1 : ℝ) - 1 - 1 = -1 by ring, he1] at heq
    have hquad := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one] at hquad
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-1)]

end Papers.arxiv_2302_00452
