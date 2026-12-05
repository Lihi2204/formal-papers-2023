module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import PaperLib.NumberTheory.SmoothNumbers.BuchstabFunction

import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Bounds, Tail Inequalities, and Furry's Approximation (Section 4)

This module formalizes the quantitative inequalities and oscillation bounds from Section 4 and
the introduction of Broadhurst--Ohlmeyer, *Dickman multiple polylogarithms and the
Lindemann--Furry letters* (`arXiv:2305.00563`).

## Main declarations
- `dickmanIntegralI`, `dickmanLogExcessA`, `dickmanLogExcessB`, `mertensDiscrepancy` (with
  untagged `*_def` lemmas): observables $I(u)$, $a(u)$, $b(u)$, and $\Delta(u)$
- `mul_deriv_mertensDiscrepancy`, `mertensDiscrepancy_exp_eulerMascheroni`,
  `exists_mertensDiscrepancy_eq_zero_mem_Icc`, `abs_mertensDiscrepancy_le_div_integral`: DDE,
  zeros, and integral contraction for $\Delta$
- `integral_dickmanRho_Ioi_lt_dickmanRho`, `dickmanLogExcessB_lt_dickmanLogExcessA`,
  `convexOn_dickmanRho`, `dickmanRho_lt_rpow_neg_self`, `dickmanLogExcessA_neg`,
  `dickmanLogExcessB_neg`: tail inequality and $b(u) < a(u) < 0$ for $u \ge 6$
- `buchstabSigma_three`, `dickmanRho_three`, `mertensDiscrepancy_three`,
  `furry_mertens_approx_bounds`, `furry_exp_neg_eulerMascheroni_approx`: exact $u = 3$ values and
  Furry's $< 1.25 \times 10^{-6}$ approximation to $e^{-\gamma}$
- `mertensDiscrepancy_min_on_Ici_one`, `abs_mertensDiscrepancy_lt_rpow_neg_self`: global minimum
  at $e^\gamma$ and $|\Delta(u)| < u^{-u}$ for $u \ge 1$

## Source correspondence (`arXiv:2305.00563`, `whf19.tex`)
- Section 1 (lines 120--124) & Section 3.5, Eq.  (lines 607--612):
  `furry_mertens_approx_bounds`, `furry_exp_neg_eulerMascheroni_approx`
- Section 4.1 (lines 748, 764--765): `dickmanIntegralI`, `dickmanLogExcessA`, `dickmanLogExcessB`,
  `integral_dickmanRho_Ioi_lt_dickmanRho`, `dickmanLogExcessB_lt_dickmanLogExcessA`,
  `dickmanRho_lt_rpow_neg_self`, `dickmanLogExcessA_neg`, `dickmanLogExcessB_neg`
- Section 4.2, Eq.  (lines 770--789): `mertensDiscrepancy`,
  `mul_deriv_mertensDiscrepancy`, `mertensDiscrepancy_exp_eulerMascheroni`,
  `exists_mertensDiscrepancy_eq_zero_mem_Icc`, `mertensDiscrepancy_three`,
  `mertensDiscrepancy_min_on_Ici_one`, `abs_mertensDiscrepancy_lt_rpow_neg_self`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Section 4 Definitions and Mertens Discrepancy DDE -/

/-- Cumulative integral $I(u) = \int_0^u \rho(x)\,dx$ of the Dickman--de Bruijn function. -/
noncomputable def dickmanIntegralI (u : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..u, dickmanRho x

/-- Explicit definition of `dickmanIntegralI`. -/
theorem dickmanIntegralI_def (u : ℝ) :
    dickmanIntegralI u = ∫ x in (0 : ℝ)..u, dickmanRho x := rfl

/-- Normalized logarithmic excess $a(u) = \log(\rho(u)) / u + \log u$ of the Dickman function. -/
noncomputable def dickmanLogExcessA (u : ℝ) : ℝ :=
  Real.log (dickmanRho u) / u + Real.log u

/-- Explicit definition of `dickmanLogExcessA`. -/
theorem dickmanLogExcessA_def (u : ℝ) :
    dickmanLogExcessA u = Real.log (dickmanRho u) / u + Real.log u := rfl

/-- Normalized logarithmic excess $b(u) = \log(e^\gamma - I(u)) / u + \log u$ of the Dickman
tail integral $\int_u^\infty \rho(x)\,dx = e^\gamma - I(u)$. -/
noncomputable def dickmanLogExcessB (u : ℝ) : ℝ :=
  Real.log (Real.exp Real.eulerMascheroniConstant - dickmanIntegralI u) / u + Real.log u

/-- Explicit definition of `dickmanLogExcessB`. -/
theorem dickmanLogExcessB_def (u : ℝ) :
    dickmanLogExcessB u =
      Real.log (Real.exp Real.eulerMascheroniConstant - dickmanIntegralI u) / u + Real.log u := rfl

/-- The Mertens discrepancy $\Delta(u) = (u + 1) e^{-\gamma} - \sigma(u)$. -/
noncomputable def mertensDiscrepancy (u : ℝ) : ℝ :=
  (u + 1) * Real.exp (-Real.eulerMascheroniConstant) - SmoothNumbers.buchstabSigma u

/-- Explicit definition of `mertensDiscrepancy`. -/
theorem mertensDiscrepancy_def (u : ℝ) :
    mertensDiscrepancy u =
      (u + 1) * Real.exp (-Real.eulerMascheroniConstant) - SmoothNumbers.buchstabSigma u := rfl

/-- The Mertens discrepancy $\Delta$ is continuous on $\mathbb{R}$. -/
theorem continuous_mertensDiscrepancy : Continuous mertensDiscrepancy :=
  ((continuous_id.add continuous_const).mul continuous_const).sub
    SmoothNumbers.continuous_buchstabSigma

/-- Delay differential equation for $\Delta$: for $u > 1$, $\Delta$ has derivative
$\Delta(u - 1) / u$ at $u$. -/
theorem hasDerivAt_mertensDiscrepancy {u : ℝ} (hu : 1 < u) :
    HasDerivAt mertensDiscrepancy (mertensDiscrepancy (u - 1) / u) u := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.exp (-Real.eulerMascheroniConstant))
      (Real.exp (-Real.eulerMascheroniConstant)) u := by
    simpa using ((hasDerivAt_id' u).add_const (1 : ℝ)).mul_const
      (Real.exp (-Real.eulerMascheroniConstant))
  refine (h1.sub (SmoothNumbers.hasDerivAt_buchstabSigma hu)).congr_deriv ?_
  dsimp only [mertensDiscrepancy]
  field_simp [hu0]
  ring

/-- Multiplicative delay differential equation for $\Delta$: $u \Delta'(u) = \Delta(u - 1)$ for
all $u > 1$. -/
theorem mul_deriv_mertensDiscrepancy {u : ℝ} (hu : 1 < u) :
    u * deriv mertensDiscrepancy u = mertensDiscrepancy (u - 1) := by
  rw [(hasDerivAt_mertensDiscrepancy hu).deriv, mul_div_cancel₀ _ (zero_lt_one.trans hu).ne']

/-- Closed form of the Mertens discrepancy on $[1, 2]$:
$\Delta(u) = (u + 1) e^{-\gamma} - 1 - \log u$. -/
theorem mertensDiscrepancy_eq_of_mem_Icc {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    mertensDiscrepancy u =
      (u + 1) * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log u := by
  rw [mertensDiscrepancy, SmoothNumbers.buchstabSigma_eq_one_add_log hu1 hu2]
  ring

private lemma one_lt_exp_eulerMascheroni : 1 < Real.exp Real.eulerMascheroniConstant := by
  rw [Real.one_lt_exp_iff]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private lemma exp_eulerMascheroni_lt_two : Real.exp Real.eulerMascheroniConstant < 2 := by
  have hlt : Real.eulerMascheroniConstant < Real.log 2 := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.log_two_gt_d9]
  calc
    Real.exp Real.eulerMascheroniConstant < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
    _ = 2 := Real.exp_log (by norm_num)

/-- Exact evaluation of $\Delta$ at $e^\gamma$: $\Delta(e^\gamma) = e^{-\gamma} - \gamma$. -/
theorem mertensDiscrepancy_exp_eulerMascheroni :
    mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) =
      Real.exp (-Real.eulerMascheroniConstant) - Real.eulerMascheroniConstant := by
  rw [mertensDiscrepancy_eq_of_mem_Icc one_lt_exp_eulerMascheroni.le exp_eulerMascheroni_lt_two.le,
    Real.log_exp, add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring

private lemma monotoneOn_mul_mertensDiscrepancy_of_prev_nonneg {b c : ℝ} (hb : 2 ≤ b)
    (hprev : ∀ s ∈ Icc (b - 1) b, 0 ≤ c * mertensDiscrepancy s) :
    MonotoneOn (fun x ↦ c * mertensDiscrepancy x) (Icc b (b + 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_const.mul continuous_mertensDiscrepancy).continuousOn ?_ ?_
  · intro x hx; rw [interior_Icc] at hx
    exact ((hasDerivAt_mertensDiscrepancy (by linarith [hx.1])).const_mul c)
      |>.differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx
    have hd : HasDerivAt (fun y ↦ c * mertensDiscrepancy y)
        (c * (mertensDiscrepancy (x - 1) / x)) x :=
      (hasDerivAt_mertensDiscrepancy (by linarith [hx.1])).const_mul c
    rw [hd.deriv, ← mul_div_assoc]
    exact div_nonneg (hprev (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by linarith [hx.1])

private lemma not_all_pos_mul_mertensDiscrepancy {a c : ℝ} (ha : 1 ≤ a)
    (hpos : ∀ t ∈ Icc a (a + 1), 0 < c * mertensDiscrepancy t) : False := by
  have hbase : 0 < c * mertensDiscrepancy (a + 1) := hpos (a + 1) ⟨by linarith, le_rfl⟩
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc (a + (n : ℝ) + 1) (a + (n : ℝ) + 2),
      c * mertensDiscrepancy (a + 1) ≤ c * mertensDiscrepancy t := by
    intro n; induction n with
    | zero =>
      intro t ht; simp only [Nat.cast_zero, add_zero] at ht
      have hmono := monotoneOn_mul_mertensDiscrepancy_of_prev_nonneg (b := a + 1) (c := c)
        (by linarith) fun s hs ↦ (hpos s ⟨by linarith [hs.1], hs.2⟩).le
      exact hmono ⟨le_rfl, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩ ht.1
    | succ n ih =>
      intro t ht
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hmono := monotoneOn_mul_mertensDiscrepancy_of_prev_nonneg (b := a + (n : ℝ) + 2) (c := c)
        (by linarith) fun s hs ↦
          hbase.le.trans (ih s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hend := ih (a + (n : ℝ) + 2) ⟨by linarith, le_rfl⟩
      have ht' : t ∈ Icc (a + (n : ℝ) + 2) (a + (n : ℝ) + 2 + 1) := by
        push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hend.trans (hmono ⟨le_rfl, by linarith⟩ ht' ht'.1)
  have htend : Tendsto (fun t : ℝ ↦ c * mertensDiscrepancy t) atTop (𝓝 0) := by
    simpa [mertensDiscrepancy, mul_zero] using
      (tendsto_const_nhds (x := c)).mul SmoothNumbers.tendsto_mertensDiscrepancy
  have hle0 : c * mertensDiscrepancy (a + 1) ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with t ht
    let n : ℕ := ⌊t - (a + 1)⌋₊
    exact hstep n t ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ t - (a + 1))],
      by linarith [Nat.lt_floor_add_one (t - (a + 1))]⟩
  linarith

/-- Every closed unit interval $[a, a + 1]$ with $a \ge 1$ contains a zero of the Mertens
discrepancy $\Delta$. -/
theorem exists_mertensDiscrepancy_eq_zero_mem_Icc {a : ℝ} (ha : 1 ≤ a) :
    ∃ z ∈ Set.Icc a (a + 1), mertensDiscrepancy z = 0 := by
  by_contra hno
  push Not at hno
  rcases lt_or_gt_of_ne (hno a ⟨le_rfl, by linarith⟩) with hneg | hpos
  · refine not_all_pos_mul_mertensDiscrepancy ha (c := -1) fun t ht ↦ ?_
    have ht_lt : mertensDiscrepancy t < 0 := by
      by_contra hge; push Not at hge
      rcases intermediate_value_Icc ht.1 continuous_mertensDiscrepancy.continuousOn
        ⟨hneg.le, hge⟩ with ⟨z, hz, hz0⟩
      exact hno z ⟨hz.1, hz.2.trans ht.2⟩ hz0
    linarith
  · refine not_all_pos_mul_mertensDiscrepancy ha (c := 1) fun t ht ↦ ?_
    have ht_gt : 0 < mertensDiscrepancy t := by
      by_contra hle; push Not at hle
      rcases intermediate_value_Icc' ht.1 continuous_mertensDiscrepancy.continuousOn
        ⟨hle, hpos.le⟩ with ⟨z, hz, hz0⟩
      exact hno z ⟨hz.1, hz.2.trans ht.2⟩ hz0
    linarith

/-- Integral contraction for the Mertens discrepancy: for every $x \ge 2$,
$|\Delta(x)| \le \frac{1}{x} \int_{x - 1}^x |\Delta(s)|\,ds$. -/
theorem abs_mertensDiscrepancy_le_div_integral {x : ℝ} (hx : 2 ≤ x) :
    |mertensDiscrepancy x| ≤ (1 / x) * ∫ s in (x - 1)..x, |mertensDiscrepancy s| := by
  rcases exists_mertensDiscrepancy_eq_zero_mem_Icc (by linarith : 1 ≤ x) with ⟨z, hz, hz0⟩
  have hx_pos : 0 < x := by linarith
  have hcont_div : ContinuousOn (fun t : ℝ ↦ mertensDiscrepancy (t - 1) / t) (Icc x (x + 1)) :=
    (continuous_mertensDiscrepancy.comp (continuous_id.sub continuous_const)).continuousOn.div
      continuousOn_id fun t ht ↦ (hx_pos.trans_le ht.1).ne'
  have hftc : (∫ t in x..z, mertensDiscrepancy (t - 1) / t) =
      mertensDiscrepancy z - mertensDiscrepancy x := by
    refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · rw [uIcc_of_le hz.1] at ht; exact hasDerivAt_mertensDiscrepancy (by linarith [ht.1])
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hz.1]
      exact (hcont_div.mono (Icc_subset_Icc_right hz.2)).integrableOn_Icc
  rw [hz0, zero_sub] at hftc
  have habs_cont : Continuous (fun t : ℝ ↦ |mertensDiscrepancy (t - 1)| / x) :=
    (continuous_abs.comp (continuous_mertensDiscrepancy.comp
      (continuous_id.sub continuous_const))).div_const x
  have h1 : |mertensDiscrepancy x| ≤ ∫ t in x..z, |mertensDiscrepancy (t - 1) / t| := by
    rw [← abs_neg, ← hftc]; exact intervalIntegral.abs_integral_le_integral_abs hz.1
  have h2 : (∫ t in x..z, |mertensDiscrepancy (t - 1) / t|) ≤
      ∫ t in x..z, |mertensDiscrepancy (t - 1)| / x := by
    refine integral_mono_on hz.1 ?_ (habs_cont.intervalIntegrable x z) fun t ht ↦ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hz.1]
      exact (continuous_abs.comp_continuousOn
        (hcont_div.mono (Icc_subset_Icc_right hz.2))).integrableOn_Icc
    · rw [abs_div, abs_of_pos (hx_pos.trans_le ht.1)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hx_pos ht.1
  have h3 : (∫ t in x..z, |mertensDiscrepancy (t - 1)| / x) ≤
      ∫ t in x..(x + 1), |mertensDiscrepancy (t - 1)| / x := by
    have hadj := integral_add_adjacent_intervals
      (habs_cont.intervalIntegrable (μ := volume) x z)
      (habs_cont.intervalIntegrable (μ := volume) z (x + 1))
    have hnonneg : 0 ≤ ∫ t in z..(x + 1), |mertensDiscrepancy (t - 1)| / x :=
      integral_nonneg hz.2 fun _ _ ↦ div_nonneg (abs_nonneg _) hx_pos.le
    linarith
  have h4 : (∫ t in x..(x + 1), |mertensDiscrepancy (t - 1)| / x) =
      (1 / x) * ∫ s in (x - 1)..x, |mertensDiscrepancy s| := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun s ↦ |mertensDiscrepancy s|) 1,
      add_sub_cancel_right, one_div_mul_eq_div]
  exact h1.trans (h2.trans (h3.trans h4.le))

/-! ### Dickman Tail Integral Bound ($b(u) < a(u)$) -/

/-- For every $u \ge 0$, the tail integral of $\rho$ equals $e^\gamma - I(u)$. -/
theorem integral_dickmanRho_Ioi_eq_sub {u : ℝ} (hu : 0 ≤ u) :
    ∫ x in Set.Ioi u, dickmanRho x =
      Real.exp Real.eulerMascheroniConstant - dickmanIntegralI u := by
  have hunion : ∫ x in Ioi (0 : ℝ), dickmanRho x =
      (∫ x in Ioc (0 : ℝ) u, dickmanRho x) + ∫ x in Ioi u, dickmanRho x := by
    rw [← Ioc_union_Ioi_eq_Ioi hu,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (SmoothNumbers.integrableOn_dickmanRho_Ioi.mono_set Ioc_subset_Ioi_self)
        (SmoothNumbers.integrableOn_dickmanRho_Ioi.mono_set (Ioi_subset_Ioi hu))]
  rw [SmoothNumbers.integral_dickmanRho_Ioi, ← intervalIntegral.integral_of_le hu] at hunion
  dsimp only [dickmanIntegralI]; linarith

private lemma antitoneOn_exp_mul_dickmanRho :
    AntitoneOn (fun t : ℝ ↦ Real.exp t * dickmanRho t) (Ici 1) := by
  have hd : ∀ t : ℝ, 1 < t → HasDerivAt (fun x ↦ Real.exp x * dickmanRho x)
      (Real.exp t * (dickmanRho t - dickmanRho (t - 1) / t)) t := fun t ht ↦
    ((Real.hasDerivAt_exp t).fun_mul (hasDerivAt_dickmanRho ht)).congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (Real.continuous_exp.mul continuous_dickmanRho).continuousOn
    (fun t ht ↦ (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hd t ht).deriv]
  have hint : t * dickmanRho t ≤ dickmanRho (t - 1) := by
    rw [mul_dickmanRho_eq_integral ht.le]
    calc ∫ s in (t - 1)..t, dickmanRho s
        ≤ ∫ _ in (t - 1)..t, dickmanRho (t - 1) :=
          integral_mono_on (by linarith) (continuous_dickmanRho.intervalIntegrable _ _)
            intervalIntegrable_const fun _ hs ↦ antitone_dickmanRho hs.1
      _ = dickmanRho (t - 1) := by simp
  have hdiv : dickmanRho t ≤ dickmanRho (t - 1) / t :=
    (le_div_iff₀ (zero_lt_one.trans ht)).mpr (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le (by linarith)

/-- For every $u \ge 2$, the tail integral of $\rho$ is strictly smaller than $\rho(u)$:
$\int_u^\infty \rho(x)\,dx < \rho(u)$. -/
theorem integral_dickmanRho_Ioi_lt_dickmanRho {u : ℝ} (hu : 2 ≤ u) :
    ∫ x in Set.Ioi u, dickmanRho x < dickmanRho u := by
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (by rw [Real.exp_lt_one_iff]; norm_num)
  set c : ℝ := (1 - Real.exp (-1))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr h1e_pos
  have hc_inv : c⁻¹ = 1 - Real.exp (-1) := inv_inv _
  have hd : ∀ t : ℝ, 2 < t → HasDerivAt (fun x ↦ Real.exp (c * x) * dickmanRho x)
      (Real.exp (c * t) * (c * dickmanRho t - dickmanRho (t - 1) / t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (c * x)) (c * Real.exp (c * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).exp
    exact (h1.fun_mul (hasDerivAt_dickmanRho (by linarith))).congr_deriv (by ring)
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.exp (c * t) * dickmanRho t) (Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_dickmanRho).continuousOn
      (fun t ht ↦ (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; have ht2 : (2 : ℝ) < t := ht; rw [(hd t ht2).deriv]
    have hint_exp : ∫ s in (t - 1)..t, Real.exp (t - 1 - s) = 1 - Real.exp (-1) := by
      have h := integral_eq_sub_of_hasDerivAt (a := t - 1) (b := t)
        (f := fun s ↦ -Real.exp (t - 1 - s)) (f' := fun s ↦ Real.exp (t - 1 - s))
        (fun s _ ↦ (((hasDerivAt_id' s).const_sub (t - 1)).exp.fun_neg).congr_deriv (by ring))
        ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      rw [h, show t - 1 - t = -1 by ring, show t - 1 - (t - 1) = 0 by ring, Real.exp_zero]; ring
    have hmul_le : t * dickmanRho t ≤ (1 - Real.exp (-1)) * dickmanRho (t - 1) := by
      rw [mul_dickmanRho_eq_integral (by linarith)]
      calc ∫ s in (t - 1)..t, dickmanRho s
          ≤ ∫ s in (t - 1)..t, dickmanRho (t - 1) * Real.exp (t - 1 - s) := by
            refine integral_mono_on (by linarith) (continuous_dickmanRho.intervalIntegrable _ _)
              ((continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.sub continuous_id))).intervalIntegrable _ _) fun s hs ↦ ?_
            have hle := antitoneOn_exp_mul_dickmanRho (by linarith : (1 : ℝ) ≤ t - 1)
              (by linarith [hs.1] : (1 : ℝ) ≤ s) hs.1
            have hdiv := (le_div_iff₀ (Real.exp_pos s)).mpr
              (by linarith : dickmanRho s * Real.exp s ≤ Real.exp (t - 1) * dickmanRho (t - 1))
            calc dickmanRho s ≤ Real.exp (t - 1) * dickmanRho (t - 1) / Real.exp s := hdiv
              _ = dickmanRho (t - 1) * Real.exp (t - 1 - s) := by
                  rw [Real.exp_sub (t - 1) s]; ring
        _ = (1 - Real.exp (-1)) * dickmanRho (t - 1) := by
            rw [intervalIntegral.integral_const_mul, hint_exp]; ring
    have hc_le : c * dickmanRho t ≤ dickmanRho (t - 1) / t := by
      rw [le_div_iff₀ (by linarith : 0 < t)]
      have hprod : c * (t * dickmanRho t) ≤ dickmanRho (t - 1) := by
        calc c * (t * dickmanRho t) ≤ c * ((1 - Real.exp (-1)) * dickmanRho (t - 1)) :=
              mul_le_mul_of_nonneg_left hmul_le hc_pos.le
          _ = dickmanRho (t - 1) := by rw [← mul_assoc, inv_mul_cancel₀ h1e_pos.ne', one_mul]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hexp_int : IntegrableOn (fun x : ℝ ↦ (dickmanRho u * Real.exp (c * u)) * Real.exp (-c * x))
      (Ioi u) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) u).const_mul _
  have hle_int : (∫ x in Ioi u, dickmanRho x) ≤
      ∫ x in Ioi u, (dickmanRho u * Real.exp (c * u)) * Real.exp (-c * x) := by
    refine setIntegral_mono_on
      (SmoothNumbers.integrableOn_dickmanRho_Ioi.mono_set (Ioi_subset_Ioi (by linarith)))
      hexp_int measurableSet_Ioi fun x (hx : u < x) ↦ ?_
    have hmul : dickmanRho x * Real.exp (c * x) ≤ dickmanRho u * Real.exp (c * u) := by
      linarith [hanti hu (hu.trans hx.le) hx.le]
    calc dickmanRho x ≤ (dickmanRho u * Real.exp (c * u)) / Real.exp (c * x) :=
          (le_div_iff₀ (Real.exp_pos _)).mpr hmul
      _ = (dickmanRho u * Real.exp (c * u)) * Real.exp (-c * x) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have heval : (∫ x in Ioi u, (dickmanRho u * Real.exp (c * u)) * Real.exp (-c * x)) =
      (1 - Real.exp (-1)) * dickmanRho u := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) u,
      neg_div_neg_eq, div_eq_mul_inv]
    have hprod : Real.exp (c * u) * Real.exp (-c * u) = 1 := by rw [← Real.exp_add]; simp
    calc dickmanRho u * Real.exp (c * u) * (Real.exp (-c * u) * c⁻¹)
        = c⁻¹ * dickmanRho u * (Real.exp (c * u) * Real.exp (-c * u)) := by ring
      _ = (1 - Real.exp (-1)) * dickmanRho u := by rw [hprod, mul_one, hc_inv]
  calc ∫ x in Ioi u, dickmanRho x ≤ (1 - Real.exp (-1)) * dickmanRho u := hle_int.trans heval.le
    _ < 1 * dickmanRho u := mul_lt_mul_of_pos_right (by linarith [Real.exp_pos (-1)])
        (dickmanRho_pos u)
    _ = dickmanRho u := one_mul _

/-- For every $u \ge 2$, the tail logarithmic excess satisfies $b(u) < a(u)$. -/
theorem dickmanLogExcessB_lt_dickmanLogExcessA {u : ℝ} (hu : 2 ≤ u) :
    dickmanLogExcessB u < dickmanLogExcessA u := by
  have hu_pos : 0 < u := by linarith
  have htail_pos : 0 < ∫ x in Ioi u, dickmanRho x := by
    have hsub_int : (∫ x in Ioc u (u + 1), dickmanRho x) ≤ ∫ x in Ioi u, dickmanRho x :=
      setIntegral_mono_set
        (SmoothNumbers.integrableOn_dickmanRho_Ioi.mono_set (Ioi_subset_Ioi hu_pos.le))
        (Eventually.of_forall fun x ↦ dickmanRho_nonneg x)
        (Eventually.of_forall fun _ hx ↦ hx.1)
    have hpos_unit : 0 < ∫ x in u..(u + 1), dickmanRho x :=
      intervalIntegral.integral_pos (by linarith) continuous_dickmanRho.continuousOn
        (fun x _ ↦ dickmanRho_nonneg x) ⟨u, ⟨le_rfl, by linarith⟩, dickmanRho_pos u⟩
    rw [intervalIntegral.integral_of_le (by linarith)] at hpos_unit
    exact hpos_unit.trans_le hsub_int
  have hlt := integral_dickmanRho_Ioi_lt_dickmanRho hu
  rw [integral_dickmanRho_Ioi_eq_sub hu_pos.le] at htail_pos hlt
  dsimp only [dickmanLogExcessB, dickmanLogExcessA]
  gcongr

/-! ### Convexity of $\rho$ and De Bruijn's Bound $\rho(u) < u^{-u}$ for $u \ge 6$ -/

/-- The Dickman--de Bruijn function $\rho$ is convex on $[1, \infty)$. -/
theorem convexOn_dickmanRho : ConvexOn ℝ (Set.Ici 1) dickmanRho := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 1) continuous_dickmanRho.continuousOn
    (fun x hx ↦ (differentiableAt_dickmanRho (by simpa using hx)).differentiableWithinAt) ?_
  intro a ha b hb hab
  rw [interior_Ici] at ha hb
  rw [deriv_dickmanRho ha, deriv_dickmanRho hb, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div₀ (dickmanRho_nonneg _) (antitone_dickmanRho (by linarith))
    (zero_lt_one.trans ha) hab

private lemma integral_le_trapezoid_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 1) f)
    (hcont : Continuous f) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, f t ≤ ((b - a) / 2) * (f a + f b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((b - t) / (b - a)) * f a) volume a b :=
    (((continuous_const.sub continuous_id).div_const _).mul continuous_const).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ ((t - a) / (b - a)) * f b) volume a b :=
    (((continuous_id.sub continuous_const).div_const _).mul continuous_const).intervalIntegrable a b
  have hmono : (∫ t in a..b, f t) ≤
      ∫ t in a..b, (((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b) := by
    refine integral_mono_on hab (hcont.intervalIntegrable a b) (hi1.add hi2) fun t ht ↦ ?_
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    have hpt : ((b - t) / (b - a)) * a + ((t - a) / (b - a)) * b = t := by
      field_simp [hba.ne']; ring
    simpa only [smul_eq_mul, hpt] using hf.2 ha (ha.trans hab)
      (div_nonneg (by linarith [ht.2]) hba.le) (div_nonneg (by linarith [ht.1]) hba.le) hsum
  have hint1 : ∫ t in a..b, (b - t) = (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
  have hint2 : ∫ t in a..b, (t - a) = (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_id intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
  have heval : (∫ t in a..b, (((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b)) =
      ((b - a) / 2) * (f a + f b) := by
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_div, hint1, hint2]
    field_simp [hba.ne']
  exact hmono.trans heval.le

private lemma log_one_add_ge_poly {a : ℝ} (ha : 0 ≤ a) :
    let y : ℝ := a / (a + 2)
    2 * (y + y ^ 3 / 3 + y ^ 5 / 5) ≤ Real.log (1 + a) := by
  intro y
  have hsum := Real.hasSum_log_one_add ha
  have hle := hsum.summable.sum_le_tsum (Finset.range 3) fun _ _ ↦ by
    have : 0 ≤ a / (a + 2) := div_nonneg ha (by linarith); positivity
  rw [hsum.tsum_eq] at hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
  norm_num at hle; dsimp only [y]; linarith

private lemma exp_neg_ge_cubic {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  let p : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6
  have hdp : ∀ x : ℝ, HasDerivAt p (-1 + x - x ^ 2 / 2) x := fun x ↦
    (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
      (((hasDerivAt_id' x).fun_pow 2).div_const 2)).fun_sub
      (((hasDerivAt_id' x).fun_pow 3).div_const 6))).congr_deriv (by simp; ring)
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp t * p t) (Real.exp x * (-(x ^ 3 / 6))) x :=
    fun x ↦ ((Real.hasDerivAt_exp x).fun_mul (hdp x)).congr_deriv (by dsimp only [p]; ring)
  have hanti : AntitoneOn (fun t ↦ Real.exp t * p t) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hd x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le
        (neg_nonpos.mpr (by have := hx.le; positivity))
  have h0 : Real.exp y * p y ≤ 1 := by simpa [p] using hanti le_rfl hy hy
  dsimp only [p] at h0; rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos y)]; linarith

/-- Scaled integer upper bounds $N_k$ ($0 \le k \le 56$) with $\rho(k / 8) \le N_k / 10^9$. -/
private def dickmanUpperNat : ℕ → ℕ
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => 1000000000
  | 9 => 882216966   | 10 => 776856510 | 11 => 681546982 | 12 => 594538667
  | 13 => 514505151  | 14 => 440418253 | 15 => 371465837 | 16 => 306995885
  | 17 => 250147623  | 18 => 202745524 | 19 => 163329213 | 20 => 130609068
  | 21 => 103559219  | 22 => 81351698  | 23 => 63309829  | 24 => 48874474
  | 25 => 37504198   | 26 => 28623940  | 27 => 21716870  | 28 => 16372537
  | 29 => 12264322   | 30 => 9130238   | 31 => 6758738   | 32 => 4978035
  | 33 => 3649132    | 34 => 2662145   | 35 => 1932568   | 36 => 1396098
  | 37 => 1003812    | 38 => 718551    | 39 => 512201    | 40 => 363634
  | 41 => 257126     | 42 => 181086    | 43 => 127031    | 44 => 88770
  | 45 => 61805      | 46 => 42878     | 47 => 29644     | 48 => 20425
  | 49 => 14025      | 50 => 9599      | 51 => 6548      | 52 => 4453
  | 53 => 3019       | 54 => 2041      | 55 => 1375      | 56 => 924
  | _ => 0

private lemma dickmanUpperNat_base_check :
    ∀ j : Fin 8,
      let k : ℕ := j.1 + 9
      15 * (k + 8) ^ 5 * 10 ^ 9 ≤
        15 * (k + 8) ^ 5 * dickmanUpperNat k +
          2 * 10 ^ 9 * (15 * (k - 8) * (k + 8) ^ 4 + 5 * (k - 8) ^ 3 * (k + 8) ^ 2 +
            3 * (k - 8) ^ 5) := by
  decide

private lemma dickmanUpperNat_rec_check :
    ∀ j : Fin 40,
      let k : ℕ := j.1 + 17
      dickmanUpperNat (k - 8) + 2 * ∑ r ∈ Finset.range 7, dickmanUpperNat (k - 7 + r) ≤
        (2 * k - 1) * dickmanUpperNat k := by
  decide

private lemma sum_trapezoid_8 (f : ℕ → ℝ) (m : ℕ) :
    ∑ r ∈ Finset.range 8, (1 / 16 : ℝ) * (f (m + r) + f (m + r + 1)) =
      (1 / 16 : ℝ) * (f m + 2 * ∑ r ∈ Finset.range 7, f (m + 1 + r) + f (m + 8)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  simp only [Nat.add_assoc]
  ring

private lemma dickmanRho_le_upperNat :
    ∀ k : ℕ, k ≤ 56 → dickmanRho ((k : ℝ) / 8) ≤ (dickmanUpperNat k : ℝ) / 10 ^ 9 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk8 : k ≤ 8
    · rw [dickmanRho_of_le_one (by rw [div_le_one (by norm_num)]; exact_mod_cast hk8),
        show dickmanUpperNat k = 1000000000 by interval_cases k <;> rfl]; norm_num
    · by_cases hk16 : k ≤ 16
      · have hk8_ge : (8 : ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
        have hk16_le : (k : ℝ) ≤ 16 := by exact_mod_cast hk16
        rw [dickmanRho_eq_one_sub_log (by linarith) (by linarith)]
        have hlog := log_one_add_ge_poly (a := ((k : ℝ) - 8) / 8) (by linarith)
        have hk8_ne : (k : ℝ) + 8 ≠ 0 := by linarith
        have hden_ne : ((k : ℝ) - 8) / 8 + 2 ≠ 0 := by linarith
        rw [show 1 + ((k : ℝ) - 8) / 8 = (k : ℝ) / 8 by ring,
          show (((k : ℝ) - 8) / 8) / ((((k : ℝ) - 8) / 8) + 2) =
            ((k : ℝ) - 8) / ((k : ℝ) + 8) by field_simp [hk8_ne, hden_ne]; ring] at hlog
        have hcheck := dickmanUpperNat_base_check ⟨k - 9, by omega⟩
        simp only [show k - 9 + 9 = k by omega] at hcheck
        have hcast := (Nat.cast_le (α := ℝ)).mpr hcheck
        push_cast [Nat.cast_sub (by omega : 8 ≤ k)] at hcast
        have hpoly_le : 1 - 2 * (((k : ℝ) - 8) / ((k : ℝ) + 8) +
            (((k : ℝ) - 8) / ((k : ℝ) + 8)) ^ 3 / 3 +
            (((k : ℝ) - 8) / ((k : ℝ) + 8)) ^ 5 / 5) ≤ (dickmanUpperNat k : ℝ) / 10 ^ 9 := by
          rw [← sub_nonneg,
            show (dickmanUpperNat k : ℝ) / 10 ^ 9 -
              (1 - 2 * (((k : ℝ) - 8) / ((k : ℝ) + 8) +
                (((k : ℝ) - 8) / ((k : ℝ) + 8)) ^ 3 / 3 +
                (((k : ℝ) - 8) / ((k : ℝ) + 8)) ^ 5 / 5)) =
              (15 * ((k : ℝ) + 8) ^ 5 * (dickmanUpperNat k : ℝ) +
                2 * 10 ^ 9 * (15 * ((k : ℝ) - 8) * ((k : ℝ) + 8) ^ 4 +
                  5 * ((k : ℝ) - 8) ^ 3 * ((k : ℝ) + 8) ^ 2 + 3 * ((k : ℝ) - 8) ^ 5) -
                15 * ((k : ℝ) + 8) ^ 5 * 10 ^ 9) / (15 * ((k : ℝ) + 8) ^ 5 * 10 ^ 9) by
              field_simp [hk8_ne]; ring]
          exact div_nonneg (by linarith) (by positivity)
        linarith
      · have hk17 : 17 ≤ k := by omega
        have hk17R : (17 : ℝ) ≤ k := by exact_mod_cast hk17
        have hmul := mul_dickmanRho_eq_integral (u := (k : ℝ) / 8) (by linarith)
        have hpart : ∀ m : ℕ,
            ∫ t in (((k - 8 : ℕ) : ℝ) / 8)..(((k - 8 + m : ℕ) : ℝ) / 8), dickmanRho t =
              ∑ r ∈ Finset.range m,
                ∫ t in (((k - 8 + r : ℕ) : ℝ) / 8)..(((k - 8 + r + 1 : ℕ) : ℝ) / 8),
                  dickmanRho t := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ← ihm, integral_add_adjacent_intervals
              (continuous_dickmanRho.intervalIntegrable _ _)
              (continuous_dickmanRho.intervalIntegrable _ _),
              show k - 8 + (m + 1) = k - 8 + m + 1 by omega]
        have htrap : ∫ t in ((k : ℝ) / 8 - 1)..((k : ℝ) / 8), dickmanRho t ≤
            (1 / 16 : ℝ) * (dickmanRho (((k - 8 : ℕ) : ℝ) / 8) +
              2 * (∑ r ∈ Finset.range 7, dickmanRho (((k - 7 + r : ℕ) : ℝ) / 8)) +
              dickmanRho ((k : ℝ) / 8)) := by
          rw [← show ((k - 8 : ℕ) : ℝ) / 8 = (k : ℝ) / 8 - 1 by
              rw [Nat.cast_sub (by omega)]; push_cast; ring,
            ← show ((k - 8 + 8 : ℕ) : ℝ) / 8 = (k : ℝ) / 8 by rw [Nat.sub_add_cancel (by omega)],
            hpart 8]
          have hstep_sum :
              ∑ r ∈ Finset.range 8,
                ∫ t in (((k - 8 + r : ℕ) : ℝ) / 8)..(((k - 8 + r + 1 : ℕ) : ℝ) / 8),
                  dickmanRho t ≤
              ∑ r ∈ Finset.range 8, (1 / 16 : ℝ) *
                (dickmanRho (((k - 8 + r : ℕ) : ℝ) / 8) +
                  dickmanRho (((k - 8 + r + 1 : ℕ) : ℝ) / 8)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hge8 : (8 : ℝ) ≤ ((k - 8 + r : ℕ) : ℝ) := by
              exact_mod_cast (show 8 ≤ k - 8 + r by omega)
            have htr := integral_le_trapezoid_of_convexOn convexOn_dickmanRho continuous_dickmanRho
              (a := ((k - 8 + r : ℕ) : ℝ) / 8) (b := ((k - 8 + r + 1 : ℕ) : ℝ) / 8)
              (by linarith) (by push_cast; linarith)
            rwa [show (((k - 8 + r + 1 : ℕ) : ℝ) / 8 - ((k - 8 + r : ℕ) : ℝ) / 8) / 2 =
              1 / 16 by push_cast; ring] at htr
          refine hstep_sum.trans_eq ?_
          simpa only [show k - 8 + 8 = k by omega, show k - 8 + 1 = k - 7 by omega] using
            sum_trapezoid_8 (fun n ↦ dickmanRho ((n : ℝ) / 8)) (k - 8)
        have hih0 := ih (k - 8) (by omega) (by omega)
        have hih_sum : ∑ r ∈ Finset.range 7, dickmanRho (((k - 7 + r : ℕ) : ℝ) / 8) ≤
            (∑ r ∈ Finset.range 7, (dickmanUpperNat (k - 7 + r) : ℝ)) / 10 ^ 9 := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun r hr ↦ ih (k - 7 + r) (by simp at hr; omega)
            (by simp at hr; omega)
        have hrec := dickmanUpperNat_rec_check ⟨k - 17, by omega⟩
        simp only [show k - 17 + 17 = k by omega] at hrec
        have hrecR : (dickmanUpperNat (k - 8) : ℝ) +
            2 * ∑ r ∈ Finset.range 7, (dickmanUpperNat (k - 7 + r) : ℝ) ≤
            (2 * (k : ℝ) - 1) * (dickmanUpperNat k : ℝ) := by
          have hcast := (Nat.cast_le (α := ℝ)).mpr hrec
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)] at hcast; exact hcast
        refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 2 * (k : ℝ) - 1)
        calc
          (2 * (k : ℝ) - 1) * dickmanRho ((k : ℝ) / 8)
            ≤ ((dickmanUpperNat (k - 8) : ℝ) +
                2 * ∑ r ∈ Finset.range 7, (dickmanUpperNat (k - 7 + r) : ℝ)) / 10 ^ 9 := by
              linarith
          _ ≤ ((2 * (k : ℝ) - 1) * (dickmanUpperNat k : ℝ)) / 10 ^ 9 :=
              div_le_div_of_nonneg_right hrecR (by positivity)
          _ = (2 * (k : ℝ) - 1) * ((dickmanUpperNat k : ℝ) / 10 ^ 9) := by ring

private lemma rpow_neg_self_eq_exp {t : ℝ} (ht : 0 < t) :
    t ^ (-t) = Real.exp (-t * Real.log t) := by
  rw [Real.rpow_def_of_pos ht, mul_comm]

private lemma hasDerivAt_rpow_neg_self {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.log x))
      (-Real.exp (-t * Real.log t) * (1 + Real.log t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * Real.log x) (-(1 + Real.log t)) t := by
    refine ((hasDerivAt_neg t).fun_mul (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
    field_simp [ht.ne']; ring
  exact h1.exp.congr_deriv (by ring)

private lemma tangent_le_rpow_neg_self {c t : ℝ} (hc : 1 ≤ c) (ht : 1 ≤ t) :
    c ^ (-c) * (1 - (1 + Real.log c) * (t - c)) ≤ t ^ (-t) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [rpow_neg_self_eq_exp hc0, rpow_neg_self_eq_exp (zero_lt_one.trans_le ht)]
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x * Real.log x)
  let g' : ℝ → ℝ := fun x ↦ -g x * (1 + Real.log x)
  have hdg' : ∀ x : ℝ, 0 < x → HasDerivAt g'
      (Real.exp (-x * Real.log x) * ((1 + Real.log x) ^ 2 - x⁻¹)) x := fun x hx ↦
    ((hasDerivAt_rpow_neg_self hx).fun_neg.fun_mul
      ((Real.hasDerivAt_log hx.ne').const_add (1 : ℝ))).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (hdg' x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdg' x (zero_lt_one.trans (by simpa using hx))).differentiableAt
        |>.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hdg' x (zero_lt_one.trans hx)).deriv]
    have hlog := Real.log_nonneg hx.le
    have hinv := inv_le_one_of_one_le₀ hx.le
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
  let h : ℝ → ℝ := fun x ↦ g x - g c - g' c * (x - c)
  have hdh : ∀ x : ℝ, 0 < x → HasDerivAt h (g' x - g' c) x := fun x hx ↦
    (((hasDerivAt_rpow_neg_self hx).sub_const (g c)).fun_sub
      (((hasDerivAt_id' x).sub_const c).const_mul (g' c))).congr_deriv (by simp [g', g])
  have hh_nonneg : 0 ≤ h t := by
    rcases le_total t c with htc | hct
    · have hanti : AntitoneOn h (Icc 1 c) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 1 c)
          (fun x hx ↦ (hdh x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ ?_) fun x hx ↦ ?_
        · rw [interior_Icc] at hx
          exact (hdh x (zero_lt_one.trans hx.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hx; rw [(hdh x (zero_lt_one.trans hx.1)).deriv]
          exact sub_nonpos.mpr (hg'_mono hx.1.le hc hx.2.le)
      simpa [h] using hanti ⟨ht, htc⟩ ⟨hc, le_rfl⟩ htc
    · have hmono : MonotoneOn h (Ici c) :=
        monotoneOn_of_deriv_nonneg (convex_Ici c)
          (fun x hx ↦ (hdh x (hc0.trans_le hx)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hdh x (hc0.trans (by simpa using hx))).differentiableAt
            |>.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hdh x (hc0.trans hx)).deriv]
          exact sub_nonneg.mpr (hg'_mono hc (hc.trans hx.le) hx.le)
      simpa [h] using hmono le_rfl hct hct
  dsimp only [h, g, g'] at hh_nonneg; linarith

private lemma chord_tangent_check_Icc_six_seven :
    ∀ j : Fin 8,
      let k : ℕ := j.1 + 48
      let D : ℤ := 30720
      let a : ℤ := (2 * (k : ℤ) - 95) * (864 + 5 * (2 * (k : ℤ) + 1))
      let q : ℤ := 6 * D ^ 3 - 6 * a * D ^ 2 + 3 * a ^ 2 * D - a ^ 3
      (dickmanUpperNat k : ℤ) * 46656 * (6 * D ^ 3) ^ 4 * 1600 < 10 ^ 9 * q ^ 4 * 1879 ∧
      (dickmanUpperNat (k + 1) : ℤ) * 46656 * (6 * D ^ 3) ^ 4 * 7680 <
        10 ^ 9 * q ^ 4 * (6336 - 5 * (2 * (k : ℤ) - 95)) := by
  decide

private lemma log_six_bounds : (179 / 100 : ℝ) < Real.log 6 ∧ Real.log 6 < 9 / 5 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma dickmanRho_lt_rpow_neg_self_Icc_six_seven {t : ℝ} (ht6 : 6 ≤ t) (ht7 : t ≤ 7) :
    dickmanRho t < t ^ (-t) := by
  have hfloor : ∃ j : Fin 8, (((j.1 + 48 : ℕ) : ℝ) / 8) ≤ t ∧
      t ≤ (((j.1 + 49 : ℕ) : ℝ) / 8) := by
    by_cases h7 : t = 7
    · exact ⟨⟨7, by omega⟩, by norm_num [h7], by norm_num [h7]⟩
    · let m : ℕ := ⌊8 * t⌋₊
      have hm_lo : 48 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
      have hm_hi : m < 56 :=
        (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith [lt_of_le_of_ne ht7 h7])
      refine ⟨⟨m - 48, by omega⟩, ?_, ?_⟩
      · rw [show m - 48 + 48 = m by omega, div_le_iff₀ (by norm_num)]
        linarith [Nat.floor_le (by linarith : 0 ≤ 8 * t)]
      · rw [show m - 48 + 49 = m + 1 by omega, le_div_iff₀ (by norm_num)]
        push_cast; linarith [Nat.lt_floor_add_one (8 * t)]
  rcases hfloor with ⟨j, hlo, hhi⟩
  set k : ℕ := j.1 + 48; set a : ℝ := (k : ℝ) / 8; set b : ℝ := ((k + 1 : ℕ) : ℝ) / 8
  set c : ℝ := (2 * (k : ℝ) + 1) / 16
  have ha_ge6 : 6 ≤ a := by
    dsimp only [a, k]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 48 ≤ j.1 + 48)
  have hb_le7 : b ≤ 7 := by
    dsimp only [b, k]; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : j.1 + 48 + 1 ≤ 56)
  have hc_mid : c = (a + b) / 2 := by dsimp only [a, b, c]; push_cast; ring
  have hba : b - a = 1 / 8 := by dsimp only [a, b]; push_cast; ring
  have hc6 : 6 ≤ c := by linarith
  have hc7 : c ≤ 7 := by linarith
  have hc0 : 0 < c := by linarith
  have hlogc_hi : Real.log c ≤ 9 / 5 + (c - 6) / 6 := by
    have hdiv : Real.log c = Real.log 6 + Real.log (c / 6) := by
      rw [← Real.log_mul (by norm_num) (by linarith), mul_div_cancel₀ _ (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < c / 6), log_six_bounds.2]
  have hlogc_lo : (179 / 100 : ℝ) ≤ Real.log c :=
    log_six_bounds.1.le.trans (Real.log_le_log (by norm_num) hc6)
  set y : ℝ := (c - 6) * (9 / 5 + c / 6) / 4
  have hpoly_nn : 0 ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 := by
    have : 0 ≤ y := by dsimp only [y]; nlinarith
    have : y ≤ 1 := by dsimp only [y]; nlinarith
    nlinarith
  have hgc_lo : (1 / 46656 : ℝ) * (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ^ 4 ≤ c ^ (-c) := by
    rw [rpow_neg_self_eq_exp hc0]
    have hEc : c * Real.log c - 6 * Real.log 6 ≤ (c - 6) * (9 / 5 + c / 6) := by
      have hdiv : Real.log c - Real.log 6 = Real.log (c / 6) :=
        (Real.log_div hc0.ne' (by norm_num)).symm
      have h2 := mul_le_mul_of_nonneg_left log_six_bounds.2.le (by linarith : 0 ≤ c - 6)
      have h3 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by linarith : 0 < c / 6)) hc0.le
      nlinarith
    have h66 : (1 / 46656 : ℝ) = Real.exp (-6 * Real.log 6) := by
      rw [neg_mul, Real.exp_neg, show (6 : ℝ) * Real.log 6 = (6 : ℕ) * Real.log 6 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
    have hexp_lo : (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ^ 4 ≤ Real.exp (-(c - 6) * (9 / 5 + c / 6)) := by
      calc (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ^ 4
          ≤ (Real.exp (-y)) ^ 4 :=
            pow_le_pow_left₀ hpoly_nn (exp_neg_ge_cubic (by dsimp only [y]; nlinarith)) 4
        _ = Real.exp (4 * (-y)) := (Real.exp_nat_mul (-y) 4).symm
        _ = Real.exp (-(c - 6) * (9 / 5 + c / 6)) := by congr 1; dsimp only [y]; ring
    calc (1 / 46656 : ℝ) * (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ^ 4
        ≤ (1 / 46656 : ℝ) * Real.exp (-(c - 6) * (9 / 5 + c / 6)) :=
          mul_le_mul_of_nonneg_left hexp_lo (by positivity)
      _ = Real.exp (-6 * Real.log 6 + -(c - 6) * (9 / 5 + c / 6)) := by rw [h66, ← Real.exp_add]
      _ ≤ Real.exp (-c * Real.log c) := Real.exp_le_exp.mpr (by linarith)
  have hU_ab : (dickmanUpperNat k : ℝ) / 10 ^ 9 < c ^ (-c) * (1 - (1 + Real.log c) * (a - c)) ∧
      (dickmanUpperNat (k + 1) : ℝ) / 10 ^ 9 < c ^ (-c) * (1 - (1 + Real.log c) * (b - c)) := by
    have hchk := chord_tangent_check_Icc_six_seven j; dsimp only at hchk
    set D : ℤ := 30720
    set ai : ℤ := (2 * (k : ℤ) - 95) * (864 + 5 * (2 * (k : ℤ) + 1))
    set qi : ℤ := 6 * D ^ 3 - 6 * ai * D ^ 2 + 3 * ai ^ 2 * D - ai ^ 3
    have hq_eq : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 = (qi : ℝ) / (6 * (D : ℝ) ^ 3) := by
      have hy_eq : y = (ai : ℝ) / (D : ℝ) := by dsimp only [y, c, ai, D]; push_cast; ring
      rw [hy_eq]; dsimp only [qi, D]; push_cast; field_simp; ring
    have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp only [D]; positivity
    have hfrac_lt : ∀ (N F M : ℝ), 0 < M →
        N * 46656 * (6 * (D : ℝ) ^ 3) ^ 4 * M < 10 ^ 9 * (qi : ℝ) ^ 4 * F →
        N / 10 ^ 9 < (1 / 46656 : ℝ) * (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ^ 4 * (F / M) := by
      intro N F M hM hlt; rw [hq_eq, div_pow, ← sub_pos]
      have heq : (1 / 46656 : ℝ) * ((qi : ℝ) ^ 4 / (6 * (D : ℝ) ^ 3) ^ 4) * (F / M) - N / 10 ^ 9 =
          (10 ^ 9 * (qi : ℝ) ^ 4 * F - N * 46656 * (6 * (D : ℝ) ^ 3) ^ 4 * M) /
            (10 ^ 9 * 46656 * (6 * (D : ℝ) ^ 3) ^ 4 * M) := by field_simp [hDpos.ne', hM.ne']
      rw [heq]; exact div_pos (by linarith) (by positivity)
    constructor
    · have h1 := hfrac_lt (dickmanUpperNat k : ℝ) 1879 1600 (by norm_num)
        (by exact_mod_cast hchk.1)
      have hfac : (1879 / 1600 : ℝ) ≤ 1 - (1 + Real.log c) * (a - c) := by
        rw [show a - c = -(1 / 16 : ℝ) by linarith]; linarith
      exact h1.trans_le ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans
        (mul_le_mul_of_nonneg_right hgc_lo (by linarith)))
    · have h1 := hfrac_lt (dickmanUpperNat (k + 1) : ℝ) (6336 - 5 * (2 * (k : ℝ) - 95)) 7680
        (by norm_num) (by exact_mod_cast hchk.2)
      have hfac : (6336 - 5 * (2 * (k : ℝ) - 95)) / 7680 ≤ 1 - (1 + Real.log c) * (b - c) := by
        rw [show b - c = 1 / 16 by linarith]
        have : c - 6 = (2 * (k : ℝ) - 95) / 16 := by dsimp only [c]; ring
        linarith
      have hfac_nn : 0 ≤ (6336 - 5 * (2 * (k : ℝ) - 95)) / 7680 := by
        have : (k : ℝ) ≤ 55 := by exact_mod_cast (show j.1 + 48 ≤ 55 by omega)
        linarith
      exact h1.trans_le ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans
        (mul_le_mul_of_nonneg_right hgc_lo (hfac_nn.trans hfac)))
  have hrho_a := (dickmanRho_le_upperNat k (by omega)).trans_lt hU_ab.1
  have hrho_b := (dickmanRho_le_upperNat (k + 1) (by omega)).trans_lt hU_ab.2
  set w1 : ℝ := (b - t) / (b - a); set w2 : ℝ := (t - a) / (b - a)
  have hw1 : 0 ≤ w1 := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ w2 := div_nonneg (by linarith) (by linarith)
  have hwsum : w1 + w2 = 1 := by dsimp only [w1, w2]; rw [hba]; linarith
  have hwpt : w1 * a + w2 * b = t := by
    have hb_eq : b = a + 1 / 8 := by linarith
    dsimp only [w1, w2]; rw [hba, hb_eq]; ring
  have hconv : dickmanRho t ≤ w1 * dickmanRho a + w2 * dickmanRho b := by
    simpa only [smul_eq_mul, hwpt] using
      convexOn_dickmanRho.2 (by linarith : (1 : ℝ) ≤ a) (by linarith : (1 : ℝ) ≤ b) hw1 hw2 hwsum
  have hlin : w1 * (c ^ (-c) * (1 - (1 + Real.log c) * (a - c))) +
      w2 * (c ^ (-c) * (1 - (1 + Real.log c) * (b - c))) =
      c ^ (-c) * (1 - (1 + Real.log c) * (t - c)) := by
    have htc : w1 * (a - c) + w2 * (b - c) = t - c := by
      calc w1 * (a - c) + w2 * (b - c) = (w1 * a + w2 * b) - (w1 + w2) * c := by ring
        _ = t - c := by rw [hwpt, hwsum, one_mul]
    calc w1 * (c ^ (-c) * (1 - (1 + Real.log c) * (a - c))) +
          w2 * (c ^ (-c) * (1 - (1 + Real.log c) * (b - c)))
        = c ^ (-c) * ((w1 + w2) - (1 + Real.log c) * (w1 * (a - c) + w2 * (b - c))) := by ring
      _ = c ^ (-c) * (1 - (1 + Real.log c) * (t - c)) := by rw [hwsum, htc]
  have hstrict : w1 * dickmanRho a + w2 * dickmanRho b <
      c ^ (-c) * (1 - (1 + Real.log c) * (t - c)) := by
    rw [← hlin]
    rcases eq_or_lt_of_le hw1 with hw10 | hw1p
    · have hw21 : w2 = 1 := by linarith
      rw [← hw10, hw21, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]; exact hrho_b
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hrho_a hw1p)
        (mul_le_mul_of_nonneg_left hrho_b.le hw2)
  exact hconv.trans_lt (hstrict.trans_le (tangent_le_rpow_neg_self (by linarith) (by linarith)))

private lemma continuousOn_rpow_neg_self {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ t ^ (-t)) (Icc a b) := by
  have hlog : ContinuousOn Real.log (Icc a b) :=
    Real.continuousOn_log.mono fun x (hx : x ∈ Icc a b) ↦ (ha.trans_le hx.1).ne'
  exact (Real.continuousOn_exp.comp (continuousOn_neg.mul hlog) (mapsTo_univ _ _)).congr
    fun t ht ↦ rpow_neg_self_eq_exp (ha.trans_le ht.1)

private lemma exists_least_ge_of_continuousOn {f g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hf : ContinuousOn f (Icc a u)) (hg : ContinuousOn g (Icc a u)) (hge : g u ≤ f u) :
    ∃ u₀ ∈ Icc a u, g u₀ ≤ f u₀ ∧ (∀ t ∈ Ico a u₀, f t < g t) ∧ (a < u₀ → f u₀ ≤ g u₀) := by
  let Z : Set ℝ := Icc a u ∩ {t : ℝ | g t ≤ f t}
  have hZ : IsClosed Z := by
    have hpre :=
      (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    convert hpre using 1; ext t; simp [Z, sub_nonneg]
  rcases (isCompact_Icc.of_isClosed_subset hZ fun _ ht ↦ ht.1).exists_isLeast
    ⟨u, ⟨hau, le_rfl⟩, hge⟩ with ⟨u₀, ⟨hu₀, hu₀_ge⟩, hu₀_min⟩
  have hlt : ∀ t ∈ Ico a u₀, f t < g t := fun t ht ↦ by
    by_contra h; push Not at h
    exact not_le.mpr ht.2 (hu₀_min ⟨⟨ht.1, ht.2.le.trans hu₀.2⟩, h⟩)
  refine ⟨u₀, hu₀, hu₀_ge, hlt, fun ha_lt ↦ ?_⟩
  have hsub : 𝓝[<] u₀ ≤ 𝓝[Icc a u] u₀ := nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset (Ioo_mem_nhdsLT ha_lt) fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hu₀.2⟩)
  exact le_of_tendsto_of_tendsto ((hf u₀ hu₀).mono_left hsub) ((hg u₀ hu₀).mono_left hsub)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT ha_lt) fun s hs ↦ (hlt s ⟨hs.1.le, hs.2⟩).le)

private lemma integral_rpow_neg_self_lt {u : ℝ} (hu : 6 ≤ u) :
    ∫ t in (u - 1)..u, t ^ (-t) < u * u ^ (-u) := by
  have hu0 : 0 < u := by linarith
  set L : ℝ := 1 + Real.log u
  have hL_gt_e : Real.exp 1 < L := by
    linarith [Real.log_le_log (by norm_num) hu, log_six_bounds.1, Real.exp_one_lt_d9]
  have hL_pos : 0 < L := (Real.exp_pos 1).trans hL_gt_e
  have hpoint : ∀ t ∈ Icc (u - 1) u, t ^ (-t) ≤ u ^ (-u) * Real.exp (L * (u - t)) := by
    intro t ht
    rw [rpow_neg_self_eq_exp (by linarith [ht.1]), rpow_neg_self_eq_exp hu0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    let φ : ℝ → ℝ := fun x ↦ x * Real.log x - u * Real.log u - L * (x - u)
    have hdφ : ∀ x : ℝ, 0 < x → HasDerivAt φ (Real.log x - Real.log u) x := fun x hx ↦ by
      have h1 := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne')).sub_const
        (u * Real.log u)
      have h2 := ((hasDerivAt_id' x).sub_const u).const_mul L
      refine (h1.fun_sub h2).congr_deriv ?_; dsimp only [L]; field_simp [hx.ne']; ring
    have hanti : AntitoneOn φ (Icc (u - 1) u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx ↦ (hdφ x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        exact (hdφ x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx; rw [(hdφ x (by linarith [hx.1])).deriv]
        exact sub_nonpos.mpr (Real.log_le_log (by linarith [hx.1]) hx.2.le)
    have hle := hanti ht ⟨by linarith, le_rfl⟩ ht.2
    simp only [φ, sub_self, mul_zero] at hle; linarith
  have hint_exp : ∫ t in (u - 1)..u, Real.exp (L * (u - t)) = (Real.exp 1 * u - 1) / L := by
    have h := integral_eq_sub_of_hasDerivAt (a := u - 1) (b := u)
      (f := fun t ↦ -Real.exp (L * (u - t)) / L) (f' := fun t ↦ Real.exp (L * (u - t)))
      (fun t _ ↦ ((((hasDerivAt_id' t).const_sub u).const_mul L).exp.fun_neg.div_const L)
        |>.congr_deriv (by field_simp [hL_pos.ne']))
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).intervalIntegrable _ _)
    rw [h, show L * (u - u) = 0 by ring, show L * (u - (u - 1)) = L by ring, Real.exp_zero]
    have hexpL : Real.exp L = Real.exp 1 * u := by
      dsimp only [L]; rw [Real.exp_add, Real.exp_log hu0]
    rw [hexpL]; ring
  have hle : ∫ t in (u - 1)..u, t ^ (-t) ≤ u ^ (-u) * ((Real.exp 1 * u - 1) / L) := by
    calc ∫ t in (u - 1)..u, t ^ (-t)
        ≤ ∫ t in (u - 1)..u, u ^ (-u) * Real.exp (L * (u - t)) :=
          integral_mono_on (by linarith)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (continuousOn_rpow_neg_self (by linarith)).integrableOn_Icc)
            ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id)))).intervalIntegrable _ _) hpoint
      _ = u ^ (-u) * ((Real.exp 1 * u - 1) / L) := by
        rw [intervalIntegral.integral_const_mul, hint_exp]
  have hfrac : (Real.exp 1 * u - 1) / L < u := by rw [div_lt_iff₀ hL_pos]; nlinarith
  exact hle.trans_lt (by
    have := mul_lt_mul_of_pos_left hfrac (Real.rpow_pos_of_pos hu0 (-u)); linarith)

/-- **De Bruijn's upper bound on the Dickman function**: for every $u \ge 6$,
$\rho(u) < u^{-u}$. -/
theorem dickmanRho_lt_rpow_neg_self {u : ℝ} (hu : 6 ≤ u) : dickmanRho u < u ^ (-u) := by
  by_contra hge; push Not at hge
  rcases exists_least_ge_of_continuousOn hu continuous_dickmanRho.continuousOn
      (continuousOn_rpow_neg_self (by norm_num)) hge with ⟨u₀, hu₀, hu₀_ge, hu₀_lt, hu₀_le⟩
  have hu₀_gt7 : 7 < u₀ := by
    by_contra hle7; push Not at hle7
    exact not_lt.mpr hu₀_ge (dickmanRho_lt_rpow_neg_self_Icc_six_seven hu₀.1 hle7)
  have hle_on : ∀ t ∈ Icc (u₀ - 1) u₀, dickmanRho t ≤ t ^ (-t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hu₀_le (by linarith)
    · exact (hu₀_lt t ⟨by linarith [ht.1], hlt⟩).le
  have hmul : u₀ * dickmanRho u₀ < u₀ * u₀ ^ (-u₀) := by
    rw [mul_dickmanRho_eq_integral (by linarith)]
    calc ∫ t in (u₀ - 1)..u₀, dickmanRho t
        ≤ ∫ t in (u₀ - 1)..u₀, t ^ (-t) :=
          integral_mono_on (by linarith) (continuous_dickmanRho.intervalIntegrable _ _)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (continuousOn_rpow_neg_self (by linarith)).integrableOn_Icc) hle_on
      _ < u₀ * u₀ ^ (-u₀) := integral_rpow_neg_self_lt (by linarith)
  exact not_lt.mpr hu₀_ge (lt_of_mul_lt_mul_left hmul (by linarith))

/-- For every $u \ge 6$, the Dickman logarithmic excess is strictly negative: $a(u) < 0$. -/
theorem dickmanLogExcessA_neg {u : ℝ} (hu : 6 ≤ u) : dickmanLogExcessA u < 0 := by
  have hu0 : 0 < u := by linarith
  have hlt := dickmanRho_lt_rpow_neg_self hu
  rw [rpow_neg_self_eq_exp hu0] at hlt
  have hlog : Real.log (dickmanRho u) < -u * Real.log u := by
    simpa [Real.log_exp] using Real.log_lt_log (dickmanRho_pos u) hlt
  dsimp only [dickmanLogExcessA]
  have hdiv : Real.log (dickmanRho u) / u < -Real.log u := by rw [div_lt_iff₀ hu0]; linarith
  linarith

/-- For every $u \ge 6$, the Dickman tail logarithmic excess satisfies $b(u) < 0$. -/
theorem dickmanLogExcessB_neg {u : ℝ} (hu : 6 ≤ u) : dickmanLogExcessB u < 0 :=
  (dickmanLogExcessB_lt_dickmanLogExcessA (by linarith)).trans (dickmanLogExcessA_neg hu)

/-! ### Exact Evaluations at $u = 3$, Euler--Maclaurin Bounds, and Furry's Approximation -/

private lemma intervalIntegrable_log_sub_one_div_two_three :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (t - 1) / t) volume 2 3 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  exact ((Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
    (by linarith [ht.1] : t - 1 ≠ 0)).div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1])
    |>.integrableOn_Icc

private lemma intervalIntegrable_inv_two_three :
    IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 2 3 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  exact ((continuousOn_inv₀ : ContinuousOn (fun t : ℝ ↦ t⁻¹) {0}ᶜ).mono
    fun t (ht : t ∈ Icc (2 : ℝ) 3) ↦ (by linarith [ht.1] : t ≠ 0)).integrableOn_Icc

private lemma integral_inv_two_three : ∫ t in (2 : ℝ)..3, (t : ℝ)⁻¹ = Real.log 3 - Real.log 2 := by
  have h0 : (0 : ℝ) ∉ uIcc 2 3 := by rw [uIcc_of_le (by norm_num)]; intro h; linarith [h.1]
  rw [integral_inv h0, Real.log_div (by norm_num) (by norm_num)]

private lemma integral_log_sub_one_div_two_three :
    ∫ t in (2 : ℝ)..3, Real.log (t - 1) / t =
      Real.log 2 * Real.log (3 / 2) - (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) := by
  let P2 : ℝ → ℝ := fun t ↦
    ((Real.log t) ^ 2 - Real.pi ^ 2 / 6) / 2 + MultipleZeta.polylog 2 (1 / t)
  have hftc : ∫ t in (2 : ℝ)..3, Real.log (t - 1) / t = P2 3 - P2 2 := by
    refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      intervalIntegrable_log_sub_one_div_two_three
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1t : 1 / t ≠ 0 := one_div_ne_zero ht0.ne'
    have h1t_abs : |1 / t| < 1 := by
      rw [abs_of_pos (one_div_pos.mpr ht0), div_lt_one ht0]; linarith [ht.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ ((Real.log x) ^ 2 - Real.pi ^ 2 / 6) / 2)
        (Real.log t / t) t :=
      ((((Real.hasDerivAt_log ht0.ne').fun_pow 2).sub_const _).div_const 2).congr_deriv
        (by field_simp [ht0.ne']; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 2 (1 / x))
        (Real.log (1 - 1 / t) / t) t := by
      have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / t ^ 2)) t := by
        simpa [one_div, neg_div] using hasDerivAt_inv ht0.ne'
      exact ((MultipleZeta.hasDerivAt_polylog_two h1t h1t_abs).comp t hinv).congr_deriv
        (by field_simp [ht0.ne'])
    refine (hd1.fun_add hd2).congr_deriv ?_
    have hlog : Real.log t + Real.log (1 - 1 / t) = Real.log (t - 1) := by
      rw [← Real.log_mul ht0.ne' (by
        have : 1 / t < 1 := (div_lt_one ht0).mpr (by linarith [ht.1]); linarith)]
      congr 1; field_simp [ht0.ne']
    rw [← add_div, hlog]
  have hP2_two : P2 2 = 0 := by dsimp only [P2]; rw [MultipleZeta.polylog_two_one_half]; ring
  have hlanden := MultipleZeta.polylog_two_landen (z := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hdup := MultipleZeta.polylog_add_polylog_neg (k := 2) (z := (1 / 2 : ℝ))
    (Or.inl ⟨le_rfl, by norm_num⟩)
  have hhalf := MultipleZeta.polylog_two_one_half
  rw [show -(1 / 3 : ℝ) / (1 - 1 / 3) = -(1 / 2) by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)] at hlanden
  rw [show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num] at hdup
  norm_num at hdup
  rw [hftc, hP2_two, sub_zero, Real.log_div (by norm_num) (by norm_num)]
  dsimp only [P2]; linarith

/-- Exact evaluation of the integrated Buchstab function at $u = 3$ (Furry's weight-2 formula):
$\sigma(3) = 1 + \log 3 + \log 2 \log(3/2) - \frac{1}{2}\mathrm{Li}_2(1/4)$. -/
theorem buchstabSigma_three :
    SmoothNumbers.buchstabSigma 3 =
      1 + Real.log 3 + Real.log 2 * Real.log (3 / 2) -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) := by
  have h2 := SmoothNumbers.buchstabSigma_eq_one_add_integral (u := 2) (by norm_num)
  have h3 := SmoothNumbers.buchstabSigma_eq_one_add_integral (u := 3) (by norm_num)
  have hadj := integral_add_adjacent_intervals
    (SmoothNumbers.intervalIntegrable_buchstabSigma_sub_one_div (a := 1) (b := 2)
      zero_lt_one (by norm_num))
    (SmoothNumbers.intervalIntegrable_buchstabSigma_sub_one_div (a := 2) (b := 3)
      (by norm_num) (by norm_num))
  have hcongr : (∫ t in (2 : ℝ)..3, SmoothNumbers.buchstabSigma (t - 1) / t) =
      ∫ t in (2 : ℝ)..3, (t⁻¹ + Real.log (t - 1) / t) := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    rw [SmoothNumbers.buchstabSigma_eq_one_add_log (by linarith [ht.1]) (by linarith [ht.2]),
      add_div, one_div]
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_inv_two_three
    intervalIntegrable_log_sub_one_div_two_three, integral_inv_two_three,
    integral_log_sub_one_div_two_three] at hadj
  rw [SmoothNumbers.buchstabSigma_two] at h2; linarith

/-- Exact evaluation of the Dickman function at $u = 3$:
$\rho(3) = 1 - \log 3 + \log 2 \log(3/2) - \frac{1}{2}\mathrm{Li}_2(1/4)$. -/
theorem dickmanRho_three :
    dickmanRho 3 =
      1 - Real.log 3 + Real.log 2 * Real.log (3 / 2) -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) := by
  have h2 := dickmanRho_eq_one_sub_integral (u := 2) (by norm_num)
  have h3 := dickmanRho_eq_one_sub_integral (u := 3) (by norm_num)
  have hadj := integral_add_adjacent_intervals
    (intervalIntegrable_dickmanRho_sub_one_div (a := 1) (b := 2) zero_lt_one (by norm_num))
    (intervalIntegrable_dickmanRho_sub_one_div (a := 2) (b := 3) (by norm_num) (by norm_num))
  have hcongr : (∫ t in (2 : ℝ)..3, dickmanRho (t - 1) / t) =
      ∫ t in (2 : ℝ)..3, (t⁻¹ - Real.log (t - 1) / t) := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    rw [dickmanRho_eq_one_sub_log (by linarith [ht.1]) (by linarith [ht.2]), sub_div, one_div]
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_inv_two_three
    intervalIntegrable_log_sub_one_div_two_three, integral_inv_two_three,
    integral_log_sub_one_div_two_three] at hadj
  rw [dickmanRho_two] at h2; linarith

/-- Exact formula for the Mertens discrepancy at $u = 3$:
$\Delta(3) = 4 e^{-\gamma} - 1 - \log 3 - \log 2 \log(3/2) + \frac{1}{2}\mathrm{Li}_2(1/4)$. -/
theorem mertensDiscrepancy_three :
    mertensDiscrepancy 3 =
      4 * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log 3 -
        Real.log 2 * Real.log (3 / 2) + (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) := by
  rw [mertensDiscrepancy, buchstabSigma_three]; ring

private noncomputable def em4Aux (t : ℝ) : ℝ :=
  2 * t / (1 - t ^ 2) - 4 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) +
    16 * t ^ 5 * (1 + t ^ 2) / (15 * (1 - t ^ 2) ^ 4) - Real.log ((1 + t) / (1 - t))

private lemma hasDerivAt_em4Aux {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt em4Aux (64 * t ^ 6 * (5 - t ^ 2) / (15 * (1 - t ^ 2) ^ 5)) t := by
  have h1t : 1 - t ≠ 0 := by linarith
  have h1pt : 1 + t ≠ 0 := by linarith
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := h1t2_pos.ne'
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    simpa using ((hasDerivAt_id' t).fun_pow 2).const_sub (1 : ℝ)
  have h1 := ((hasDerivAt_id' t).const_mul 2).fun_div hden h1t2
  have h2 := (((hasDerivAt_id' t).fun_pow 3).const_mul 4).fun_div
    ((hden.fun_pow 2).const_mul 3) (by positivity)
  have h3 := ((((hasDerivAt_id' t).fun_pow 5).const_mul 16).fun_mul
    (((hasDerivAt_id' t).fun_pow 2).const_add 1)).fun_div
    ((hden.fun_pow 4).const_mul 15) (by positivity)
  have h4 : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    have hq := ((hasDerivAt_id' t).const_add 1).fun_div ((hasDerivAt_id' t).const_sub 1) h1t
    exact (hq.log (div_ne_zero h1pt h1t)).congr_deriv (by field_simp [h1t, h1pt, h1t2]; ring)
  exact (((h1.fun_sub h2).fun_add h3).fun_sub h4).congr_deriv (by simp; field_simp [h1t2]; ring)

private lemma em4_lower_step {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ em4Aux x := by
  have hmono : MonotoneOn em4Aux (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hasDerivAt_em4Aux ht.1 (ht.2.trans_lt hx1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact (hasDerivAt_em4Aux ht.1.le (ht.2.trans hx1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hasDerivAt_em4Aux ht.1.le (ht.2.trans hx1)).deriv]
      have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h5 : 0 ≤ 5 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  simpa [em4Aux] using hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

private lemma em4_upper_step {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    em4Aux x - 64 * x ^ 7 * (3 + 10 * x ^ 2 + 3 * x ^ 4) / (63 * (1 - x ^ 2) ^ 6) ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦
    em4Aux t - 64 * t ^ 7 * (3 + 10 * t ^ 2 + 3 * t ^ 4) / (63 * (1 - t ^ 2) ^ 6)
  have hdg : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt g (-(256 * t ^ 8 * (63 + 14 * t ^ 2 + 3 * t ^ 4)) /
        (105 * (1 - t ^ 2) ^ 7)) t := fun t ht0 ht1 ↦ by
    have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
    have h1t2 : 1 - t ^ 2 ≠ 0 := h1t2_pos.ne'
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_id' t).fun_pow 2).const_sub (1 : ℝ)
    have hnum_b := (((hasDerivAt_id' t).fun_pow 7).const_mul 64).fun_mul
      (((((hasDerivAt_id' t).fun_pow 2).const_mul 10).const_add 3).fun_add
        (((hasDerivAt_id' t).fun_pow 4).const_mul 3))
    have hden_b := (hden.fun_pow 6).const_mul 63
    exact ((hasDerivAt_em4Aux ht0 ht1).fun_sub (hnum_b.fun_div hden_b (by positivity))).congr_deriv
      (by simp; field_simp [h1t2]; ring)
  have hanti : AntitoneOn g (Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t ht ↦ (hdg t ht.1 (ht.2.trans_lt hx1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact (hdg t ht.1.le (ht.2.trans hx1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hdg t ht.1.le (ht.2.trans hx1)).deriv]
      have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonpos_of_nonpos_of_nonneg (by
        have : 0 ≤ 256 * t ^ 8 * (63 + 14 * t ^ 2 + 3 * t ^ 4) := by positivity
        linarith) (by positivity)
  simpa [g, em4Aux] using hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

private lemma eulerMascheroni_bounds :
    (577215662 / 10 ^ 9 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < 577215666 / 10 ^ 9 := by
  let a : ℕ → ℝ := fun n ↦
    (harmonic n : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2) -
      1 / (120 * (n : ℝ) ^ 4)
  let b : ℕ → ℝ := fun n ↦ a n + 1 / (252 * (n : ℝ) ^ 6)
  have hinv_pow : ∀ (c : ℝ) (p : ℕ), 1 ≤ p →
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (c * (n : ℝ) ^ p)) atTop (𝓝 0) := fun c p hp ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ p) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : p ≠ 0)] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow p
    have h1 : Tendsto (fun n : ℕ ↦ c⁻¹ * ((n : ℝ)⁻¹) ^ p) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := c⁻¹)).mul h0
    exact h1.congr fun n ↦ by rw [one_div, mul_inv, inv_pow]
  have htend_a : Tendsto a atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
      simpa using hinv_pow 2 1 le_rfl
    simpa [a] using
      (((Real.tendsto_harmonic_sub_log.sub h1).add (hinv_pow 12 2 (by omega))).sub
        (hinv_pow 120 4 (by omega)))
  have htend_b : Tendsto b atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [b] using htend_a.add (hinv_pow 252 6 (by omega))
  have hx_param : ∀ (k : ℕ) (x : ℝ), 1 ≤ k → x = 1 / (2 * (k : ℝ) + 1) →
      0 < x ∧ x < 1 ∧ (k : ℝ) = (1 - x) / (2 * x) ∧ (k : ℝ) + 1 = (1 + x) / (2 * x) := by
    intro k x hk hx; subst hx
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
    refine ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith,
      by field_simp [h2k]; ring, by field_simp [h2k]; ring⟩
  have ha_diff : ∀ k : ℕ, 1 ≤ k → a (k + 1) - a k = em4Aux (1 / (2 * (k : ℝ) + 1)) := by
    intro k hk
    set x : ℝ := 1 / (2 * (k : ℝ) + 1)
    rcases hx_param k x hk rfl with ⟨hx0, hx1, hk_eq, hk1_eq⟩
    have h1x : 1 - x ≠ 0 := by linarith
    have h1px : 1 + x ≠ 0 := by linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hlog : Real.log ((1 + x) / (1 - x)) = Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div (by positivity) (Nat.cast_pos.mpr hk).ne']
      congr 1; push_cast; rw [hk1_eq, hk_eq]; field_simp [hx0.ne', h1x]
    dsimp only [a, em4Aux]; rw [harmonic_succ, hlog]; push_cast; rw [hk1_eq, hk_eq]
    field_simp [hx0.ne', h1x, h1px, h1x2]; ring
  have ha12_le : a 12 ≤ Real.eulerMascheroniConstant := by
    have hmono : Monotone (fun m : ℕ ↦ a (m + 12)) := monotone_nat_of_le_succ fun m ↦ by
      rcases hx_param (m + 12) _ (by omega) rfl with ⟨hx0, hx1, _, _⟩
      linarith [ha_diff (m + 12) (by omega), em4_lower_step hx0.le hx1]
    exact hmono.ge_of_tendsto (htend_a.comp (tendsto_add_atTop_nat 12)) 0
  have hb12_ge : Real.eulerMascheroniConstant ≤ b 12 := by
    have hanti : Antitone (fun m : ℕ ↦ b (m + 12)) := antitone_nat_of_succ_le fun m ↦ by
      set k : ℕ := m + 12; set x : ℝ := 1 / (2 * (k : ℝ) + 1)
      rcases hx_param k x (by omega) rfl with ⟨hx0, hx1, hk_eq, hk1_eq⟩
      have h1x : 1 - x ≠ 0 := by linarith
      have h1px : 1 + x ≠ 0 := by linarith
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      have h6 : 1 / (252 * ((k + 1 : ℕ) : ℝ) ^ 6) - 1 / (252 * (k : ℝ) ^ 6) =
          -(64 * x ^ 7 * (3 + 10 * x ^ 2 + 3 * x ^ 4) / (63 * (1 - x ^ 2) ^ 6)) := by
        push_cast; rw [hk1_eq, hk_eq]; field_simp [hx0.ne', h1x, h1px, h1x2]; ring
      have hb_diff : b (k + 1) - b k =
          em4Aux x - 64 * x ^ 7 * (3 + 10 * x ^ 2 + 3 * x ^ 4) / (63 * (1 - x ^ 2) ^ 6) := by
        dsimp only [b]; linarith [ha_diff k (by omega)]
      linarith [em4_upper_step hx0.le hx1]
    exact hanti.le_of_tendsto (htend_b.comp (tendsto_add_atTop_nat 12)) 0
  have hH12 : (harmonic 12 : ℝ) = 86021 / 27720 := by norm_num [harmonic, Finset.sum_range_succ]
  have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = (2 * 2) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]; ring
  dsimp only [b, a] at ha12_le hb12_ge; norm_num [hH12, hlog12] at ha12_le hb12_ge
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma exp_neg_eulerMascheroni_bounds :
    (5614594829 / 10 ^ 10 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) ∧
      Real.exp (-Real.eulerMascheroniConstant) < 5614594854 / 10 ^ 10 := by
  have hg := eulerMascheroni_bounds
  have he0 := Real.exp_bound (x := (-577 / 1000 : ℝ)) (by norm_num) (n := 11) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he0
  norm_num at he0; rw [abs_le] at he0
  set y : ℝ := 577 / 1000 - Real.eulerMascheroniConstant
  have hy_lo : (-215666 / 10 ^ 9 : ℝ) < y := by dsimp only [y]; linarith
  have hy_hi : y < -215662 / 10 ^ 9 := by dsimp only [y]; linarith
  have hy_abs : |y| ≤ 3 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hey := Real.exp_bound (x := y) (hy_abs.trans (by norm_num)) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hey; norm_num at hey
  have hy3 : |y| ^ 3 * (2 / 9) ≤ 1 / 10 ^ 11 :=
    calc |y| ^ 3 * (2 / 9) ≤ (3 / 10000 : ℝ) ^ 3 * (2 / 9) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy_abs 3) (by norm_num)
      _ ≤ 1 / 10 ^ 11 := by norm_num
  have hey' : |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ 1 / 10 ^ 11 := hey.trans hy3
  rw [abs_le] at hey'
  have hq_lo : 1 + (-215666 / 10 ^ 9 : ℝ) + (-215666 / 10 ^ 9) ^ 2 / 2 < 1 + y + y ^ 2 / 2 := by
    nlinarith
  have hq_hi : 1 + y + y ^ 2 / 2 < 1 + (-215662 / 10 ^ 9 : ℝ) + (-215662 / 10 ^ 9) ^ 2 / 2 := by
    nlinarith
  have hsplit : Real.exp (-Real.eulerMascheroniConstant) =
      Real.exp (-577 / 1000) * Real.exp y := by rw [← Real.exp_add]; congr 1; dsimp only [y]; ring
  rw [hsplit]; constructor <;> nlinarith [Real.exp_pos (-577 / 1000 : ℝ), Real.exp_pos y]

private lemma polylog_two_quarter_bounds :
    (2676526389 / 10 ^ 10 : ℝ) < MultipleZeta.polylog 2 (1 / 4) ∧
      MultipleZeta.polylog 2 (1 / 4) < 2676526403 / 10 ^ 10 := by
  have hlo := MultipleZeta.polylog_two_sub_sum_Icc_nonneg (x := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) 12
  have hhi := MultipleZeta.polylog_two_sub_sum_Icc_le (x := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (n := 12) (by decide)
  have hIcc : Finset.Icc (1 : ℕ) 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  have hval : (2676526389 / 10 ^ 10 : ℝ) <
        ∑ j ∈ Finset.Icc (1 : ℕ) 12, (1 / 4 : ℝ) ^ j / (j : ℝ) ^ 2 ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 12, (1 / 4 : ℝ) ^ j / (j : ℝ) ^ 2) + (1 / 4 : ℝ) ^ 13 / 12 <
        2676526403 / 10 ^ 10 := by
    rw [hIcc]; norm_num [Finset.sum_insert, Finset.sum_singleton]
  norm_num at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Furry's Mertens approximation bounds**: $0 < \Delta(3) < 5 \cdot 10^{-6}$, expanded in
terms of $e^{-\gamma}$, $\log 2$, $\log 3$, and $\mathrm{Li}_2(1/4)$. -/
theorem furry_mertens_approx_bounds :
    0 < 4 * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log 3 -
        Real.log 2 * Real.log (3 / 2) + (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) ∧
      4 * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log 3 -
        Real.log 2 * Real.log (3 / 2) + (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) <
        5 / 10 ^ 6 := by
  have heg := exp_neg_eulerMascheroni_bounds; have hli := polylog_two_quarter_bounds
  rw [Real.log_div (by norm_num) (by norm_num)]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- **Furry's approximation to $e^{-\gamma}$**: the error of
$\frac{1}{4}\bigl(1 + \log 3 + \log 2 \log(3/2) - \frac{1}{2}\mathrm{Li}_2(1/4)\bigr)$ as an
approximation to $e^{-\gamma}$ is strictly less than $1.25 \times 10^{-6}$. -/
theorem furry_exp_neg_eulerMascheroni_approx :
    |Real.exp (-Real.eulerMascheroniConstant) -
      (1 + Real.log 3 + Real.log 2 * Real.log (3 / 2) -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4)) / 4| < 125 / 10 ^ 8 := by
  have hf := furry_mertens_approx_bounds; rw [abs_lt]; constructor <;> linarith

/-! ### Global Minimum of $\Delta$ and Super-Exponential Damping $|\Delta(u)| < u^{-u}$ -/

private lemma mertensDiscrepancy_one_two_shape :
    AntitoneOn mertensDiscrepancy (Icc 1 (Real.exp Real.eulerMascheroniConstant)) ∧
    MonotoneOn mertensDiscrepancy (Icc (Real.exp Real.eulerMascheroniConstant) 2) := by
  have hd : ∀ t ∈ Ioo (1 : ℝ) 2,
      HasDerivAt mertensDiscrepancy (Real.exp (-Real.eulerMascheroniConstant) - t⁻¹) t := fun t ht ↦
    (hasDerivAt_mertensDiscrepancy ht.1).congr_deriv (by
      dsimp only [mertensDiscrepancy]
      rw [SmoothNumbers.buchstabSigma_of_le_one (by linarith [ht.2])]
      field_simp [(by linarith [ht.1] : t ≠ 0)]; ring)
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hd t ⟨ht.1, ht.2.trans exp_eulerMascheroni_lt_two⟩).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hd t ⟨ht.1, ht.2.trans exp_eulerMascheroni_lt_two⟩).deriv, sub_nonpos, Real.exp_neg]
        exact inv_anti₀ (zero_lt_one.trans ht.1) ht.2.le),
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hd t ⟨one_lt_exp_eulerMascheroni.trans ht.1, ht.2⟩).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hd t ⟨one_lt_exp_eulerMascheroni.trans ht.1, ht.2⟩).deriv, sub_nonneg, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) ht.1.le)⟩

private lemma mertensDiscrepancy_endpoints_one_two :
    0 < mertensDiscrepancy 1 ∧ mertensDiscrepancy 1 < 13 / 100 ∧
    -16 / 1000 < mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) ∧
    mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) < -15 / 1000 ∧
    -88 / 10000 < mertensDiscrepancy 2 ∧ mertensDiscrepancy 2 < -87 / 10000 := by
  have hg := eulerMascheroni_bounds; have heg := exp_neg_eulerMascheroni_bounds
  have h1 : mertensDiscrepancy 1 = 2 * Real.exp (-Real.eulerMascheroniConstant) - 1 := by
    rw [mertensDiscrepancy_eq_of_mem_Icc le_rfl (by norm_num), Real.log_one]; ring
  have h2 : mertensDiscrepancy 2 =
      3 * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log 2 := by
    rw [mertensDiscrepancy_eq_of_mem_Icc (by norm_num) le_rfl]; ring
  have he := mertensDiscrepancy_exp_eulerMascheroni
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith [Real.log_two_lt_d9], by linarith [Real.log_two_gt_d9]⟩

private lemma mertensDiscrepancy_Icc_two_three_abs_lt :
    ∀ u ∈ Icc (2 : ℝ) 3, |mertensDiscrepancy u| < 9 / 1000 := by
  have hev := mertensDiscrepancy_endpoints_one_two; have hshape := mertensDiscrepancy_one_two_shape
  have hf := furry_mertens_approx_bounds; rw [← mertensDiscrepancy_three] at hf
  rcases intermediate_value_Icc' one_lt_exp_eulerMascheroni.le
    continuous_mertensDiscrepancy.continuousOn ⟨by linarith [hev.2.2.2.1], hev.1.le⟩ with
    ⟨u₁, hu₁, hu₁0⟩
  have hu₁_lt2 : u₁ < 2 := hu₁.2.trans_lt exp_eulerMascheroni_lt_two
  have hpos1 : ∀ s ∈ Icc (1 : ℝ) u₁, 0 ≤ mertensDiscrepancy s := fun s hs ↦ by
    linarith [hshape.1 ⟨hs.1, hs.2.trans hu₁.2⟩ hu₁ hs.2]
  have hneg1 : ∀ s ∈ Icc u₁ 2, mertensDiscrepancy s ≤ 0 := fun s hs ↦ by
    by_cases hseg : s ≤ Real.exp Real.eulerMascheroniConstant
    · linarith [hshape.1 hu₁ ⟨hu₁.1.trans hs.1, hseg⟩ hs.1]
    · push Not at hseg
      linarith [hshape.2 ⟨hseg.le, hs.2⟩ ⟨exp_eulerMascheroni_lt_two.le, le_rfl⟩ hs.2,
        hev.2.2.2.2.2]
  have hmono : MonotoneOn mertensDiscrepancy (Icc 2 (u₁ + 1)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hasDerivAt_mertensDiscrepancy (by linarith [hx.1])).differentiableAt
          |>.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hasDerivAt_mertensDiscrepancy (by linarith [hx.1])).deriv]
        exact div_nonneg (hpos1 (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (by linarith [hx.1])
  have hanti : AntitoneOn mertensDiscrepancy (Icc (u₁ + 1) 3) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hasDerivAt_mertensDiscrepancy (by linarith [hx.1, hu₁.1])).differentiableAt
          |>.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_mertensDiscrepancy (by linarith [hx.1, hu₁.1])).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (hneg1 (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by linarith [hx.1, hu₁.1])
  have hub : mertensDiscrepancy (u₁ + 1) < 9 / 1000 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ mertensDiscrepancy (t - 1) / t) (Icc (u₁ + 1) 3) :=
      (continuous_mertensDiscrepancy.comp (continuous_id.sub continuous_const)).continuousOn.div
        continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1, hu₁.1]
    have hftc : ∫ t in (u₁ + 1)..3, mertensDiscrepancy (t - 1) / t =
        mertensDiscrepancy 3 - mertensDiscrepancy (u₁ + 1) :=
      integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        exact hasDerivAt_mertensDiscrepancy (by linarith [ht.1, hu₁.1]))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hcont.integrableOn_Icc)
    have hint_le : ∫ t in (u₁ + 1)..3, (-(mertensDiscrepancy (t - 1) / t)) ≤ 8 / 1000 := by
      calc ∫ t in (u₁ + 1)..3, (-(mertensDiscrepancy (t - 1) / t))
          ≤ ∫ _ in (u₁ + 1)..3, (8 / 1000 : ℝ) := by
            refine integral_mono_on (by linarith)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
                hcont.neg.integrableOn_Icc) intervalIntegrable_const fun t ht ↦ ?_
            have hmin : mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) ≤
                mertensDiscrepancy (t - 1) := by
              rcases le_total (t - 1) (Real.exp Real.eulerMascheroniConstant) with hle | hge
              · exact hshape.1 ⟨by linarith [ht.1, hu₁.1], hle⟩
                  ⟨one_lt_exp_eulerMascheroni.le, le_rfl⟩ hle
              · exact hshape.2 ⟨le_rfl, exp_eulerMascheroni_lt_two.le⟩
                  ⟨hge, by linarith [ht.2]⟩ hge
            have hdiv : -mertensDiscrepancy (t - 1) / t ≤ (16 / 1000 : ℝ) / 2 :=
              div_le_div₀ (by norm_num) (by linarith [hev.2.2.1]) (by norm_num)
                (by linarith [ht.1, hu₁.1])
            rw [← neg_div]; linarith
        _ = (3 - (u₁ + 1)) * (8 / 1000) := by simp; ring
        _ ≤ 8 / 1000 := by nlinarith [hu₁.1]
    rw [intervalIntegral.integral_neg, hftc] at hint_le; linarith [hf.2]
  intro u hu; rw [abs_lt]
  rcases le_total u (u₁ + 1) with hle | hge
  · exact ⟨by linarith [hmono ⟨le_rfl, by linarith [hu₁.1]⟩ ⟨hu.1, hle⟩ hu.1, hev.2.2.2.2.1],
      (hmono ⟨hu.1, hle⟩ ⟨by linarith [hu₁.1], le_rfl⟩ hle).trans_lt hub⟩
  · exact ⟨by linarith [hanti ⟨hge, hu.2⟩ ⟨by linarith, le_rfl⟩ hu.2, hf.1],
      (hanti ⟨le_rfl, by linarith⟩ ⟨hge, hu.2⟩ hge).trans_lt hub⟩

private lemma dickmanRho_three_bounds :
    (48 / 1000 : ℝ) < dickmanRho 3 ∧ dickmanRho 3 < 49 / 1000 := by
  rw [dickmanRho_three, Real.log_div (by norm_num) (by norm_num)]
  have hli := polylog_two_quarter_bounds
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma abs_mertensDiscrepancy_lt_one_fifth_dickmanRho {u : ℝ} (hu : 2 ≤ u) :
    |mertensDiscrepancy u| < (1 / 5 : ℝ) * dickmanRho u := by
  have hbase : ∀ s ∈ Icc (2 : ℝ) 3, |mertensDiscrepancy s| < (1 / 5 : ℝ) * dickmanRho s :=
    fun s hs ↦ by
      linarith [mertensDiscrepancy_Icc_two_three_abs_lt s hs,
        antitone_dickmanRho hs.2, dickmanRho_three_bounds.1]
  by_contra hge; push Not at hge
  rcases exists_least_ge_of_continuousOn hu
      (continuous_abs.comp continuous_mertensDiscrepancy).continuousOn
      (continuous_const.mul continuous_dickmanRho).continuousOn hge with
      ⟨u₀, hu₀, hu₀_ge, hu₀_lt, hu₀_le⟩
  have hu₀_gt3 : 3 < u₀ := by
    by_contra hle3; push Not at hle3; exact not_lt.mpr hu₀_ge (hbase u₀ ⟨hu₀.1, hle3⟩)
  have hle_on : ∀ s ∈ Icc (u₀ - 1) u₀, |mertensDiscrepancy s| ≤ (1 / 5 : ℝ) * dickmanRho s :=
    fun s hs ↦ (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hu₀_le (by linarith))
      fun hlt ↦ (hu₀_lt s ⟨by linarith [hs.1], hlt⟩).le
  have hint_lt : ∫ s in (u₀ - 1)..u₀, |mertensDiscrepancy s| <
      ∫ s in (u₀ - 1)..u₀, (1 / 5 : ℝ) * dickmanRho s :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
      (continuous_abs.comp continuous_mertensDiscrepancy).continuousOn
      (continuous_const.mul continuous_dickmanRho).continuousOn
      (fun s hs ↦ hle_on s ⟨hs.1.le, hs.2⟩)
      ⟨u₀ - 1, ⟨le_rfl, by linarith⟩, hu₀_lt (u₀ - 1) ⟨by linarith, by linarith⟩⟩
  rw [intervalIntegral.integral_const_mul, ← mul_dickmanRho_eq_integral (by linarith)] at hint_lt
  have hlt_u0 : |mertensDiscrepancy u₀| < (1 / 5 : ℝ) * dickmanRho u₀ :=
    calc |mertensDiscrepancy u₀|
        ≤ (1 / u₀) * ∫ s in (u₀ - 1)..u₀, |mertensDiscrepancy s| :=
          abs_mertensDiscrepancy_le_div_integral (by linarith)
      _ < (1 / u₀) * ((1 / 5 : ℝ) * (u₀ * dickmanRho u₀)) :=
          mul_lt_mul_of_pos_left hint_lt (by positivity)
      _ = (1 / 5 : ℝ) * dickmanRho u₀ := by field_simp [(by linarith : u₀ ≠ 0)]
  exact not_lt.mpr hu₀_ge hlt_u0

/-- **Global minimum of the Mertens discrepancy**: $\Delta(e^\gamma) = e^{-\gamma} - \gamma$ is
the global minimum of $\Delta(u)$ on $[1, \infty)$. -/
theorem mertensDiscrepancy_min_on_Ici_one {u : ℝ} (hu : 1 ≤ u) :
    mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) ≤ mertensDiscrepancy u := by
  have hev := mertensDiscrepancy_endpoints_one_two; have hshape := mertensDiscrepancy_one_two_shape
  by_cases hu2 : u ≤ 2
  · rcases le_total u (Real.exp Real.eulerMascheroniConstant) with hle | hge
    · exact hshape.1 ⟨hu, hle⟩ ⟨one_lt_exp_eulerMascheroni.le, le_rfl⟩ hle
    · exact hshape.2 ⟨le_rfl, exp_eulerMascheroni_lt_two.le⟩ ⟨hge, hu2⟩ hge
  · push Not at hu2
    by_cases hu3 : u ≤ 3
    · have hb := abs_lt.mp (mertensDiscrepancy_Icc_two_three_abs_lt u ⟨hu2.le, hu3⟩)
      linarith [hev.2.2.2.1]
    · push Not at hu3
      have h1 := abs_lt.mp (abs_mertensDiscrepancy_lt_one_fifth_dickmanRho (u := u) (by linarith))
      linarith [antitone_dickmanRho hu3.le, dickmanRho_three_bounds.2, hev.2.2.2.1, h1.1]

private lemma antitoneOn_rpow_neg_self : AntitoneOn (fun t : ℝ ↦ t ^ (-t)) (Ici 1) := by
  intro a ha b hb hab; dsimp only; have ha1 : 1 ≤ a := ha; have hb1 : 1 ≤ b := hb
  rw [rpow_neg_self_eq_exp (by linarith), rpow_neg_self_eq_exp (by linarith)]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.log_le_log (by linarith) hab, Real.log_nonneg ha1])

private lemma half_int_step_check :
    ∀ j : Fin 8,
      let k : ℕ := j.1 + 4
      (dickmanUpperNat (4 * k)) ^ 2 * (k + 1) ^ (k + 1) < (5 * 10 ^ 9) ^ 2 * 2 ^ (k + 1) := by
  decide

/-- **Super-exponential damping of the Mertens discrepancy**: for every $u \ge 1$,
$|\Delta(u)| < u^{-u}$. -/
theorem abs_mertensDiscrepancy_lt_rpow_neg_self {u : ℝ} (hu : 1 ≤ u) :
    |mertensDiscrepancy u| < u ^ (-u) := by
  by_cases hu6 : 6 ≤ u
  · have h1 := abs_mertensDiscrepancy_lt_one_fifth_dickmanRho (by linarith)
    have h2 : (1 / 5 : ℝ) * dickmanRho u < dickmanRho u := by linarith [dickmanRho_pos u]
    exact h1.trans (h2.trans (dickmanRho_lt_rpow_neg_self hu6))
  push Not at hu6
  by_cases hu2 : u ≤ 2
  · have hshape := mertensDiscrepancy_one_two_shape
    have hev := mertensDiscrepancy_endpoints_one_two
    have habs : |mertensDiscrepancy u| < 1 / 4 := by
      rw [abs_lt]
      rcases le_total u (Real.exp Real.eulerMascheroniConstant) with hle | hge
      · exact ⟨by linarith [hshape.1 ⟨hu, hle⟩ ⟨one_lt_exp_eulerMascheroni.le, le_rfl⟩ hle],
          by linarith [hshape.1 ⟨le_rfl, one_lt_exp_eulerMascheroni.le⟩ ⟨hu, hle⟩ hu]⟩
      · exact ⟨by linarith [hshape.2 ⟨le_rfl, exp_eulerMascheroni_lt_two.le⟩ ⟨hge, hu2⟩ hge],
          by linarith [hshape.2 ⟨hge, hu2⟩ ⟨exp_eulerMascheroni_lt_two.le, le_rfl⟩ hu2]⟩
    have hrpow : (1 / 4 : ℝ) ≤ u ^ (-u) := by
      have h2eq : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by
          exact_mod_cast Real.rpow_natCast (2 : ℝ) 2]; norm_num
      exact h2eq.symm.trans_le (antitoneOn_rpow_neg_self hu (by norm_num) hu2)
    exact habs.trans_le hrpow
  push Not at hu2
  let m : ℕ := ⌊2 * u⌋₊
  have hm_lo : 4 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hm_hi : m < 12 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  set j : Fin 8 := ⟨m - 4, by omega⟩
  have hm_eq : j.1 + 4 = m := by dsimp only [j]; omega
  have hlo : ((m : ℝ) / 2) ≤ u := by
    rw [div_le_iff₀ (by norm_num)]; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * u)]
  have hhi : u ≤ ((m + 1 : ℕ) : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; push_cast; linarith [Nat.lt_floor_add_one (2 * u)]
  set r : ℝ := ((m + 1 : ℕ) : ℝ) / 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have h1 : |mertensDiscrepancy u| < (dickmanUpperNat (4 * m) : ℝ) / (5 * 10 ^ 9) := by
    have ha := abs_mertensDiscrepancy_lt_one_fifth_dickmanRho hu2.le
    have hb : dickmanRho u ≤ dickmanRho (((4 * m : ℕ) : ℝ) / 8) := by
      rw [show ((4 * m : ℕ) : ℝ) / 8 = (m : ℝ) / 2 by push_cast; ring]
      exact antitone_dickmanRho hlo
    linarith [dickmanRho_le_upperNat (4 * m) (by omega)]
  have h2 : (dickmanUpperNat (4 * m) : ℝ) / (5 * 10 ^ 9) < r ^ (-r) := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.rpow_pos_of_pos hr_pos (-r)).le ?_
    have hr_sq : (r ^ (-r)) ^ 2 = (2 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
      rw [← Real.rpow_natCast (r ^ (-r)) 2, ← Real.rpow_mul hr_pos.le,
        show (-r) * ((2 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) by dsimp only [r]; push_cast; ring,
        Real.rpow_neg hr_pos.le, Real.rpow_natCast, ← inv_pow]; dsimp only [r]; rw [inv_div]
    rw [hr_sq, div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity),
      mul_comm ((2 : ℝ) ^ (m + 1))]
    have hchk := half_int_step_check j; simp only [hm_eq] at hchk; exact_mod_cast hchk
  exact h1.trans (h2.trans_le (antitoneOn_rpow_neg_self hu (hu.trans hhi) hhi))

end Papers.arxiv_2305_00563
