module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2303_14492.ContinuousZero

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Solutions of $(\mathbb{E}_{n, a})$ and Asymptotic Conditions

This module formalizes the characterization of continuous real solutions of $(\mathbb{E}_{n, a})$
($a \ge 2$) under existence (in $\overline{\mathbb{R}}$) of
$\lim_{h \to 0} h^{-n} \int_h^{h + 1} f(t)\,dt$ as $c B_n + \tau$ with $\tau$ continuous,
$1$-periodic, and solving $(\mathbb{E}_{n, a})$, together with the three accompanying remarks on
automatic validity at $n = 0$, the asymptotic replacement condition at infinity (including the
one-sided counterexample at $n = 2$ and two-sided `Filter.cocompact ℝ` repair), and $o(x^n)$
growth of $\tau$, following `arXiv:2303.14492v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.continuous_satisfiesRaabe_iff_of_tendsto_integral_div`: continuous
  real solutions of $(\mathbb{E}_{n, a})$ under existence of
  $\lim_{h \to 0} h^{-n} \int_h^{h + 1} f(t)\,dt$ in $\overline{\mathbb{R}}$.
- `Papers.arxiv_2303_14492.tendsto_integral_div_zero_of_continuous`: automatic existence of the
  $h \to 0$ limit when $n = 0$.
- `Papers.arxiv_2303_14492.continuous_satisfiesRaabe_iff_of_tendsto_div_pow`,
  `Papers.arxiv_2303_14492.continuous_satisfiesRaabe_iff_of_tendsto_div_pow_atTop_of_le_one`,
  `Papers.arxiv_2303_14492.halfLineRaabeCounterexample`,
  `Papers.arxiv_2303_14492.exists_continuous_satisfiesRaabe_two_tendsto_atTop_not_decomp`,
  `Papers.arxiv_2303_14492.not_tendsto_sin_two_pi_atTop`: asymptotic condition at infinity and
  non-automaticity at $n = 0$.
- `Papers.arxiv_2303_14492.periodic_continuous_isLittleO_pow` and
  `Papers.arxiv_2303_14492.periodic_eq_zero_of_isLittleO_one`: $\tau(x) = o(x^n)$ as
  $x \to +\infty$ for $n \ge 1$, and vanishing of $1$-periodic $o(1)$ functions for $n = 0$.

## Source correspondence

- Theorem `\ref{t4}` (`main.tex:331-396`):
  `continuous_satisfiesRaabe_iff_of_tendsto_integral_div`.
- Remarks 1, 2, 3 (`main.tex:398-404`): `tendsto_integral_div_zero_of_continuous`,
  `continuous_satisfiesRaabe_iff_of_tendsto_div_pow`,
  `continuous_satisfiesRaabe_iff_of_tendsto_div_pow_atTop_of_le_one`,
  `exists_continuous_satisfiesRaabe_two_tendsto_atTop_not_decomp`,
  `not_tendsto_sin_two_pi_atTop`, `not_tendsto_sin_two_pi_cocompact`,
  `periodic_continuous_isLittleO_pow`, `periodic_eq_zero_of_isLittleO_one`.

## Formalization Notes

In `arXiv:2303.14492v1` (`main.tex:401`, Item 2 of the Remarks following Theorem `\ref{t4}`), the
author notes that the two-sided condition $\lim_{h \to 0} h^{-n} \int_h^{h + 1} f(t)\,dt$
exists'' in Theorem `\ref{t4}` can be replaced by the one-sided condition $\lim_{y \to +\infty}
f(y) / y^n$ exists''. For $n \le 1$ the one-sided condition $y \to +\infty$ indeed suffices
(`continuous_satisfiesRaabe_iff_of_tendsto_div_pow_atTop_of_le_one`). However, for $n = 2$ (and
every $a \ge 2$), the continuous function $f(x) = \sum_{j = 0}^{\lceil -x \rceil - 1} \min(x + j,
0)$ (`halfLineRaabeCounterexample`) solves $(\mathbb{E}_{2, a})$ on $\mathbb{R}$ and vanishes on
$[0, +\infty)$ so $\lim_{y \to +\infty} f(y) / y^2 = 0$, yet is not of the form $c B_2 + \tau$
with $\tau$ $1$-periodic (`exists_continuous_satisfiesRaabe_two_tendsto_atTop_not_decomp`),
because $\lim_{y \to -\infty} f(y) / y^2 = -1/2 \ne 0$ (and $\lim_{h \to 0^{\pm}} h^{-2}
\int_h^{h + 1} f$ takes different one-sided values $0$ and $-1/2$). Requiring existence of the
two-sided limit $\lim_{|y| \to +\infty} f(y) / y^n$ along `Filter.cocompact ℝ` (`Filter.atBot ⊔
Filter.atTop`) repairs the statement for all $n \in \mathbb{N}_0$
(`continuous_satisfiesRaabe_iff_of_tendsto_div_pow`).
-/

public section

noncomputable section

open scoped BigOperators
open Filter Finset MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2303_14492

/-! ### Continuous solutions of $(\mathbb{E}_{n, a})$ and accompanying remarks -/

/-- Let $n \in \mathbb{N}_0$, $a \ge 2$, and $f \in \mathscr{C}^0(\mathbb{R}, \mathbb{R})$ be such
that $\lim_{h \to 0} h^{-n} \int_h^{h + 1} f(t)\,dt$ exists in $\overline{\mathbb{R}}$. Then $f$
solves $(\mathbb{E}_{n, a})$ if and only if $f(x) = c B_n(x) + \tau(x)$ for some $c \in \mathbb{R}$
and some continuous $1$-periodic solution $\tau$ of $(\mathbb{E}_{n, a})$. -/
theorem continuous_satisfiesRaabe_iff_of_tendsto_integral_div (n : ℕ) {a : ℕ} (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hlim : ∃ L : EReal, Filter.Tendsto
      (fun h : ℝ ↦ (((∫ t in h..(h + 1), f t) / h ^ n : ℝ) : EReal))
      (nhdsWithin 0 {0}ᶜ) (nhds L)) :
    SatisfiesRaabe ℝ n a f ↔
      ∃ (c : ℝ) (τ : ℝ → ℝ), Continuous τ ∧ Function.Periodic τ 1 ∧
        SatisfiesRaabe ℝ n a τ ∧ ∀ x : ℝ, f x = c * bernoulliFun n x + τ x := by
  constructor
  · intro hf
    obtain ⟨L, hL⟩ := hlim
    have h_ratio_eq_L : ∀ x : ℝ, x ≠ 0 →
        (((∫ t in x..(x + 1), f t) / x ^ n : ℝ) : EReal) = L := by
      intro x hx
      have hal_ne : ∀ l : ℕ, x / (a : ℝ) ^ l ≠ 0 :=
        fun l ↦ div_ne_zero hx (by positivity)
      have hconst_seq : ∀ l : ℕ,
          (∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t) / (x / (a : ℝ) ^ l) ^ n =
            (∫ t in x..(x + 1), f t) / x ^ n := by
        intro l
        have hscale := unitIntervalIntegral_eq_pow_mul n ha hf_cont hf x l
        have hal_pos : (a : ℝ) ^ l ≠ 0 := by positivity
        rw [hscale, div_pow, ← pow_mul]
        field_simp [hx]
      have htend_nhds : Filter.Tendsto (fun l : ℕ ↦ x / (a : ℝ) ^ l)
          Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_pow_atTop x ha, Filter.Eventually.of_forall hal_ne⟩
      have htend_L := hL.comp htend_nhds
      have htend_c : Filter.Tendsto
          (fun l : ℕ ↦
            (((∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t) /
              (x / (a : ℝ) ^ l) ^ n : ℝ) : EReal))
          Filter.atTop (nhds (((∫ t in x..(x + 1), f t) / x ^ n : ℝ) : EReal)) := by
        simpa only [hconst_seq] using tendsto_const_nhds
      exact tendsto_nhds_unique htend_c htend_L
    set σ : ℝ := ∫ t in (1 : ℝ)..2, f t
    have hL_eq_σ : L = (σ : EReal) := by
      have h1 := h_ratio_eq_L 1 one_ne_zero
      norm_num [σ] at h1
      exact h1.symm
    have h_eq13_ne : ∀ x : ℝ, x ≠ 0 → ∫ t in x..(x + 1), f t = σ * x ^ n := by
      intro x hx
      have hxE := h_ratio_eq_L x hx
      rw [hL_eq_σ, EReal.coe_eq_coe_iff] at hxE
      have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
      exact (div_eq_iff hxn).mp hxE
    have h_eq13 : ∀ x : ℝ, ∫ t in x..(x + 1), f t = σ * x ^ n := by
      intro x
      rcases ne_or_eq x 0 with hx | rfl
      · exact h_eq13_ne x hx
      · have hseq0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1))
            Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hne_seq : ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ≠ 0 := fun m ↦ by positivity
        have hpoly_cont : Continuous (fun u : ℝ ↦ σ * u ^ n) := by fun_prop
        have ht1 := ((continuous_unitIntervalIntegral hf_cont).continuousAt.tendsto).comp hseq0
        have ht2 := (hpoly_cont.continuousAt (x := 0)).tendsto.comp hseq0
        have hcongr : ((fun u : ℝ ↦ ∫ t in u..(u + 1), f t) ∘
            fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) =
            ((fun u : ℝ ↦ σ * u ^ n) ∘ fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := by
          ext m
          exact h_eq13_ne _ (hne_seq m)
        rw [hcongr] at ht1
        exact tendsto_nhds_unique ht1 ht2
    have hdiff_eq : ∀ x : ℝ,
        f (x + 1) - f x = σ * (bernoulliFun n (x + 1) - bernoulliFun n x) := by
      intro x
      have hd1 := hasDerivAt_unitIntervalIntegral hf_cont x
      have hd2 : HasDerivAt (fun u : ℝ ↦ σ * u ^ n) (σ * ((n : ℝ) * x ^ (n - 1))) x :=
        (hasDerivAt_pow n x).const_mul σ
      have heq_fn : (fun u : ℝ ↦ ∫ t in u..(u + 1), f t) = fun u : ℝ ↦ σ * u ^ n :=
        funext h_eq13
      rw [heq_fn] at hd1
      rw [hd1.unique hd2, bernoulliFun_add_one_sub]
    set τ : ℝ → ℝ := fun x ↦ f x - σ * bernoulliFun n x
    have hτ_cont : Continuous τ :=
      hf_cont.sub (continuous_const.mul (continuous_bernoulliFun n))
    have hτ_per : Function.Periodic τ 1 := by
      intro x
      dsimp [τ]
      linarith [hdiff_eq x]
    have hτ_raabe : SatisfiesRaabe ℝ n a τ :=
      hf.sub_bernoulliFun (by omega) σ
    refine ⟨σ, τ, hτ_cont, hτ_per, hτ_raabe, fun x ↦ ?_⟩
    dsimp [τ]
    ring
  · rintro ⟨c, τ, _, _, hτ_raabe, hf_eq⟩
    exact satisfiesRaabe_bernoulliFun_add (by omega) c hτ_raabe hf_eq

/-- For $n = 0$ and any continuous $f : \mathbb{R} \to \mathbb{R}$, the limit
$\lim_{h \to 0} h^{-0} \int_h^{h + 1} f(t)\,dt = \int_0^1 f(t)\,dt$ exists automatically in
$\overline{\mathbb{R}}$. -/
theorem tendsto_integral_div_zero_of_continuous {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Filter.Tendsto
      (fun h : ℝ ↦ (((∫ t in h..(h + 1), f t) / h ^ 0 : ℝ) : EReal))
      (nhdsWithin 0 {0}ᶜ) (nhds ((∫ t in (0 : ℝ)..1, f t : ℝ) : EReal)) := by
  have hc : Filter.Tendsto (fun h : ℝ ↦ (∫ t in h..(h + 1), f t) / h ^ 0)
      (nhdsWithin 0 {0}ᶜ) (nhds (∫ t in (0 : ℝ)..1, f t)) := by
    have h0 := (continuous_unitIntervalIntegral hf_cont).continuousAt.tendsto (x := 0)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds h0
  exact EReal.tendsto_coe.mpr hc

private lemma tendsto_pow_mul_atTop {a : ℕ} (ha : 2 ≤ a) {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (fun k : ℕ ↦ (a : ℝ) ^ k * h) Filter.atTop Filter.atTop := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  exact (tendsto_pow_atTop_atTop_of_one_lt ha1).atTop_mul_const hh

private lemma tendsto_pow_mul_atBot {a : ℕ} (ha : 2 ≤ a) {h : ℝ} (hh : h < 0) :
    Filter.Tendsto (fun k : ℕ ↦ (a : ℝ) ^ k * h) Filter.atTop Filter.atBot := by
  have hneg : 0 < -h := neg_pos.mpr hh
  have htop := tendsto_pow_mul_atTop ha hneg
  have heq : (fun k : ℕ ↦ (a : ℝ) ^ k * h) = fun k : ℕ ↦ -((a : ℝ) ^ k * (-h)) := by
    ext k; ring
  rw [heq]
  exact Filter.tendsto_neg_atTop_atBot.comp htop

/-- Repaired asymptotic-at-infinity characterization for all $n \in \mathbb{N}_0$ and $a \ge 2$:
if $f \in \mathscr{C}^0(\mathbb{R}, \mathbb{R})$ is such that the two-sided limit
$\lim_{|y| \to +\infty} f(y) / y^n$ exists in $\overline{\mathbb{R}}$ (along `Filter.cocompact ℝ`),
then $f$ solves $(\mathbb{E}_{n, a})$ if and only if $f = c B_n + \tau$ with $\tau$ continuous,
$1$-periodic, and solving $(\mathbb{E}_{n, a})$. -/
theorem continuous_satisfiesRaabe_iff_of_tendsto_div_pow (n : ℕ) {a : ℕ} (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hlim : ∃ L : EReal, Filter.Tendsto
      (fun y : ℝ ↦ ((f y / y ^ n : ℝ) : EReal)) (Filter.cocompact ℝ) (nhds L)) :
    SatisfiesRaabe ℝ n a f ↔
      ∃ (c : ℝ) (τ : ℝ → ℝ), Continuous τ ∧ Function.Periodic τ 1 ∧
        SatisfiesRaabe ℝ n a τ ∧ ∀ x : ℝ, f x = c * bernoulliFun n x + τ x := by
  constructor
  · intro hf
    obtain ⟨L, hL⟩ := hlim
    rw [cocompact_eq_atBot_atTop, Filter.tendsto_sup] at hL
    rcases hL with ⟨hL_bot, hL_top⟩
    have h_const_on_ne : ∀ h : ℝ, h ≠ 0 →
        (((∫ t in h..(h + 1), f t) / h ^ n : ℝ) : EReal) = L := by
      intro h hh
      have htend_real : Filter.Tendsto
          (fun k : ℕ ↦ f ((a : ℝ) ^ k * h) / ((a : ℝ) ^ k * h) ^ n)
          Filter.atTop (nhds ((∫ t in h..(h + 1), f t) / h ^ n)) := by
        have h1 := (tendsto_div_pow_eq_unitIntervalIntegral n ha hf_cont hf h).div_const (h ^ n)
        have hrew : (fun k : ℕ ↦ (f ((a : ℝ) ^ k * h) / (a : ℝ) ^ (k * n)) / h ^ n) =
            fun k : ℕ ↦ f ((a : ℝ) ^ k * h) / ((a : ℝ) ^ k * h) ^ n := by
          ext k
          rw [div_div, mul_pow, pow_mul]
        rwa [hrew] at h1
      have htend_ereal := EReal.tendsto_coe.mpr htend_real
      have htend_L : Filter.Tendsto
          (fun k : ℕ ↦ ((f ((a : ℝ) ^ k * h) / ((a : ℝ) ^ k * h) ^ n : ℝ) : EReal))
          Filter.atTop (nhds L) := by
        rcases lt_or_gt_of_ne hh with hlt | hgt
        · exact hL_bot.comp (tendsto_pow_mul_atBot ha hlt)
        · exact hL_top.comp (tendsto_pow_mul_atTop ha hgt)
      exact tendsto_nhds_unique htend_ereal htend_L
    have hlim_zero : Filter.Tendsto
        (fun h : ℝ ↦ (((∫ t in h..(h + 1), f t) / h ^ n : ℝ) : EReal))
        (nhdsWithin 0 {0}ᶜ) (nhds L) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (h_const_on_ne h hh).symm
    exact (continuous_satisfiesRaabe_iff_of_tendsto_integral_div n ha hf_cont ⟨L, hlim_zero⟩).mp hf
  · rintro ⟨c, τ, _, _, hτ_raabe, hf_eq⟩
    exact satisfiesRaabe_bernoulliFun_add (by omega) c hτ_raabe hf_eq

/-- One-sided $y \to +\infty$ characterization for $n \le 1$: when $n \in \{0, 1\}$ and $a \ge 2$,
existence of the one-sided limit $\lim_{y \to +\infty} f(y) / y^n$ in $\overline{\mathbb{R}}$
suffices for the decomposition $f = c B_n + \tau$ of continuous solutions of
$(\mathbb{E}_{n, a})$. -/
theorem continuous_satisfiesRaabe_iff_of_tendsto_div_pow_atTop_of_le_one {n : ℕ}
    (hn : n ≤ 1) {a : ℕ} (ha : 2 ≤ a) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hlim : ∃ L : EReal, Filter.Tendsto
      (fun y : ℝ ↦ ((f y / y ^ n : ℝ) : EReal)) Filter.atTop (nhds L)) :
    SatisfiesRaabe ℝ n a f ↔
      ∃ (c : ℝ) (τ : ℝ → ℝ), Continuous τ ∧ Function.Periodic τ 1 ∧
        SatisfiesRaabe ℝ n a τ ∧ ∀ x : ℝ, f x = c * bernoulliFun n x + τ x := by
  constructor
  · intro hf
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · obtain ⟨c, hc⟩ := (continuous_satisfiesRaabe_zero_iff ha hf_cont).mp hf
      have h0_raabe : SatisfiesRaabe ℝ 0 a 0 :=
        (mem_raabeSubmodule_iff 0 a (0 : ℝ → ℝ)).mp (raabeSubmodule ℝ 0 a).zero_mem
      refine ⟨c, 0, continuous_const, fun _ ↦ rfl, h0_raabe, fun x ↦ ?_⟩
      simp [hc x, bernoulliFun_zero]
    · obtain ⟨L, hL⟩ := hlim
      have h_pos_eq_L : ∀ x : ℝ, 0 < x →
          (((∫ t in x..(x + 1), f t) / x : ℝ) : EReal) = L := by
        intro x hx
        have htend_real : Filter.Tendsto
            (fun k : ℕ ↦ f ((a : ℝ) ^ k * x) / ((a : ℝ) ^ k * x) ^ 1)
            Filter.atTop (nhds ((∫ t in x..(x + 1), f t) / x)) := by
          simpa [div_div] using
            (tendsto_div_pow_eq_unitIntervalIntegral 1 ha hf_cont hf x).div_const x
        have htend_ereal := EReal.tendsto_coe.mpr htend_real
        have htend_L := hL.comp (tendsto_pow_mul_atTop ha hx)
        exact tendsto_nhds_unique htend_ereal htend_L
      set σ : ℝ := ∫ t in (1 : ℝ)..2, f t
      have hL_eq_σ : L = (σ : EReal) := by
        have h1 := h_pos_eq_L 1 zero_lt_one
        norm_num [σ] at h1
        exact h1.symm
      have h_int_pos : ∀ x : ℝ, 0 < x → ∫ t in x..(x + 1), f t = σ * x := by
        intro x hx
        have hxE := h_pos_eq_L x hx
        rw [hL_eq_σ, EReal.coe_eq_coe_iff] at hxE
        exact (div_eq_iff hx.ne').mp hxE
      set τ : ℝ → ℝ := fun x ↦ f x - σ * bernoulliFun 1 x
      have hτ_cont : Continuous τ :=
        hf_cont.sub (continuous_const.mul (continuous_bernoulliFun 1))
      have hτ_raabe : SatisfiesRaabe ℝ 1 a τ :=
        hf.sub_bernoulliFun (by omega) σ
      set g : ℝ → ℝ := fun x ↦ τ (x + 1) - τ x
      have hg_cont : Continuous g :=
        (hτ_cont.comp (continuous_id.add continuous_const)).sub hτ_cont
      have hg_pos : ∀ x : ℝ, 0 < x → g x = 0 := by
        intro x hx
        have hd1 := hasDerivAt_unitIntervalIntegral hf_cont x
        have hd2 : HasDerivAt (fun u : ℝ ↦ σ * u) σ x := by
          simpa using (hasDerivAt_id x).const_mul σ
        have hev : (fun u : ℝ ↦ σ * u) =ᶠ[𝓝 x] fun u : ℝ ↦ ∫ t in u..(u + 1), f t := by
          filter_upwards [Ioi_mem_nhds hx] with u hu
          exact (h_int_pos u hu).symm
        have hdf : f (x + 1) - f x = σ := (hd1.congr_of_eventuallyEq hev).unique hd2
        have hb1 := bernoulliFun_add_one_sub 1 x
        simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at hb1
        dsimp [g, τ]
        calc f (x + 1) - σ * bernoulliFun 1 (x + 1) - (f x - σ * bernoulliFun 1 x)
            = (f (x + 1) - f x) - σ * (bernoulliFun 1 (x + 1) - bernoulliFun 1 x) := by ring
          _ = σ - σ * 1 := by rw [hdf, hb1]
          _ = 0 := by ring
      have hg0 : g 0 = 0 := by
        have hseq : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1))
            Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have ht1 := hg_cont.continuousAt.tendsto.comp hseq
        have ht2 : Filter.Tendsto (g ∘ fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1))
            Filter.atTop (nhds 0) := by
          have heq : (g ∘ fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) = fun _ ↦ 0 := by
            ext m
            exact hg_pos _ (by positivity)
          rw [heq]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique ht1 ht2
      have hg_scale : ∀ y : ℝ, g ((a : ℝ) * y) = g y := by
        intro y
        have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 := satisfiesRaabe_apply hτ_raabe (y + 1 / (a : ℝ))
        have h2 := satisfiesRaabe_apply hτ_raabe y
        have harg1 : (a : ℝ) * (y + 1 / (a : ℝ)) = (a : ℝ) * y + 1 := by field_simp
        rw [harg1] at h1
        simp only [Nat.cast_one, sub_self, zpow_zero, one_mul] at h1 h2
        have hsum : (∑ k ∈ Finset.range a, τ (y + 1 / (a : ℝ) + (k : ℝ) / (a : ℝ))) -
            ∑ k ∈ Finset.range a, τ (y + (k : ℝ) / (a : ℝ)) = τ (y + 1) - τ y := by
          have hterm : ∀ k : ℕ,
              τ (y + 1 / (a : ℝ) + (k : ℝ) / (a : ℝ)) = τ (y + ((k + 1 : ℕ) : ℝ) / (a : ℝ)) := by
            intro k
            congr 1
            push_cast
            ring
          simp_rw [hterm]
          rw [← Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun k ↦ τ (y + (k : ℝ) / (a : ℝ))) a]
          simp [div_self haR]
        dsimp [g]
        linarith
      have hg_pow : ∀ (k : ℕ) (y : ℝ), g y = g (y / (a : ℝ) ^ k) := by
        intro k
        induction k with
        | zero => intro y; simp
        | succ k ih =>
          intro y
          rw [ih y]
          have hstep := hg_scale (y / (a : ℝ) ^ (k + 1))
          have harg : (a : ℝ) * (y / (a : ℝ) ^ (k + 1)) = y / (a : ℝ) ^ k := by
            rw [pow_succ']
            field_simp [show (a : ℝ) ≠ 0 by positivity]
          rwa [harg] at hstep
      have hτ_per : Function.Periodic τ 1 := by
        intro y
        have hdiv0 := tendsto_div_pow_atTop y ha
        have ht1 : Filter.Tendsto (fun k : ℕ ↦ g (y / (a : ℝ) ^ k))
            Filter.atTop (nhds (g 0)) := hg_cont.continuousAt.tendsto.comp hdiv0
        have ht2 : Filter.Tendsto (fun k : ℕ ↦ g (y / (a : ℝ) ^ k))
            Filter.atTop (nhds (g y)) := by
          simpa only [← hg_pow _ y] using tendsto_const_nhds
        have hgy : g y = 0 := by rw [tendsto_nhds_unique ht2 ht1, hg0]
        dsimp [g] at hgy
        linarith
      refine ⟨σ, τ, hτ_cont, hτ_per, hτ_raabe, fun x ↦ ?_⟩
      dsimp [τ]
      ring
  · rintro ⟨c, τ, _, _, hτ_raabe, hf_eq⟩
    exact satisfiesRaabe_bernoulliFun_add (by omega) c hτ_raabe hf_eq

/-- Piecewise-linear continuous function $f(x) = \sum_{j = 0}^{\lceil -x \rceil - 1} \min(x + j,
0)$ solving $(\mathbb{E}_{2, a})$ for every $a \ge 1$ and vanishing on $[0, +\infty)$. -/
def halfLineRaabeCounterexample (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.ceil (-x)), min (x + (j : ℝ)) 0

theorem halfLineRaabeCounterexample_def :
    halfLineRaabeCounterexample =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (Nat.ceil (-x)), min (x + (j : ℝ)) 0 := by
  rfl

@[simp]
theorem halfLineRaabeCounterexample_apply (x : ℝ) :
    halfLineRaabeCounterexample x =
      ∑ j ∈ Finset.range (Nat.ceil (-x)), min (x + (j : ℝ)) 0 := by
  rfl

private lemma halfLineRaabeCounterexample_eq_sum_range {x : ℝ} {N : ℕ} (hN : -x ≤ (N : ℝ)) :
    halfLineRaabeCounterexample x = ∑ j ∈ Finset.range N, min (x + (j : ℝ)) 0 := by
  rw [halfLineRaabeCounterexample_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr hN)) fun j _ hj_not ↦ ?_
  rw [Finset.mem_range, not_lt] at hj_not
  have hceil : -x ≤ (Nat.ceil (-x) : ℝ) := Nat.le_ceil (-x)
  have hjR : (Nat.ceil (-x) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_not
  exact min_eq_right (by linarith)

/-- `halfLineRaabeCounterexample` is continuous on $\mathbb{R}$. -/
theorem continuous_halfLineRaabeCounterexample : Continuous halfLineRaabeCounterexample := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set N : ℕ := Nat.ceil (-x₀) + 1
  have hx₀_lt : -x₀ < (N : ℝ) := by
    have : -x₀ ≤ (Nat.ceil (-x₀) : ℝ) := Nat.le_ceil (-x₀)
    dsimp [N]
    push_cast
    linarith
  have hcont_sum : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range N, min (x + (j : ℝ)) 0) := by
    fun_prop
  refine hcont_sum.continuousAt.congr ?_
  have hmem : {x : ℝ | -x < (N : ℝ)} ∈ 𝓝 x₀ :=
    (isOpen_lt continuous_neg continuous_const).mem_nhds hx₀_lt
  filter_upwards [hmem] with x hx
  exact (halfLineRaabeCounterexample_eq_sum_range (le_of_lt hx)).symm

/-- `halfLineRaabeCounterexample` satisfies $(\mathbb{E}_{2, a})$ on $\mathbb{R}$ for every
integer $a \ge 1$. -/
theorem halfLineRaabeCounterexample_satisfiesRaabe {a : ℕ} (ha : 1 ≤ a) :
    SatisfiesRaabe ℝ 2 a halfLineRaabeCounterexample := by
  rw [satisfiesRaabe_def]
  intro x
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by positivity
  set M : ℕ := Nat.ceil (-x)
  have hM : -x ≤ (M : ℝ) := Nat.le_ceil (-x)
  have hlhs : halfLineRaabeCounterexample ((a : ℝ) * x) =
      ∑ m ∈ Finset.range (a * M), min ((a : ℝ) * x + (m : ℝ)) 0 := by
    refine halfLineRaabeCounterexample_eq_sum_range ?_
    rw [Nat.cast_mul]
    nlinarith
  have hrhs_term : ∀ k ∈ Finset.range a,
      halfLineRaabeCounterexample (x + (k : ℝ) / (a : ℝ)) =
        ∑ j ∈ Finset.range M, min (x + (k : ℝ) / (a : ℝ) + (j : ℝ)) 0 := by
    intro k _
    refine halfLineRaabeCounterexample_eq_sum_range ?_
    have hk_nonneg : 0 ≤ (k : ℝ) / (a : ℝ) := by positivity
    linarith
  have hzpow : (a : ℝ) ^ (((2 : ℕ) : ℤ) - 1) = (a : ℝ) := by norm_num
  rw [hlhs, hzpow, Finset.sum_congr rfl hrhs_term, Finset.mul_sum]
  have hmul_in : ∀ k ∈ Finset.range a,
      (a : ℝ) * (∑ j ∈ Finset.range M, min (x + (k : ℝ) / (a : ℝ) + (j : ℝ)) 0) =
        ∑ j ∈ Finset.range M, min ((a : ℝ) * x + ((a * j + k : ℕ) : ℝ)) 0 := by
    intro k _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_min_of_nonneg _ _ ha_nonneg, mul_zero]
    congr 1
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hmul_in, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ a * p.2 + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2 ⊢
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ h
    rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, hp₁2⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, hp₂2⟩
    rw [Finset.mem_range] at hp₁1 hp₁2 hp₂1 hp₂2
    have h2eq : p₁.2 = p₂.2 := by
      rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq | hgt
      · exfalso; nlinarith
      · exact heq
      · exfalso; nlinarith
    refine Prod.ext ?_ h2eq
    rw [h2eq] at h
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨(r % a, r / a), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)),
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))⟩,
      Nat.div_add_mod r a⟩
  · intro p _
    rfl

/-- `halfLineRaabeCounterexample y / y^2` tends to $0$ as $y \to +\infty$. -/
theorem tendsto_halfLineRaabeCounterexample_div_sq_atTop :
    Filter.Tendsto
      (fun y : ℝ ↦ ((halfLineRaabeCounterexample y / y ^ 2 : ℝ) : EReal))
      Filter.atTop (nhds 0) := by
  have hev : (fun y : ℝ ↦ ((halfLineRaabeCounterexample y / y ^ 2 : ℝ) : EReal)) =ᶠ[Filter.atTop]
      fun _ ↦ (0 : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
    have hy0 : halfLineRaabeCounterexample y = 0 := by
      rw [halfLineRaabeCounterexample_eq_sum_range (N := 0) (by linarith)]
      simp
    rw [hy0]
    simp
  exact tendsto_const_nhds.congr' hev.symm

/-- `halfLineRaabeCounterexample` cannot be written as $c B_2 + \tau$ with $\tau$ $1$-periodic. -/
theorem not_bernoulli_add_periodic_halfLineRaabeCounterexample :
    ¬ ∃ (c : ℝ) (τ : ℝ → ℝ), Function.Periodic τ 1 ∧
      ∀ x : ℝ, halfLineRaabeCounterexample x = c * bernoulliFun 2 x + τ x := by
  rintro ⟨c, τ, hper, hdecomp⟩
  have hf0 : halfLineRaabeCounterexample 0 = 0 := by
    rw [halfLineRaabeCounterexample_eq_sum_range (N := 0) (by norm_num)]
    simp
  have hf1 : halfLineRaabeCounterexample 1 = 0 := by
    rw [halfLineRaabeCounterexample_eq_sum_range (N := 0) (by norm_num)]
    simp
  have hf2 : halfLineRaabeCounterexample 2 = 0 := by
    rw [halfLineRaabeCounterexample_eq_sum_range (N := 0) (by norm_num)]
    simp
  have hfm1 : halfLineRaabeCounterexample (-1) = -1 := by
    rw [halfLineRaabeCounterexample_eq_sum_range (N := 1) (by norm_num)]
    norm_num
  have hτ10 : τ 1 = τ 0 := by simpa using hper 0
  have hτ21 : τ 2 = τ 1 := by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hper 1
  have hτ0m1 : τ 0 = τ (-1) := by simpa using hper (-1)
  have hb1 : bernoulliFun 2 1 = 6⁻¹ := by rw [bernoulliFun_two]; ring
  have hb2 : bernoulliFun 2 2 = 13 / 6 := by rw [bernoulliFun_two]; ring
  have he1 := hdecomp 1
  have he2 := hdecomp 2
  have he0 := hdecomp 0
  have hem1 := hdecomp (-1)
  rw [hf1, hb1, hτ10] at he1
  rw [hf2, hb2, hτ21, hτ10] at he2
  have hc0 : c = 0 := by linarith
  subst hc0
  rw [hf0, zero_mul, zero_add] at he0
  rw [hfm1, zero_mul, zero_add] at hem1
  linarith

/-- For $n = 2$ and every integer $a \ge 2$, the one-sided condition $\lim_{y \to +\infty} f(y)
/ y^2$ exists'' does not suffice to decompose every continuous solution of $(\mathbb{E}_{2, a})$
into $c B_2 + \tau$ with $\tau$ $1$-periodic. -/
theorem exists_continuous_satisfiesRaabe_two_tendsto_atTop_not_decomp {a : ℕ} (ha : 2 ≤ a) :
    ∃ f : ℝ → ℝ, Continuous f ∧ SatisfiesRaabe ℝ 2 a f ∧
      (∃ L : EReal, Filter.Tendsto (fun y : ℝ ↦ ((f y / y ^ 2 : ℝ) : EReal))
        Filter.atTop (nhds L)) ∧
      ¬ ∃ (c : ℝ) (τ : ℝ → ℝ), Continuous τ ∧ Function.Periodic τ 1 ∧
        SatisfiesRaabe ℝ 2 a τ ∧ ∀ x : ℝ, f x = c * bernoulliFun 2 x + τ x := by
  refine ⟨halfLineRaabeCounterexample, continuous_halfLineRaabeCounterexample,
    halfLineRaabeCounterexample_satisfiesRaabe (by omega),
    ⟨0, tendsto_halfLineRaabeCounterexample_div_sq_atTop⟩, ?_⟩
  rintro ⟨c, τ, _, hper, _, hdecomp⟩
  exact not_bernoulli_add_periodic_halfLineRaabeCounterexample ⟨c, τ, hper, hdecomp⟩

/-- For $n = 0$, the asymptotic condition $\lim_{y \to +\infty} f(y) / y^0$ is not automatically
satisfied by every continuous $f \in \mathscr{C}^0(\mathbb{R}, \mathbb{R})$, as witnessed by
$y \mapsto \sin(2 \pi y)$. -/
theorem not_tendsto_sin_two_pi_atTop :
    ¬ ∃ L : EReal, Filter.Tendsto
      (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / y ^ 0 : ℝ) : EReal))
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hseq0_top : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hseq1_top : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1 / 4) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hval0 : ∀ k : ℕ,
      ((Real.sin (2 * Real.pi * (k : ℝ)) / (k : ℝ) ^ 0 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
    intro k
    have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      have := Real.sin_add_nat_mul_two_pi 0 k
      simpa [mul_comm] using this
    rw [hsin]
    simp
  have hval1 : ∀ k : ℕ,
      ((Real.sin (2 * Real.pi * ((k : ℝ) + 1 / 4)) / ((k : ℝ) + 1 / 4) ^ 0 : ℝ) : EReal) =
        ((1 : ℝ) : EReal) := by
    intro k
    have harg : 2 * Real.pi * ((k : ℝ) + 1 / 4) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by ring
    have hsin : Real.sin (2 * Real.pi * ((k : ℝ) + 1 / 4)) = 1 := by
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hsin]
    simp
  have hL0 : ((0 : ℝ) : EReal) = L := by
    have ht := hL.comp hseq0_top
    have hc : Filter.Tendsto
        (fun k : ℕ ↦ ((Real.sin (2 * Real.pi * (k : ℝ)) / (k : ℝ) ^ 0 : ℝ) : EReal))
        Filter.atTop (nhds ((0 : ℝ) : EReal)) := by
      simpa only [hval0] using tendsto_const_nhds
    exact tendsto_nhds_unique hc ht
  have hL1 : ((1 : ℝ) : EReal) = L := by
    have ht := hL.comp hseq1_top
    have hc : Filter.Tendsto
        (fun k : ℕ ↦
          ((Real.sin (2 * Real.pi * ((k : ℝ) + 1 / 4)) / ((k : ℝ) + 1 / 4) ^ 0 : ℝ) : EReal))
        Filter.atTop (nhds ((1 : ℝ) : EReal)) := by
      simpa only [hval1] using tendsto_const_nhds
    exact tendsto_nhds_unique hc ht
  have h01 : (0 : ℝ) = 1 := EReal.coe_eq_coe_iff.mp (hL0.trans hL1.symm)
  norm_num at h01

/-- The two-sided limit $\lim_{|y| \to +\infty} \sin(2 \pi y) / y^0$ also fails to exist in
$\overline{\mathbb{R}}$. -/
theorem not_tendsto_sin_two_pi_cocompact :
    ¬ ∃ L : EReal, Filter.Tendsto
      (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / y ^ 0 : ℝ) : EReal))
      (Filter.cocompact ℝ) (nhds L) := by
  rintro ⟨L, hL⟩
  rw [cocompact_eq_atBot_atTop, Filter.tendsto_sup] at hL
  exact not_tendsto_sin_two_pi_atTop ⟨L, hL.2⟩

/-- Every continuous $1$-periodic real function $\tau$ satisfies $\tau(x) = o(x^n)$ as
$x \to +\infty$ for all $n \ge 1$. -/
theorem periodic_continuous_isLittleO_pow {n : ℕ} (hn : 1 ≤ n) {τ : ℝ → ℝ}
    (hτ_cont : Continuous τ) (hτ_per : Function.Periodic τ 1) :
    Asymptotics.IsLittleO Filter.atTop τ (fun x : ℝ ↦ x ^ n) := by
  have hIcc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := hIcc.exists_bound_of_continuousOn hτ_cont.continuousOn
  set B : ℝ := max M 0
  have hB_nonneg : 0 ≤ B := le_max_right M 0
  have hbound : ∀ x : ℝ, ‖τ x‖ ≤ B := by
    intro x
    have hfr_mem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hx_eq : x = Int.fract x + (⌊x⌋ : ℝ) * 1 := by
      have h := Int.fract_add_floor x
      linarith
    have hτ_eq : τ x = τ (Int.fract x) := by
      conv_lhs => rw [hx_eq]
      exact hτ_per.int_mul ⌊x⌋ (Int.fract x)
    rw [hτ_eq]
    exact le_trans (hM (Int.fract x) hfr_mem) (le_max_left M 0)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max 1 (B / c + 1))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxB : B / c + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hcx : B ≤ c * x := by
    have : B / c ≤ x := by linarith
    linarith [(div_le_iff₀ hc).mp this]
  have hpow : x ≤ x ^ n := by
    simpa using pow_le_pow_right₀ hx1 hn
  have hnorm_pow : ‖x ^ n‖ = x ^ n := Real.norm_of_nonneg (by positivity)
  rw [hnorm_pow]
  calc ‖τ x‖ ≤ B := hbound x
    _ ≤ c * x := hcx
    _ ≤ c * x ^ n := mul_le_mul_of_nonneg_left hpow hc.le

/-- Any $1$-periodic function $\tau : \mathbb{R} \to \mathbb{R}$ satisfying $\tau(x) = o(1)$ as
$x \to +\infty$ vanishes identically on $\mathbb{R}$. -/
theorem periodic_eq_zero_of_isLittleO_one {τ : ℝ → ℝ}
    (hτ_per : Function.Periodic τ 1)
    (ho : Asymptotics.IsLittleO Filter.atTop τ (fun _ : ℝ ↦ (1 : ℝ))) :
    ∀ x : ℝ, τ x = 0 := by
  intro x
  by_contra hx0
  have hpos : 0 < ‖τ x‖ := norm_pos_iff.mpr hx0
  have hev := Asymptotics.isLittleO_iff.mp ho (half_pos hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨Y, hY⟩ := hev
  set k : ℕ := Nat.ceil (Y - x)
  have hxk_ge : Y ≤ x + (k : ℝ) := by
    have : Y - x ≤ (k : ℝ) := Nat.le_ceil (Y - x)
    linarith
  have hper_k : τ (x + (k : ℝ)) = τ x := by
    simpa using hτ_per.nat_mul k x
  have hle := hY (x + (k : ℝ)) hxk_ge
  rw [hper_k, norm_one, mul_one] at hle
  linarith

end Papers.arxiv_2303_14492
