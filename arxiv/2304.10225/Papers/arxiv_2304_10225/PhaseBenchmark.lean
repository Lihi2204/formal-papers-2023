module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LeftRight

/-!
# Trend-Cycle Phase Classification and Pure Power-Law Decay Benchmark

This module formalizes the four-regime exponent classification of trend cycles (Fad $p \le -1$,
Fast fashion $-1 < p < 0$, Fashion $p = 0$, and Classic $p > 0$), the periodic parameter regime
($p \ge 0$ with $\delta > 0$), and the exact closed-form trajectory `purePowerLawProfile` of the
benchmark post-peak differential equation $I'(t) = -C_* I(t)^{p + 1}$ from Section 2 of
Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle:
Fad, Fashion and Classic"* (`arXiv:2304.10225v1`).

## Main declarations

- `Papers.arxiv_2304_10225.IsFadExponent`, `Papers.arxiv_2304_10225.IsFastFashionExponent`,
  `Papers.arxiv_2304_10225.IsFashionExponent`, `Papers.arxiv_2304_10225.IsClassicExponent`,
  `Papers.arxiv_2304_10225.IsPeriodicRegime`,
  `Papers.arxiv_2304_10225.fad_or_fastFashion_or_fashion_or_classic`.
- `Papers.arxiv_2304_10225.purePowerLawProfile`: closed-form trajectory of
  $I'(t) = -C_* I(t)^{p + 1}$ with $I(0) = i_0 > 0$, extended by $0$ past finite extinction when
  $p < 0$.
- `Papers.arxiv_2304_10225.hasDerivAt_purePowerLawProfile_of_nonneg`,
  `Papers.arxiv_2304_10225.hasDerivAt_purePowerLawProfile_of_neg`,
  `Papers.arxiv_2304_10225.tendsto_deriv_purePowerLawProfile_softLanding`,
  `Papers.arxiv_2304_10225.tendsto_deriv_purePowerLawProfile_neg_one`,
  `Papers.arxiv_2304_10225.tendsto_deriv_purePowerLawProfile_lt_neg_one`.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 2:
  - Classification of Fad, Fast fashion, Fashion, Classic, and Periodic regimes:
    `IsFadExponent`, `IsFastFashionExponent`, `IsFashionExponent`, `IsClassicExponent`,
    `IsPeriodicRegime`, `fad_or_fastFashion_or_fashion_or_classic`.
  - Pure power-law benchmark $I'(t) = -C_* I(t)^{p + 1}$:
    `purePowerLawProfile`, `hasDerivAt_purePowerLawProfile_of_nonneg`,
    `hasDerivAt_purePowerLawProfile_of_neg`, `tendsto_deriv_purePowerLawProfile_softLanding`,
    `tendsto_deriv_purePowerLawProfile_neg_one`, `tendsto_deriv_purePowerLawProfile_lt_neg_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2304_10225

/-- Fad exponent regime ($p \le -1$), corresponding to finite-time extinction with a hard landing.
-/
def IsFadExponent (p : ℝ) : Prop := p ≤ -1

theorem isFadExponent_def (p : ℝ) : IsFadExponent p = (p ≤ -1) := rfl

@[simp, grind =] theorem isFadExponent_iff {p : ℝ} : IsFadExponent p ↔ p ≤ -1 := Iff.rfl

/-- Fast-fashion exponent regime ($-1 < p < 0$), corresponding to finite-time extinction with a
soft landing. -/
def IsFastFashionExponent (p : ℝ) : Prop := -1 < p ∧ p < 0

theorem isFastFashionExponent_def (p : ℝ) : IsFastFashionExponent p = (-1 < p ∧ p < 0) := rfl

@[simp, grind =] theorem isFastFashionExponent_iff {p : ℝ} :
    IsFastFashionExponent p ↔ -1 < p ∧ p < 0 := Iff.rfl

/-- Fashion exponent regime ($p = 0$), corresponding to exponential decay without finite-time
extinction. -/
def IsFashionExponent (p : ℝ) : Prop := p = 0

theorem isFashionExponent_def (p : ℝ) : IsFashionExponent p = (p = 0) := rfl

@[simp, grind =] theorem isFashionExponent_iff {p : ℝ} : IsFashionExponent p ↔ p = 0 := Iff.rfl

/-- Classic exponent regime ($0 < p$), corresponding to algebraic/polynomial-order decay without
finite-time extinction. -/
def IsClassicExponent (p : ℝ) : Prop := 0 < p

theorem isClassicExponent_def (p : ℝ) : IsClassicExponent p = (0 < p) := rfl

@[simp, grind =] theorem isClassicExponent_iff {p : ℝ} : IsClassicExponent p ↔ 0 < p := Iff.rfl

/-- Periodic trend-cycle parameter regime ($0 \le p \land 0 < \delta$). -/
def IsPeriodicRegime (p δ : ℝ) : Prop := 0 ≤ p ∧ 0 < δ

theorem isPeriodicRegime_def (p δ : ℝ) : IsPeriodicRegime p δ = (0 ≤ p ∧ 0 < δ) := rfl

@[simp, grind =] theorem isPeriodicRegime_iff {p δ : ℝ} :
    IsPeriodicRegime p δ ↔ 0 ≤ p ∧ 0 < δ := Iff.rfl

theorem IsFadExponent.not_isFastFashionExponent {p : ℝ} (h : IsFadExponent p) :
    ¬ IsFastFashionExponent p := by
  intro hff
  rw [isFadExponent_iff] at h
  rw [isFastFashionExponent_iff] at hff
  linarith

theorem IsFadExponent.not_isFashionExponent {p : ℝ} (h : IsFadExponent p) :
    ¬ IsFashionExponent p := by
  intro hfash
  rw [isFadExponent_iff] at h
  rw [isFashionExponent_iff] at hfash
  linarith

theorem IsFadExponent.not_isClassicExponent {p : ℝ} (h : IsFadExponent p) :
    ¬ IsClassicExponent p := by
  intro hcl
  rw [isFadExponent_iff] at h
  rw [isClassicExponent_iff] at hcl
  linarith

theorem IsFastFashionExponent.not_isFadExponent {p : ℝ} (h : IsFastFashionExponent p) :
    ¬ IsFadExponent p :=
  fun hfad ↦ hfad.not_isFastFashionExponent h

theorem IsFastFashionExponent.not_isFashionExponent {p : ℝ} (h : IsFastFashionExponent p) :
    ¬ IsFashionExponent p := by
  intro hfash
  rw [isFastFashionExponent_iff] at h
  rw [isFashionExponent_iff] at hfash
  linarith

theorem IsFastFashionExponent.not_isClassicExponent {p : ℝ} (h : IsFastFashionExponent p) :
    ¬ IsClassicExponent p := by
  intro hcl
  rw [isFastFashionExponent_iff] at h
  rw [isClassicExponent_iff] at hcl
  linarith

theorem IsFashionExponent.not_isFadExponent {p : ℝ} (h : IsFashionExponent p) :
    ¬ IsFadExponent p :=
  fun hfad ↦ hfad.not_isFashionExponent h

theorem IsFashionExponent.not_isFastFashionExponent {p : ℝ} (h : IsFashionExponent p) :
    ¬ IsFastFashionExponent p :=
  fun hff ↦ hff.not_isFashionExponent h

theorem IsFashionExponent.not_isClassicExponent {p : ℝ} (h : IsFashionExponent p) :
    ¬ IsClassicExponent p := by
  intro hcl
  rw [isFashionExponent_iff] at h
  rw [isClassicExponent_iff] at hcl
  linarith

theorem IsClassicExponent.not_isFadExponent {p : ℝ} (h : IsClassicExponent p) :
    ¬ IsFadExponent p :=
  fun hfad ↦ hfad.not_isClassicExponent h

theorem IsClassicExponent.not_isFastFashionExponent {p : ℝ} (h : IsClassicExponent p) :
    ¬ IsFastFashionExponent p :=
  fun hff ↦ hff.not_isClassicExponent h

theorem IsClassicExponent.not_isFashionExponent {p : ℝ} (h : IsClassicExponent p) :
    ¬ IsFashionExponent p :=
  fun hfash ↦ hfash.not_isClassicExponent h

/-- Every real rejection exponent $p \in \mathbb{R}$ belongs to one of the four mutually exclusive
regimes: Fad ($p \le -1$), Fast fashion ($-1 < p < 0$), Fashion ($p = 0$), or Classic ($p > 0$). -/
theorem fad_or_fastFashion_or_fashion_or_classic (p : ℝ) :
    IsFadExponent p ∨ IsFastFashionExponent p ∨ IsFashionExponent p ∨ IsClassicExponent p := by
  rcases le_or_gt p (-1) with hle | hgt
  · exact Or.inl hle
  rcases lt_trichotomy p 0 with hneg | rfl | hpos
  · exact Or.inr (Or.inl ⟨hgt, hneg⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr hpos))

/-- Every periodic regime ($p \ge 0$, $\delta > 0$) has either a Fashion or a Classic exponent. -/
theorem IsPeriodicRegime.fashion_or_classic {p δ : ℝ} (h : IsPeriodicRegime p δ) :
    IsFashionExponent p ∨ IsClassicExponent p := by
  rcases eq_or_lt_of_le h.1 with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr hpos

/-- Closed-form decay profile solving the pure power-law benchmark ODE $I'(t) = -C_* I(t)^{p + 1}$
with initial value $I(0) = i_0 > 0$, extended by $0$ past finite extinction when $p < 0$. -/
def purePowerLawProfile (CStar p i₀ t : ℝ) : ℝ :=
  if p = 0 then
    i₀ * Real.exp (-CStar * t)
  else
    max 0 (i₀ ^ (-p) + p * CStar * t) ^ (-1 / p)

theorem purePowerLawProfile_def (CStar p i₀ : ℝ) :
    purePowerLawProfile CStar p i₀ = fun t ↦
      if p = 0 then
        i₀ * Real.exp (-CStar * t)
      else
        max 0 (i₀ ^ (-p) + p * CStar * t) ^ (-1 / p) := rfl

@[grind =] theorem purePowerLawProfile_apply (CStar p i₀ t : ℝ) :
    purePowerLawProfile CStar p i₀ t =
      if p = 0 then
        i₀ * Real.exp (-CStar * t)
      else
        max 0 (i₀ ^ (-p) + p * CStar * t) ^ (-1 / p) := rfl

/-- For $p = 0$, `purePowerLawProfile` reduces to exponential decay $i_0 \exp(-C_* t)$. -/
@[simp, grind =] theorem purePowerLawProfile_zero_p (CStar i₀ t : ℝ) :
    purePowerLawProfile CStar 0 i₀ t = i₀ * Real.exp (-CStar * t) := by
  rw [purePowerLawProfile_apply]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- For $p \ne 0$, `purePowerLawProfile` reduces to
$\max(0, i_0^{-p} + p C_* t)^{-1 / p}$. -/
theorem purePowerLawProfile_of_ne_zero {CStar p i₀ t : ℝ} (hp : p ≠ 0) :
    purePowerLawProfile CStar p i₀ t = max 0 (i₀ ^ (-p) + p * CStar * t) ^ (-1 / p) := by
  rw [purePowerLawProfile_apply]
  split_ifs with h
  · exact absurd h hp
  · rfl

/-- Initial value `purePowerLawProfile CStar p i₀ 0 = i₀` for $0 < i_0$. -/
theorem purePowerLawProfile_zero {CStar p i₀ : ℝ} (hi₀ : 0 < i₀) :
    purePowerLawProfile CStar p i₀ 0 = i₀ := by
  by_cases hp : p = 0
  · subst hp
    simp
  · rw [purePowerLawProfile_of_ne_zero hp, mul_zero, add_zero,
      max_eq_right (Real.rpow_nonneg hi₀.le (-p)), ← Real.rpow_mul hi₀.le]
    have hexp : -p * (-1 / p) = 1 := by field_simp
    rw [hexp, Real.rpow_one]

private lemma purePowerLawProfile_eq_rpow_of_inner_pos {CStar p i₀ t : ℝ}
    (hp : p ≠ 0) (hu : 0 < i₀ ^ (-p) + p * CStar * t) :
    purePowerLawProfile CStar p i₀ t = (i₀ ^ (-p) + p * CStar * t) ^ (-1 / p) := by
  rw [purePowerLawProfile_of_ne_zero hp, max_eq_right hu.le]

private lemma hasDerivAt_purePowerLawProfile_of_inner_pos {CStar p i₀ t : ℝ}
    (hp : p ≠ 0) (hu : 0 < i₀ ^ (-p) + p * CStar * t) :
    HasDerivAt (purePowerLawProfile CStar p i₀)
      (-CStar * (purePowerLawProfile CStar p i₀ t) ^ (p + 1)) t := by
  let u : ℝ → ℝ := fun s ↦ i₀ ^ (-p) + p * CStar * s
  have hu_cont : Continuous u := continuous_const.add (continuous_const.mul continuous_id)
  have hu_nhds : {s : ℝ | 0 < u s} ∈ 𝓝 t :=
    hu_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds hu)
  have heq : purePowerLawProfile CStar p i₀ =ᶠ[𝓝 t] fun s ↦ (u s) ^ (-1 / p) := by
    filter_upwards [hu_nhds] with s hs
    exact purePowerLawProfile_eq_rpow_of_inner_pos hp hs
  have hdu : HasDerivAt u (p * CStar) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ p * CStar * s) (p * CStar) t := by
      simpa using (hasDerivAt_id t).const_mul (p * CStar)
    simpa [u] using h1.const_add (i₀ ^ (-p))
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-1 / p)) ((-1 / p) * u t ^ (-1 / p - 1)) (u t) :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd_rpow : HasDerivAt (fun s ↦ (u s) ^ (-1 / p))
      ((-1 / p) * u t ^ (-1 / p - 1) * (p * CStar)) t :=
    hrpow.comp t hdu
  have hd_val : (-1 / p) * u t ^ (-1 / p - 1) * (p * CStar) =
      -CStar * (purePowerLawProfile CStar p i₀ t) ^ (p + 1) := by
    rw [purePowerLawProfile_eq_rpow_of_inner_pos hp hu, ← Real.rpow_mul hu.le]
    have hexp : -1 / p * (p + 1) = -1 / p - 1 := by
      field_simp
      ring
    have hcoef : (-1 / p) * (p * CStar) = -CStar := by
      field_simp
    rw [hexp]
    calc
      (-1 / p) * u t ^ (-1 / p - 1) * (p * CStar)
        = ((-1 / p) * (p * CStar)) * u t ^ (-1 / p - 1) := by ring
      _ = -CStar * u t ^ (-1 / p - 1) := by rw [hcoef]
  rw [hd_val] at hd_rpow
  exact hd_rpow.congr_of_eventuallyEq heq

/-- For $0 \le p$, $0 < C_*$, and $0 < i_0$, `purePowerLawProfile` satisfies
$I'(t) = -C_* I(t)^{p + 1}$ at every $t \ge 0$. -/
theorem hasDerivAt_purePowerLawProfile_of_nonneg {CStar p i₀ t : ℝ}
    (hp : 0 ≤ p) (hi₀ : 0 < i₀) (ht : 0 ≤ t) (hC : 0 ≤ CStar) :
    HasDerivAt (purePowerLawProfile CStar p i₀)
      (-CStar * (purePowerLawProfile CStar p i₀ t) ^ (p + 1)) t := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hlin : HasDerivAt (fun s : ℝ ↦ -CStar * s) (-CStar) t := by
      simpa using (hasDerivAt_id t).const_mul (-CStar)
    have hd := (hlin.exp).const_mul i₀
    have hfun : (fun s : ℝ ↦ i₀ * Real.exp (-CStar * s)) = purePowerLawProfile CStar 0 i₀ := by
      ext s
      simp
    rw [hfun] at hd
    convert hd using 1
    rw [purePowerLawProfile_zero_p, zero_add, Real.rpow_one]
    ring
  · have hu : 0 < i₀ ^ (-p) + p * CStar * t :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hi₀ (-p)) (by positivity)
    exact hasDerivAt_purePowerLawProfile_of_inner_pos hp_pos.ne' hu

/-- Strict positivity of `purePowerLawProfile CStar p i₀ t` for $0 \le p$, $0 \le C_*$, $0 < i_0$,
and $0 \le t$. -/
theorem purePowerLawProfile_pos_of_nonneg {CStar p i₀ t : ℝ}
    (hC : 0 ≤ CStar) (hp : 0 ≤ p) (hi₀ : 0 < i₀) (ht : 0 ≤ t) :
    0 < purePowerLawProfile CStar p i₀ t := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [purePowerLawProfile_zero_p]
    positivity
  · have hu : 0 < i₀ ^ (-p) + p * CStar * t :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hi₀ (-p)) (by positivity)
    rw [purePowerLawProfile_eq_rpow_of_inner_pos hp_pos.ne' hu]
    exact Real.rpow_pos_of_pos hu (-1 / p)

/-- Strict positivity of `purePowerLawProfile CStar p i₀ t` prior to the finite extinction time
$t < i_0^{-p} / (-p C_*)$ when $p < 0$ and $0 < C_*$. -/
theorem purePowerLawProfile_pos_of_neg {CStar p i₀ t : ℝ}
    (hC : 0 < CStar) (hp : p < 0) (ht : t < i₀ ^ (-p) / (-p * CStar)) :
    0 < purePowerLawProfile CStar p i₀ t := by
  have hden : 0 < -p * CStar := mul_pos (neg_pos.mpr hp) hC
  have hmul : (-p * CStar) * t < i₀ ^ (-p) := (lt_div_iff₀' hden).mp ht
  have hu : 0 < i₀ ^ (-p) + p * CStar * t := by linarith
  rw [purePowerLawProfile_eq_rpow_of_inner_pos hp.ne hu]
  exact Real.rpow_pos_of_pos hu (-1 / p)

/-- For $p < 0$ and $0 < C_*$, `purePowerLawProfile` satisfies $I'(t) = -C_* I(t)^{p + 1}$ at every
$t < i_0^{-p} / (-p C_*)$. -/
theorem hasDerivAt_purePowerLawProfile_of_neg {CStar p i₀ t : ℝ}
    (hC : 0 < CStar) (hp : p < 0) (ht : t < i₀ ^ (-p) / (-p * CStar)) :
    HasDerivAt (purePowerLawProfile CStar p i₀)
      (-CStar * (purePowerLawProfile CStar p i₀ t) ^ (p + 1)) t := by
  have hden : 0 < -p * CStar := mul_pos (neg_pos.mpr hp) hC
  have hmul : (-p * CStar) * t < i₀ ^ (-p) := (lt_div_iff₀' hden).mp ht
  have hu : 0 < i₀ ^ (-p) + p * CStar * t := by linarith
  exact hasDerivAt_purePowerLawProfile_of_inner_pos hp.ne hu

/-- Exact vanishing of `purePowerLawProfile` for all $t \ge i_0^{-p} / (-p C_*)$ when $p < 0$ and
$0 < C_*$. -/
theorem purePowerLawProfile_eq_zero_of_ge {CStar p i₀ t : ℝ}
    (hC : 0 < CStar) (hp : p < 0) (ht : i₀ ^ (-p) / (-p * CStar) ≤ t) :
    purePowerLawProfile CStar p i₀ t = 0 := by
  have hden : 0 < -p * CStar := mul_pos (neg_pos.mpr hp) hC
  have hmul : i₀ ^ (-p) ≤ (-p * CStar) * t := (div_le_iff₀' hden).mp ht
  have hu : i₀ ^ (-p) + p * CStar * t ≤ 0 := by linarith
  have hexp_ne : -1 / p ≠ 0 := div_ne_zero (by norm_num) hp.ne
  rw [purePowerLawProfile_of_ne_zero hp.ne, max_eq_left hu, Real.zero_rpow hexp_ne]

/-- Finite-time extinction `purePowerLawProfile CStar p i₀ (i₀ ^ (-p) / (-p * CStar)) = 0` when
$p < 0$ and $0 < C_*$. -/
theorem purePowerLawProfile_extinction {CStar p i₀ : ℝ} (hC : 0 < CStar) (hp : p < 0) :
    purePowerLawProfile CStar p i₀ (i₀ ^ (-p) / (-p * CStar)) = 0 :=
  purePowerLawProfile_eq_zero_of_ge hC hp le_rfl

private lemma tendsto_purePowerLawProfile_nhdsLT_zero {CStar p i₀ : ℝ}
    (hC : 0 < CStar) (hp : p < 0) :
    Tendsto (purePowerLawProfile CStar p i₀)
      (𝓝[<] (i₀ ^ (-p) / (-p * CStar))) (𝓝 0) := by
  set T := i₀ ^ (-p) / (-p * CStar)
  have hexp_pos : 0 < -1 / p := div_pos_of_neg_of_neg (by norm_num) hp
  have hu_tendsto : Tendsto (fun t : ℝ ↦ i₀ ^ (-p) + p * CStar * t) (𝓝 T) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ i₀ ^ (-p) + p * CStar * t) T :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hval : i₀ ^ (-p) + p * CStar * T = 0 := by
      have hden : -p * CStar ≠ 0 := (mul_pos (neg_pos.mpr hp) hC).ne'
      dsimp [T]
      field_simp
      simp [hp.ne]
    simpa [hval] using hcont.tendsto
  have hrpow_tendsto :
      Tendsto (fun t : ℝ ↦ (i₀ ^ (-p) + p * CStar * t) ^ (-1 / p)) (𝓝[<] T) (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ (-1 / p)) = 0 := Real.zero_rpow hexp_pos.ne'
    rw [← h0]
    exact (Real.continuousAt_rpow_const 0 (-1 / p) (Or.inr hexp_pos.le)).tendsto.comp
      (hu_tendsto.mono_left nhdsWithin_le_nhds)
  refine hrpow_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hden : 0 < -p * CStar := mul_pos (neg_pos.mpr hp) hC
  have hmul : (-p * CStar) * t < i₀ ^ (-p) := (lt_div_iff₀' hden).mp ht
  have hu : 0 < i₀ ^ (-p) + p * CStar * t := by linarith
  exact (purePowerLawProfile_eq_rpow_of_inner_pos hp.ne hu).symm

/-- Soft-landing left-hand derivative limit $\lim_{t \to T_*^-} I'(t) = 0$ in the Fast-fashion
regime $-1 < p < 0$ ($0 < C_*$). -/
theorem tendsto_deriv_purePowerLawProfile_softLanding {CStar p i₀ : ℝ}
    (hC : 0 < CStar) (hp : IsFastFashionExponent p) :
    Tendsto (deriv (purePowerLawProfile CStar p i₀))
      (𝓝[<] (i₀ ^ (-p) / (-p * CStar))) (𝓝 0) := by
  obtain ⟨hp_gt, hp_lt⟩ := isFastFashionExponent_iff.mp hp
  set T := i₀ ^ (-p) / (-p * CStar)
  have hp1 : 0 < p + 1 := by linarith
  have hprof := tendsto_purePowerLawProfile_nhdsLT_zero (i₀ := i₀) hC hp_lt
  have hrpow :
      Tendsto (fun t ↦ -CStar * (purePowerLawProfile CStar p i₀ t) ^ (p + 1))
        (𝓝[<] T) (𝓝 0) := by
    have hzero : -CStar * (0 : ℝ) ^ (p + 1) = 0 := by
      rw [Real.zero_rpow hp1.ne', mul_zero]
    rw [← hzero]
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const 0 (p + 1) (Or.inr hp1.le)).tendsto.comp hprof)
  refine hrpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((hasDerivAt_purePowerLawProfile_of_neg hC hp_lt ht).deriv).symm

/-- Hard-landing finite negative slope limit $\lim_{t \to T_*^-} I'(t) = -C_*$ at the critical Fad
exponent $p = -1$ ($0 < C_*$). -/
theorem tendsto_deriv_purePowerLawProfile_neg_one {CStar i₀ : ℝ} (hC : 0 < CStar) :
    Tendsto (deriv (purePowerLawProfile CStar (-1) i₀))
      (𝓝[<] (i₀ ^ (-(-1 : ℝ)) / (-(-1 : ℝ) * CStar))) (𝓝 (-CStar)) := by
  set T := i₀ ^ (-(-1 : ℝ)) / (-(-1 : ℝ) * CStar)
  have hp : (-1 : ℝ) < 0 := by norm_num
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(hasDerivAt_purePowerLawProfile_of_neg hC hp ht).deriv]
  norm_num

/-- Hard-landing infinite negative slope limit $\lim_{t \to T_*^-} I'(t) = -\infty$ (`atBot`) for
strictly sub-critical Fad exponents $p < -1$ ($0 < C_*$). -/
theorem tendsto_deriv_purePowerLawProfile_lt_neg_one {CStar p i₀ : ℝ}
    (hC : 0 < CStar) (hp : p < -1) :
    Tendsto (deriv (purePowerLawProfile CStar p i₀))
      (𝓝[<] (i₀ ^ (-p) / (-p * CStar))) atBot := by
  have hp0 : p < 0 := by linarith
  have hp1 : p + 1 < 0 := by linarith
  set T := i₀ ^ (-p) / (-p * CStar)
  have hprof_nhdsGT :
      Tendsto (purePowerLawProfile CStar p i₀) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_purePowerLawProfile_nhdsLT_zero hC hp0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact purePowerLawProfile_pos_of_neg hC hp0 ht
  have hrpow_atTop :
      Tendsto (fun t ↦ (purePowerLawProfile CStar p i₀ t) ^ (p + 1)) (𝓝[<] T) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero hp1).comp hprof_nhdsGT
  have hmul_atBot :
      Tendsto (fun t ↦ -CStar * (purePowerLawProfile CStar p i₀ t) ^ (p + 1))
        (𝓝[<] T) atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC) hrpow_atTop
  refine hmul_atBot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((hasDerivAt_purePowerLawProfile_of_neg hC hp0 ht).deriv).symm

end Papers.arxiv_2304_10225
