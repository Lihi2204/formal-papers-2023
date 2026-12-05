module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev B. Klebanov, Yulia V. Kuvaeva,
   "Heavy-tailed probability distributions in social sciences", arXiv:2301.09393 (v1),
   https://arxiv.org/abs/2301.09393v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2301_09393.Basic
public import Papers.arxiv_2301_09393.CapitalChebyshev
public import Papers.arxiv_2301_09393.CapitalGeometricGamma

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Citation Tail Asymptotics and Journal Impact Factor Breakdown (`arXiv:2301.09393v1`)

This module formalizes Section 3 (`\label{sec3}`, lines 170–224) of Klebanov and Kuvaeva,
*Heavy-tailed probability distributions in social sciences* (`arXiv:2301.09393v1`), together with
joint intended-domain non-vacuity witnesses for the models in Sections 2 and 3.

## Main declarations

- `Papers.arxiv_2301_09393.citationStopProb`,
  `Papers.arxiv_2301_09393.IsCitationCountRV`: cumulative-advantage citation model with
  stopping probabilities `p_k = 1 / (a * k + b)` (`a > 0`, `b ≥ 0`, `a + b > 1`).
- `Papers.arxiv_2301_09393.citation_pmf_eq_pochhammer`,
  `Papers.arxiv_2301_09393.citation_pmf_hasSum_one`,
  `Papers.arxiv_2301_09393.citation_tail_eq_pochhammer`: Pochhammer representations of the
  Yule–Simon/Waring citation PMF and survival function (`\eqref{eq1}`).
- `Papers.arxiv_2301_09393.citation_tail_asymptotic`,
  `Papers.arxiv_2301_09393.citation_heavier_tail_of_lt`,
  `Papers.arxiv_2301_09393.citation_not_integrable_of_one_le`: power-law tail asymptotic
  `ℙ{Y ≥ m} ~ (Γ((a + b)/a) / Γ((a + b - 1)/a)) m^{-1/a}`, heavier tail for larger `a`, and
  infinite mean for `a ≥ 1`.
- `Papers.arxiv_2301_09393.sibuya_pgf`, `Papers.arxiv_2301_09393.poisson_pgf`,
  `Papers.arxiv_2301_09393.poissonSibuya_pgf`: compound Poisson–Sibuya journal citation model
  built on `ProbabilityTheory.poissonMeasure` and `ProbabilityTheory.genSibuyaMeasure 1 p` with
  PGF `exp(-r (1 - z)^p)`.
- `Papers.arxiv_2301_09393.poissonSibuya_not_integrable`,
  `Papers.arxiv_2301_09393.poissonSibuya_sampleMean_tendsto_atTop`: infinite mean and divergence
  to `+∞` of the empirical impact factor `(∑_{k < n} S_k) / n`.
- `Papers.arxiv_2301_09393.exists_nondegenerate_capital_and_citation_models`: concrete
  non-degenerate probability-space witnesses for all models in Sections 2 and 3.

## Source correspondence

- `main.tex` (`\label{sec3}`, lines 170–224).

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2301_09393

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section CitationDistribution

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Stopping probability `p_k = 1 / (a * k + b)` that an article having `k - 1` citations
(`k ≥ 1`) receives no further citations (`main.tex:191`). -/
@[expose]
noncomputable def citationStopProb (a b : ℝ) (k : ℕ) : ℝ :=
  1 / (a * (k : ℝ) + b)

/-- Definition unfolding lemma for `citationStopProb`. -/
theorem citationStopProb_def (a b : ℝ) (k : ℕ) :
    citationStopProb a b k = 1 / (a * (k : ℝ) + b) :=
  rfl

/-- Standing Assumptions 1–3 of Section 3 (`main.tex:176-201`): `Y` is a positive integer-valued
citation count (`ℙ{Y = 0} = 0`) with stopping probabilities `p_k = 1 / (a * k + b)` where
`a > 0`, `b ≥ 0`, and `a + b > 1`. -/
def IsCitationCountRV (a b : ℝ) (Y : Ω → ℕ) (P : Measure Ω) : Prop :=
  0 < a ∧ 0 ≤ b ∧ 1 < a + b ∧ Measurable Y ∧ P.real {ω | Y ω = 0} = 0 ∧
    ∀ n : ℕ, 1 ≤ n →
      P.real {ω | Y ω = n} =
        citationStopProb a b n * ∏ k ∈ Finset.Icc 1 (n - 1), (1 - citationStopProb a b k)

/-- Unfolding characterization of `IsCitationCountRV`. -/
theorem isCitationCountRV_iff {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω} :
    IsCitationCountRV a b Y P ↔
      0 < a ∧ 0 ≤ b ∧ 1 < a + b ∧ Measurable Y ∧ P.real {ω | Y ω = 0} = 0 ∧
        ∀ n : ℕ, 1 ≤ n →
          P.real {ω | Y ω = n} =
            citationStopProb a b n * ∏ k ∈ Finset.Icc 1 (n - 1), (1 - citationStopProb a b k) :=
  Iff.rfl

private theorem one_sub_citationStopProb_eq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (j : ℕ) :
    1 - citationStopProb a b (j + 1) =
      ((a + b - 1) / a + (j : ℝ)) / ((a + b) / a + (j : ℝ)) := by
  have hden1 : a * ((j + 1 : ℕ) : ℝ) + b ≠ 0 := by
    push_cast
    positivity
  have hden2 : (a + b) / a + (j : ℝ) ≠ 0 := by
    have h1 : 0 < (a + b) / a := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [citationStopProb_def, one_sub_div hden1]
  field_simp [ha.ne', hden1, hden2]
  push_cast
  ring

private theorem prod_one_sub_citationStopProb_eq_pochhammer {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : 1 < a + b) (m : ℕ) :
    ∏ k ∈ Finset.Icc 1 m, (1 - citationStopProb a b k) =
      (ascPochhammer ℝ m).eval ((a + b - 1) / a) / (ascPochhammer ℝ m).eval ((a + b) / a) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h_not_mem : m + 1 ∉ Finset.Icc 1 m := by simp
    have h_icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h_icc, Finset.prod_insert h_not_mem, ih, one_sub_citationStopProb_eq ha hb m,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hc2 : 0 < (a + b) / a := by positivity
    have hp2 : (ascPochhammer ℝ m).eval ((a + b) / a) ≠ 0 :=
      (ascPochhammer_pos m ((a + b) / a) hc2).ne'
    have hstep : (a + b) / a + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp [hp2, hstep]

/-- Pochhammer representation of the citation count PMF (`main.tex:199-200`):
`ℙ{Y = n} = ((a + b - 1)/a)_{n - 1} / ((a * n + b) * ((a + b)/a)_{n - 1})` for `n ≥ 1`. -/
theorem citation_pmf_eq_pochhammer {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω}
    (hY : IsCitationCountRV a b Y P) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | Y ω = n} =
      (ascPochhammer ℝ (n - 1)).eval ((a + b - 1) / a) /
        ((a * (n : ℝ) + b) * (ascPochhammer ℝ (n - 1)).eval ((a + b) / a)) := by
  obtain ⟨ha, hb, hab, _, _, hpmf⟩ := hY
  rw [hpmf n hn, citationStopProb_def, prod_one_sub_citationStopProb_eq_pochhammer ha hb hab]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem citation_pmf_succ_telescoping {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    (ascPochhammer ℝ m).eval ((a + b - 1) / a) /
        ((a * ((m + 1 : ℕ) : ℝ) + b) * (ascPochhammer ℝ m).eval ((a + b) / a)) =
      (ascPochhammer ℝ m).eval ((a + b - 1) / a) / (ascPochhammer ℝ m).eval ((a + b) / a) -
        (ascPochhammer ℝ (m + 1)).eval ((a + b - 1) / a) /
          (ascPochhammer ℝ (m + 1)).eval ((a + b) / a) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  have hc2 : 0 < (a + b) / a := by positivity
  have hp2 : (ascPochhammer ℝ m).eval ((a + b) / a) ≠ 0 :=
    (ascPochhammer_pos m ((a + b) / a) hc2).ne'
  have hstep : (a + b) / a + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden : a * ((m + 1 : ℕ) : ℝ) + b ≠ 0 := by
    push_cast
    positivity
  field_simp [ha.ne', hp2, hstep, hden]
  push_cast
  ring

private theorem citation_partial_sum_eq {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω}
    (hY : IsCitationCountRV a b Y P) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), P.real {ω | Y ω = n} =
      1 - (ascPochhammer ℝ m).eval ((a + b - 1) / a) /
        (ascPochhammer ℝ m).eval ((a + b) / a) := by
  have ⟨ha, hb, _, _, h0, _⟩ := hY
  induction m with
  | zero =>
    simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, citation_pmf_eq_pochhammer hY (Nat.succ_pos m)]
    simp only [Nat.succ_sub_one]
    rw [citation_pmf_succ_telescoping ha hb m]
    ring

/-- The citation count probabilities `ℙ{Y = n}` sum to `1`. -/
theorem citation_pmf_hasSum_one {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : IsCitationCountRV a b Y P) :
    HasSum (fun n : ℕ ↦ P.real {ω | Y ω = n}) 1 := by
  have hmeas := hY.2.2.2.1
  have h_disj : Pairwise fun n₁ n₂ : ℕ ↦ Disjoint {ω | Y ω = n₁} {ω | Y ω = n₂} := by
    intro n₁ n₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h_union : (⋃ n : ℕ, {ω | Y ω = n}) = Set.univ := by
    ext ω
    simp
  have h_enn : HasSum (fun n : ℕ ↦ P {ω | Y ω = n}) 1 := by
    have hs := CompleteLattice.summable.hasSum (f := fun n : ℕ ↦ P {ω | Y ω = n})
    rw [← measure_iUnion h_disj (fun n ↦ hmeas (measurableSet_singleton n)), h_union,
      measure_univ] at hs
    exact hs
  have h_real := ENNReal.tendsto_toReal ENNReal.one_ne_top |>.comp h_enn.tendsto_sum_nat
  rw [ENNReal.toReal_one] at h_real
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg)]
  refine h_real.congr fun N ↦ ?_
  simp [Measure.real, ENNReal.toReal_sum (fun n _ ↦ measure_ne_top P _)]

/-- Pochhammer representation of the upper tail probability (`\eqref{eq1}`, `main.tex:206-207`):
`ℙ{Y ≥ m} = ((a + b - 1)/a)_{m - 1} / ((a + b)/a)_{m - 1}` for `m ≥ 1`. -/
theorem citation_tail_eq_pochhammer {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : IsCitationCountRV a b Y P) {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | m ≤ Y ω} =
      (ascPochhammer ℝ (m - 1)).eval ((a + b - 1) / a) /
        (ascPochhammer ℝ (m - 1)).eval ((a + b) / a) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hmeas := hY.2.2.2.1
  have h_compl : {ω | k + 1 ≤ Y ω} = (⋃ n ∈ Finset.range (k + 1), {ω | Y ω = n})ᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, not_exists]
    constructor
    · intro (h : k + 1 ≤ Y ω) i hi (heq : Y ω = i)
      omega
    · intro h
      by_contra hlt
      exact h (Y ω) (Nat.lt_of_not_ge hlt) rfl
  have h_disj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
      (fun n ↦ {ω | Y ω = n}) := by
    intro n₁ _ n₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h_lt_prob : P.real (⋃ n ∈ Finset.range (k + 1), {ω | Y ω = n}) =
      ∑ n ∈ Finset.range (k + 1), P.real {ω | Y ω = n} := by
    rw [Measure.real, measure_biUnion_finset h_disj (fun n _ ↦ hmeas (measurableSet_singleton n)),
      ENNReal.toReal_sum (fun n _ ↦ measure_ne_top P _)]
    rfl
  have h_univ : P.real (⋃ n ∈ Finset.range (k + 1), {ω | Y ω = n}) +
      P.real (⋃ n ∈ Finset.range (k + 1), {ω | Y ω = n})ᶜ = 1 := by
    have h_meas_compl : MeasurableSet (⋃ n ∈ Finset.range (k + 1), {ω | Y ω = n})ᶜ :=
      (Finset.measurableSet_biUnion _ fun n _ ↦ hmeas (measurableSet_singleton n)).compl
    rw [← measureReal_union disjoint_compl_right h_meas_compl
      (measure_ne_top P _) (measure_ne_top P _), Set.union_compl_self, probReal_univ]
  rw [h_compl]
  simp only [Nat.add_sub_cancel]
  linarith [h_univ, h_lt_prob, citation_partial_sum_eq hY k]

private theorem ascPochhammer_eval_eq_gamma_div {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (ascPochhammer ℝ k).eval c = Real.Gamma (c + k) / Real.Gamma c := by
  induction k with
  | zero =>
    simp [(Real.Gamma_pos_of_pos hc).ne']
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), div_mul_eq_mul_div, mul_comm (c + k)]

private theorem gamma_add_nat_eq_mul {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + k) = Real.Gamma s * ∏ i ∈ Finset.range k, (s + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

private theorem tendsto_gamma_add_div_gamma_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ (Real.Gamma ((n : ℝ) + x) / Real.Gamma (n : ℝ)) / (n : ℝ) ^ x)
      atTop (𝓝 1) := by
  have hfeq : ∀ {y : ℝ}, 0 < y → (Real.log ∘ Real.Gamma) (y + 1) =
      (Real.log ∘ Real.Gamma) y + Real.log y := by
    intro y hy
    simp only [Function.comp_apply]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have h_lower : Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / (n : ℝ)) ^ x) atTop (𝓝 1) := by
    have h_ratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    simpa [Real.one_rpow] using h_ratio.rpow_const (Or.inr hx0.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have h_log := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma hfeq hn hx0
    simp only [Function.comp_apply] at h_log
    have h_exp := Real.exp_le_exp.mpr h_log
    rw [Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hn_pos),
      Real.exp_log (Real.Gamma_pos_of_pos (by positivity))] at h_exp
    have h_div : ((n : ℝ) - 1) ^ x ≤ Real.Gamma ((n : ℝ) + x) / Real.Gamma (n : ℝ) := by
      rw [le_div_iff₀ (Real.Gamma_pos_of_pos hn_pos), Real.rpow_def_of_pos hn1_pos, mul_comm _ x]
      linarith [mul_comm (Real.Gamma (n : ℝ)) (Real.exp (x * Real.log ((n : ℝ) - 1)))]
    rw [Real.div_rpow hn1_pos.le hn_pos.le]
    exact div_le_div_of_nonneg_right h_div (Real.rpow_pos_of_pos hn_pos x).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : n ≠ 0 := by omega
    have h_log := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma hfeq hn_ne hx0 hx1
    simp only [Function.comp_apply] at h_log
    have h_exp := Real.exp_le_exp.mpr h_log
    rw [Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hn_pos),
      Real.exp_log (Real.Gamma_pos_of_pos (by positivity))] at h_exp
    have h_div : Real.Gamma ((n : ℝ) + x) / Real.Gamma (n : ℝ) ≤ (n : ℝ) ^ x := by
      rw [div_le_iff₀ (Real.Gamma_pos_of_pos hn_pos), Real.rpow_def_of_pos hn_pos, mul_comm _ x]
      linarith [mul_comm (Real.Gamma (n : ℝ)) (Real.exp (x * Real.log (n : ℝ)))]
    exact (div_le_one (Real.rpow_pos_of_pos hn_pos x)).mpr h_div

private theorem tendsto_gamma_add_div_gamma_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Real.Gamma ((n : ℝ) + c) / Real.Gamma (n : ℝ)) / (n : ℝ) ^ c)
      atTop (𝓝 1) := by
  let k₀ : ℕ := Nat.ceil c - 1
  have hk₀_lt : (k₀ : ℝ) < c := by
    have hceil_pos : 1 ≤ Nat.ceil c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc).ne'
    have hsub : ((Nat.ceil c - 1 : ℕ) : ℝ) = (Nat.ceil c : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    dsimp only [k₀]
    rw [hsub]
    linarith [Nat.ceil_lt_add_one hc.le]
  have hr_pos : 0 < c - (k₀ : ℝ) := sub_pos.mpr hk₀_lt
  have hr_le : c - (k₀ : ℝ) ≤ 1 := by
    have hceil_pos : 1 ≤ Nat.ceil c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc).ne'
    have hsub : ((Nat.ceil c - 1 : ℕ) : ℝ) = (Nat.ceil c : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    dsimp only [k₀]
    rw [hsub]
    linarith [Nat.le_ceil c]
  have h1 : Tendsto (fun n : ℕ ↦
      (Real.Gamma (((n + k₀ : ℕ) : ℝ) + (c - (k₀ : ℝ))) / Real.Gamma ((n + k₀ : ℕ) : ℝ)) /
        ((n + k₀ : ℕ) : ℝ) ^ (c - (k₀ : ℝ))) atTop (𝓝 1) :=
    (tendsto_gamma_add_div_gamma_of_Ioc hr_pos hr_le).comp (tendsto_add_atTop_nat k₀)
  have h2 : Tendsto (fun n : ℕ ↦
      (Real.Gamma ((n + k₀ : ℕ) : ℝ) / Real.Gamma (n : ℝ)) / (n : ℝ) ^ (k₀ : ℝ))
      atTop (𝓝 1) := by
    have hprod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range k₀, (((n : ℝ) + (i : ℝ)) / (n : ℝ)))
        atTop (𝓝 1) := by
      induction k₀ with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.prod_range_succ]
        have hm_term : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (m : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
          have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (m : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hi
          refine hi.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]
        simpa using ihm.mul hm_term
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg : Real.Gamma ((n + k₀ : ℕ) : ℝ) =
        Real.Gamma (n : ℝ) * ∏ i ∈ Finset.range k₀, ((n : ℝ) + (i : ℝ)) := by
      rw [Nat.cast_add]
      exact gamma_add_nat_eq_mul hn_pos k₀
    rw [hg, mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hn_pos).ne', Real.rpow_natCast,
      Finset.prod_div_distrib]
    simp [Finset.prod_const, Finset.card_range]
  have h3 : Tendsto (fun n : ℕ ↦ (((n + k₀ : ℕ) : ℝ) / (n : ℝ)) ^ (c - (k₀ : ℝ)))
      atTop (𝓝 1) := by
    have h_ratio : Tendsto (fun n : ℕ ↦ ((n + k₀ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (k₀ : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hi
      refine hi.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn0]
    simpa [Real.one_rpow] using h_ratio.rpow_const (Or.inr hr_pos.le)
  have h123 := (h1.mul h2).mul h3
  rw [one_mul, one_mul] at h123
  refine h123.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n + k₀ : ℕ) : ℝ) := by positivity
  have hg_ne : Real.Gamma ((n + k₀ : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hnk_pos).ne'
  have hg0_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have h_arg : ((n + k₀ : ℕ) : ℝ) + (c - (k₀ : ℝ)) = (n : ℝ) + c := by
    push_cast
    ring
  rw [h_arg, Real.div_rpow hnk_pos.le hn_pos.le]
  have h_rpow : (n : ℝ) ^ (c - (k₀ : ℝ)) * (n : ℝ) ^ (k₀ : ℝ) = (n : ℝ) ^ c := by
    rw [← Real.rpow_add hn_pos]
    ring_nf
  calc
    (Real.Gamma ((n : ℝ) + c) / Real.Gamma ((n + k₀ : ℕ) : ℝ)) /
          ((n + k₀ : ℕ) : ℝ) ^ (c - (k₀ : ℝ)) *
        ((Real.Gamma ((n + k₀ : ℕ) : ℝ) / Real.Gamma (n : ℝ)) / (n : ℝ) ^ (k₀ : ℝ)) *
        (((n + k₀ : ℕ) : ℝ) ^ (c - (k₀ : ℝ)) / (n : ℝ) ^ (c - (k₀ : ℝ)))
      = (Real.Gamma ((n : ℝ) + c) / Real.Gamma (n : ℝ)) /
          ((n : ℝ) ^ (c - (k₀ : ℝ)) * (n : ℝ) ^ (k₀ : ℝ)) := by
        field_simp [hg_ne, hg0_ne, (Real.rpow_pos_of_pos hnk_pos _).ne',
          (Real.rpow_pos_of_pos hn_pos _).ne']
    _ = (Real.Gamma ((n : ℝ) + c) / Real.Gamma (n : ℝ)) / (n : ℝ) ^ c := by rw [h_rpow]

/-- Power-law tail asymptotic of the citation count (`\eqref{eq1}`, `main.tex:205-208`):
`ℙ{Y ≥ m} / ((Γ((a + b)/a) / Γ((a + b - 1)/a)) * m^{-(1/a)}) → 1` as `m → ∞`. -/
theorem citation_tail_asymptotic {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : IsCitationCountRV a b Y P) :
    Tendsto (fun m : ℕ ↦
      P.real {ω | m ≤ Y ω} /
        ((Real.Gamma ((a + b) / a) / Real.Gamma ((a + b - 1) / a)) * (m : ℝ) ^ (-(1 / a))))
      atTop (𝓝 1) := by
  have ⟨ha, hb, hab, _, _, _⟩ := hY
  let c₁ : ℝ := (a + b - 1) / a
  let c₂ : ℝ := (a + b) / a
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have : 0 < a + b - 1 := by linarith
    positivity
  have hc₂ : 0 < c₂ := by
    dsimp only [c₂]
    positivity
  have hc_diff : c₁ - c₂ = -(1 / a) := by
    dsimp only [c₁, c₂]
    ring
  have h1 : Tendsto (fun m : ℕ ↦
      (Real.Gamma (((m - 1 : ℕ) : ℝ) + c₁) / Real.Gamma ((m - 1 : ℕ) : ℝ)) /
        ((m - 1 : ℕ) : ℝ) ^ c₁) atTop (𝓝 1) :=
    (tendsto_gamma_add_div_gamma_of_pos hc₁).comp (tendsto_sub_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ ↦
      (Real.Gamma (((m - 1 : ℕ) : ℝ) + c₂) / Real.Gamma ((m - 1 : ℕ) : ℝ)) /
        ((m - 1 : ℕ) : ℝ) ^ c₂) atTop (𝓝 1) :=
    (tendsto_gamma_add_div_gamma_of_pos hc₂).comp (tendsto_sub_atTop_nat 1)
  have h3 : Tendsto (fun m : ℕ ↦ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (c₁ - c₂)) atTop (𝓝 1) := by
    have h_ratio : Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have hi : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      rw [sub_zero] at hi
      refine hi.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hm, Nat.cast_one]
      field_simp [hm0]
    simpa [Real.one_rpow] using h_ratio.rpow_const (Or.inl one_ne_zero)
  have h_comb := (h1.div h2 one_ne_zero).mul h3
  rw [div_one, one_mul] at h_comb
  refine h_comb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [citation_tail_eq_pochhammer hY (by omega),
    ascPochhammer_eval_eq_gamma_div hc₁, ascPochhammer_eval_eq_gamma_div hc₂]
  have hgc₁ : Real.Gamma c₁ ≠ 0 := (Real.Gamma_pos_of_pos hc₁).ne'
  have hgc₂ : Real.Gamma c₂ ≠ 0 := (Real.Gamma_pos_of_pos hc₂).ne'
  have hgk : Real.Gamma ((m - 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
  have hgc₂k : Real.Gamma (c₂ + ((m - 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h_rpow_ratio : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (-(1 / a)) =
      ((m - 1 : ℕ) : ℝ) ^ c₁ / (((m - 1 : ℕ) : ℝ) ^ c₂ * (m : ℝ) ^ (-(1 / a))) := by
    rw [← hc_diff, Real.div_rpow hk_pos.le hm_pos.le, Real.rpow_sub hk_pos, div_div]
  simp only [Pi.div_apply]
  rw [hc_diff, h_rpow_ratio, add_comm c₁, add_comm c₂]
  dsimp only [c₁, c₂]
  field_simp [hgc₁, hgc₂, hgk, hgc₂k, (Real.rpow_pos_of_pos hk_pos _).ne',
    (Real.rpow_pos_of_pos hm_pos _).ne']

/-- Larger cumulative-advantage parameter `a` produces a strictly heavier tail (`main.tex:212`):
for `0 < a₁ < a₂`, `m^{-(1/a₁)} / m^{-(1/a₂)} → 0` as `m → ∞`. -/
theorem citation_heavier_tail_of_lt {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (hlt : a₁ < a₂) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / a₁)) / (m : ℝ) ^ (-(1 / a₂))) atTop (𝓝 0) := by
  have ha₂ : 0 < a₂ := ha₁.trans hlt
  have hexp : -(1 / a₁) - -(1 / a₂) < 0 := by
    have hinv : 1 / a₂ < 1 / a₁ := one_div_lt_one_div_of_lt ha₁ hlt
    linarith
  have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / a₁) - -(1 / a₂))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).congr fun x ↦ by ring_nf
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / a₁) - -(1 / a₂))) atTop (𝓝 0) :=
    hlim0.comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.rpow_sub hm_pos (-(1 / a₁)) (-(1 / a₂))

/-- For `1 ≤ a`, the citation count `Y` has infinite mean (`¬ Integrable (fun ω ↦ (Y ω : ℝ)) P`). -/
theorem citation_not_integrable_of_one_le {a b : ℝ} {Y : Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : IsCitationCountRV a b Y P) (ha : 1 ≤ a) :
    ¬ Integrable (fun ω ↦ (Y ω : ℝ)) P := by
  intro hInt
  have ⟨ha0, hb, hab, hmeas, _, _⟩ := hY
  let C : ℝ := Real.Gamma ((a + b) / a) / Real.Gamma ((a + b - 1) / a)
  have hc₁ : 0 < (a + b - 1) / a := by
    have : 0 < a + b - 1 := by linarith
    positivity
  have hc₂ : 0 < (a + b) / a := by positivity
  have hC : 0 < C := div_pos (Real.Gamma_pos_of_pos hc₂) (Real.Gamma_pos_of_pos hc₁)
  have hasymp := citation_tail_asymptotic hY
  rw [Metric.tendsto_atTop] at hasymp
  obtain ⟨K₀, hK₀⟩ := hasymp (1 / 2) (by norm_num)
  let K : ℕ := max K₀ 1
  have h_tail_ge : ∀ k : ℕ, K ≤ k → (1 / 2) * C * (k : ℝ)⁻¹ ≤ P.real {ω | k ≤ Y ω} := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hdist := hK₀ k (le_trans (le_max_left K₀ 1) hk)
    rw [Real.dist_eq, abs_lt] at hdist
    have hden_pos : 0 < C * (k : ℝ) ^ (-(1 / a)) :=
      mul_pos hC (Real.rpow_pos_of_pos hk_pos _)
    have hratio : 1 / 2 ≤ P.real {ω | k ≤ Y ω} / (C * (k : ℝ) ^ (-(1 / a))) := by
      dsimp only [C] at hdist ⊢
      linarith [hdist.1]
    have h1 : (1 / 2) * (C * (k : ℝ) ^ (-(1 / a))) ≤ P.real {ω | k ≤ Y ω} :=
      (le_div_iff₀ hden_pos).mp hratio
    have hexp_le : (-1 : ℝ) ≤ -(1 / a) := by
      have : 1 / a ≤ 1 := (div_le_one ha0).mpr ha
      linarith
    have hrpow_le : (k : ℝ)⁻¹ ≤ (k : ℝ) ^ (-(1 / a)) := by
      rw [← Real.rpow_neg_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge_one hexp_le
    calc
      (1 / 2) * C * (k : ℝ)⁻¹ ≤ (1 / 2) * C * (k : ℝ) ^ (-(1 / a)) := by gcongr
      _ = (1 / 2) * (C * (k : ℝ) ^ (-(1 / a))) := by ring
      _ ≤ P.real {ω | k ≤ Y ω} := h1
  have h_sum_le : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, P.real {ω | k ≤ Y ω} ≤ ∫ ω, (Y ω : ℝ) ∂P := by
    intro M
    have h_ind_eq : ∀ k : ℕ, P.real {ω | k ≤ Y ω} =
        ∫ ω, ({ω' | k ≤ Y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P := by
      intro k
      have hset : ({ω' | k ≤ Y ω'} : Set Ω) = Y ⁻¹' Set.Ici k := rfl
      rw [hset, integral_indicator_const (1 : ℝ) (hmeas measurableSet_Ici), smul_eq_mul, mul_one]
    have h_int_and_sum : ∀ s : Finset ℕ,
        Integrable (fun ω ↦ ∑ k ∈ s, {ω' | k ≤ Y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) P ∧
        (∑ k ∈ s, ∫ ω, ({ω' | k ≤ Y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) =
          ∫ ω, (∑ k ∈ s, {ω' | k ≤ Y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert a s ha_not ih =>
        have h_term : Integrable (fun ω ↦ ({ω' | a ≤ Y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
          (integrable_const (1 : ℝ)).indicator (hmeas measurableSet_Ici)
        refine ⟨?_, ?_⟩
        · simp only [Finset.sum_insert ha_not]
          exact h_term.add ih.1
        · rw [Finset.sum_insert ha_not, ih.2, ← integral_add h_term ih.1]
          simp [Finset.sum_insert ha_not]
    simp_rw [h_ind_eq]
    rw [(h_int_and_sum (Finset.Icc 1 M)).2]
    refine integral_mono (h_int_and_sum (Finset.Icc 1 M)).1 hInt fun ω ↦ ?_
    have h_count : ∑ k ∈ Finset.Icc 1 M, {ω' | k ≤ Y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω =
          ((Finset.Icc 1 M).filter (fun k ↦ k ≤ Y ω)).card := by
      simp [Set.indicator_apply]
    rw [h_count]
    have h_sub : (Finset.Icc 1 M).filter (fun k ↦ k ≤ Y ω) ⊆ Finset.Icc 1 (Y ω) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    have h_card := Finset.card_le_card h_sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h_card
    exact Nat.cast_le.mpr h_card
  have h_dyadic : ∀ n : ℕ, (n : ℝ) * (1 / 2) ≤ ∑ k ∈ Finset.range (2 ^ n), (k : ℝ)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h_disj :
          Disjoint (Finset.range (2 ^ n : ℕ)) (Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        omega
      have h_eq : Finset.range (2 ^ (n + 1) : ℕ) =
          Finset.range (2 ^ n : ℕ) ∪ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have hpow : (2 ^ n : ℕ) ≤ (2 ^ (n + 1) : ℕ) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
        omega
      have h_block : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (k : ℝ)⁻¹ := by
        have h_term_le : ∀ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ),
            ((2 ^ (n + 1) : ℕ) : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have : 0 < (2 ^ n : ℕ) := Nat.two_pow_pos n
            exact Nat.cast_pos.mpr (by omega)
          exact inv_anti₀ hk_pos (Nat.cast_le.mpr hk.2.le)
        calc
          (1 / 2 : ℝ) = ((2 ^ n : ℕ) : ℝ) * ((2 ^ (n + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
            have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
            field_simp [h2n]
          _ = ∑ _ ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), ((2 ^ (n + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel,
              nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (k : ℝ)⁻¹ :=
            Finset.sum_le_sum h_term_le
      rw [h_eq, Finset.sum_union h_disj, Nat.cast_succ]
      linarith
  have h_harm : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (k : ℝ)⁻¹) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * max B 0)
    refine eventually_atTop.mpr ⟨2 ^ n, fun M hM ↦ ?_⟩
    have h_sub : Finset.range (2 ^ n) ⊆ Finset.range M := Finset.range_mono hM
    calc
      B ≤ max B 0 := le_max_left B 0
      _ ≤ (n : ℝ) * (1 / 2) := by linarith
      _ ≤ ∑ k ∈ Finset.range (2 ^ n), (k : ℝ)⁻¹ := h_dyadic n
      _ ≤ ∑ k ∈ Finset.range M, (k : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub
          (fun k _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k))
  rw [tendsto_atTop] at h_harm
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h_harm (∑ k ∈ Finset.range K, (k : ℝ)⁻¹ +
    ((∫ ω, (Y ω : ℝ) ∂P) / ((1 / 2) * C) + 1)))
  let M : ℕ := max M₀ (K + 1)
  have h_M0 := hM₀ M (le_max_left M₀ (K + 1))
  have h_range_split : ∑ k ∈ Finset.range M, (k : ℝ)⁻¹ =
      ∑ k ∈ Finset.range K, (k : ℝ)⁻¹ + ∑ k ∈ Finset.Icc K (M - 1), (k : ℝ)⁻¹ := by
    have h_disj : Disjoint (Finset.range K) (Finset.Icc K (M - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      omega
    have h_eq : Finset.range M = Finset.range K ∪ Finset.Icc K (M - 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      have hKM : K + 1 ≤ M := le_max_right M₀ (K + 1)
      omega
    rw [h_eq, Finset.sum_union h_disj]
  have h_tail_sum_gt : (∫ ω, (Y ω : ℝ) ∂P) / ((1 / 2) * C) + 1 ≤
      ∑ k ∈ Finset.Icc K (M - 1), (k : ℝ)⁻¹ := by
    linarith [h_M0, h_range_split]
  have h_icc_sub : Finset.Icc K (M - 1) ⊆ Finset.Icc 1 (M - 1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    have hK1 : 1 ≤ K := le_max_right K₀ 1
    omega
  have h_contra : (∫ ω, (Y ω : ℝ) ∂P) + (1 / 2) * C ≤ ∫ ω, (Y ω : ℝ) ∂P := by
    calc
      (∫ ω, (Y ω : ℝ) ∂P) + (1 / 2) * C
        = ((1 / 2) * C) * ((∫ ω, (Y ω : ℝ) ∂P) / ((1 / 2) * C) + 1) := by
          field_simp [(mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hC).ne']
      _ ≤ ((1 / 2) * C) * ∑ k ∈ Finset.Icc K (M - 1), (k : ℝ)⁻¹ := by
          gcongr
      _ = ∑ k ∈ Finset.Icc K (M - 1), (1 / 2) * C * (k : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc K (M - 1), P.real {ω | k ≤ Y ω} :=
          Finset.sum_le_sum fun k hk ↦ h_tail_ge k (Finset.mem_Icc.mp hk).1
      _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1), P.real {ω | k ≤ Y ω} :=
          Finset.sum_le_sum_of_subset_of_nonneg h_icc_sub (fun _ _ _ ↦ measureReal_nonneg)
      _ ≤ ∫ ω, (Y ω : ℝ) ∂P := h_sum_le (M - 1)
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hC]

end CitationDistribution

section ImpactFactorCompoundPoissonSibuya

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probability generating function of the Sibuya distribution
`ProbabilityTheory.genSibuyaMeasure 1 p` (`0 < p < 1`): `G_C(z) = 1 - (1 - z)^p` for
`z ∈ [-1, 1]`. -/
theorem sibuya_pgf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {C : Ω → ℕ} {P : Measure Ω}
    (hC : HasLaw C (ProbabilityTheory.genSibuyaMeasure 1 p) P) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) :
    TauCeti.Probability.pgf C P z = 1 - (1 - z) ^ p := by
  have habs : |z| ≤ 1 := abs_le.mpr hz
  have hlo : ((1 : ℕ) : ℝ) - 1 < p := by simpa using hp0
  have hhi : p ≤ ((1 : ℕ) : ℝ) := by simpa using hp1.le
  rw [TauCeti.Probability.HasLaw.pgf_eq hC z,
    ProbabilityTheory.pgf_id_genSibuyaMeasure_eq le_rfl hp0 hhi habs]
  have h := ProbabilityTheory.pow_mul_tsum_genSibuyaPMF_real le_rfl hlo hhi habs
  simp only [Nat.sub_self, pow_zero, one_mul, ProbabilityTheory.genSibuyaTruncPoly_one_left,
    inv_one] at h
  exact h

/-- Probability generating function of the Poisson distribution
`ProbabilityTheory.poissonMeasure r`: `G_N(s) = exp(-r * (1 - s))` for all `s : ℝ`. -/
theorem poisson_pgf (r : ℝ≥0) {N : Ω → ℕ} {P : Measure Ω}
    (hN : HasLaw N (ProbabilityTheory.poissonMeasure r) P) (s : ℝ) :
    TauCeti.Probability.pgf N P s = Real.exp (-(r : ℝ) * (1 - s)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hN s, TauCeti.Probability.pgf_poissonMeasure]
  congr 1
  ring

/-- Probability generating function of the compound Poisson–Sibuya total citation count
`S(ω) = ∑_{j < N(ω)} C_j(ω)` (`main.tex:220-221`):
`G_S(z) = exp(-r * (1 - z)^p)` for `z ∈ [-1, 1]`. -/
theorem poissonSibuya_pgf {r : ℝ≥0} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : Ω → ℕ}
    {C : ℕ → Ω → ℕ} {ν_C : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN_meas : Measurable N) (hN : HasLaw N (ProbabilityTheory.poissonMeasure r) P)
    (hC : IsIIDSample C ν_C P)
    (hC0 : HasLaw (C 0) (ProbabilityTheory.genSibuyaMeasure 1 p) P)
    (hindep : IndepFun N (fun ω j ↦ C j ω) P) {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    TauCeti.Probability.pgf (fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω) P z =
      Real.exp (-(r : ℝ) * (1 - z) ^ p) := by
  have habs : |z| ≤ 1 := abs_le.mpr hz
  rw [pgf_compound_sum hN_meas hC hindep habs, sibuya_pgf hp0 hp1 hC0 hz, poisson_pgf r hN]
  congr 1
  ring

/-- The compound Poisson–Sibuya citation count `S(ω) = ∑_{j < N(ω)} C_j(ω)` has infinite mean
(`¬ Integrable (fun ω ↦ (S ω : ℝ)) P`, `main.tex:221-222`). -/
theorem poissonSibuya_not_integrable {r : ℝ≥0} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : Ω → ℕ} {C : ℕ → Ω → ℕ} {ν_C : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN_meas : Measurable N) (hN : HasLaw N (ProbabilityTheory.poissonMeasure r) P)
    (hC : IsIIDSample C ν_C P)
    (hC0 : HasLaw (C 0) (ProbabilityTheory.genSibuyaMeasure 1 p) P)
    (hindep : IndepFun N (fun ω j ↦ C j ω) P) :
    ¬ Integrable (fun ω ↦ ((∑ j ∈ Finset.range (N ω), C j ω : ℕ) : ℝ)) P := by
  intro hInt
  have hlam : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  let S : Ω → ℕ := fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω
  have hS_meas : Measurable S :=
    measurable_eval_nat (fun k ↦ Finset.measurable_sum _ fun j _ ↦ hC.measurable j) hN_meas
  have h_bound : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - Real.exp (-(r : ℝ) * (1 - z) ^ p)) / (1 - z) ≤ ∫ ω, (S ω : ℝ) ∂P := by
    intro z hz
    have hz_icc : z ∈ Set.Icc (-1) 1 := ⟨by linarith [hz.1], hz.2.le⟩
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    rw [← poissonSibuya_pgf hp0 hp1 hN_meas hN hC hC0 hindep hz_icc, TauCeti.Probability.pgf_def]
    have h_int_pow : Integrable (fun ω ↦ z ^ S ω) P := by
      refine Integrable.of_bound (hS_meas.const_pow z).aestronglyMeasurable 1 ?_
      exact ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz_icc)
    have h_num : 1 - ∫ ω, z ^ S ω ∂P = ∫ ω, (1 - z ^ S ω) ∂P := by
      rw [integral_sub (integrable_const (1 : ℝ)) h_int_pow]
      simp
    rw [h_num, ← integral_div]
    refine integral_mono ((integrable_const (1 : ℝ)).sub h_int_pow |>.div_const _) hInt fun ω ↦ ?_
    have hgeom : (1 - z ^ S ω) / (1 - z) = ∑ k ∈ Finset.range (S ω), z ^ k := by
      rw [div_eq_iff h1z.ne', mul_comm, ← geom_sum_mul_neg]
      ring
    rw [hgeom]
    calc
      ∑ k ∈ Finset.range (S ω), z ^ k ≤ ∑ _ ∈ Finset.range (S ω), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hz.1.le hz.2.le
      _ = (S ω : ℝ) := by simp
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by
    dsimp only [t]
    positivity
  have ht_lt_one : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp only [t]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hbase
  have h_lower : ∀ n : ℕ,
      (r : ℝ) * (t n) ^ (p - 1) / (1 + (r : ℝ) * (t n) ^ p) ≤
        (1 - Real.exp (-(r : ℝ) * (t n) ^ p)) / (t n) := by
    intro n
    set u : ℝ := (r : ℝ) * (t n) ^ p
    have hu : 0 < u := mul_pos hlam (Real.rpow_pos_of_pos (ht_pos n) p)
    have hexp : u / (1 + u) ≤ 1 - Real.exp (-u) := by
      have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      rw [Real.exp_neg]
      have h2 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp [(by linarith : 1 + u ≠ 0)]
        ring
      linarith
    have hrpow_split : (t n) ^ (p - 1) = (t n) ^ p / t n := by
      rw [Real.rpow_sub (ht_pos n), Real.rpow_one]
    calc
      (r : ℝ) * (t n) ^ (p - 1) / (1 + u)
        = (u / (1 + u)) / t n := by
          dsimp only [u]
          rw [hrpow_split]
          field_simp [(ht_pos n).ne', (by linarith : 1 + (r : ℝ) * (t n) ^ p ≠ 0)]
      _ ≤ (1 - Real.exp (-u)) / t n :=
          div_le_div_of_nonneg_right hexp (ht_pos n).le
      _ = (1 - Real.exp (-(r : ℝ) * (t n) ^ p)) / t n := by
          dsimp only [u]
          ring_nf
  have h_num_atTop : Tendsto (fun n : ℕ ↦ (r : ℝ) * (t n) ^ (p - 1)) atTop atTop := by
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (1 - p)) atTop atTop := by
      have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atTop (sub_pos.mpr hp1)).comp hbase
    refine (h_inv.const_mul_atTop hlam).congr fun n ↦ ?_
    dsimp only [t]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
  have h_den_nhds : Tendsto (fun n : ℕ ↦ 1 + (r : ℝ) * (t n) ^ p) atTop (𝓝 1) := by
    have hp_tend : Tendsto (fun n : ℕ ↦ (t n) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
      ht_zero.rpow_const (Or.inr hp0.le)
    rw [Real.zero_rpow hp0.ne'] at hp_tend
    simpa using tendsto_const_nhds.add (hp_tend.const_mul (r : ℝ))
  have h_div_atTop : Tendsto (fun n : ℕ ↦ (r : ℝ) * (t n) ^ (p - 1) / (1 + (r : ℝ) * (t n) ^ p))
      atTop atTop := by
    rw [tendsto_atTop] at h_num_atTop ⊢
    intro B
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (h_num_atTop (2 * max B 0))
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp h_den_nhds 1 zero_lt_one
    refine eventually_atTop.mpr ⟨max M₁ M₂, fun n hn ↦ ?_⟩
    have hnum := hM₁ n (le_trans (le_max_left M₁ M₂) hn)
    have hdist := hM₂ n (le_trans (le_max_right M₁ M₂) hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hden_le : 1 + (r : ℝ) * (t n) ^ p ≤ 2 := by linarith [hdist.2]
    have hden_pos : 0 < 1 + (r : ℝ) * (t n) ^ p := by
      have := mul_pos hlam (Real.rpow_pos_of_pos (ht_pos n) p)
      linarith
    rw [le_div_iff₀ hden_pos]
    calc
      B * (1 + (r : ℝ) * (t n) ^ p) ≤ max B 0 * 2 :=
        mul_le_mul (le_max_left B 0) hden_le hden_pos.le (le_max_right B 0)
      _ = 2 * max B 0 := mul_comm _ _
      _ ≤ (r : ℝ) * (t n) ^ (p - 1) := hnum
  rw [tendsto_atTop] at h_div_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_div_atTop ((∫ ω, (S ω : ℝ) ∂P) + 1))
  have h_n := hN₀ N₀ le_rfl
  have h_ub := h_bound (1 - t N₀) ⟨by linarith [ht_lt_one N₀], by linarith [ht_pos N₀]⟩
  have h_sub : 1 - (1 - t N₀) = t N₀ := by ring
  rw [h_sub] at h_ub
  linarith [h_lower N₀]

/-- Breakdown of the strong law of large numbers for the empirical journal impact factor
`(∑_{k < n} S_k) / n` (`main.tex:221-222`): for any i.i.d. sequence `(S_k)` with the compound
Poisson–Sibuya law, `(∑_{k < n} S_k) / n → +∞` almost surely as `n → ∞`. -/
theorem poissonSibuya_sampleMean_tendsto_atTop {r : ℝ≥0} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {N : Ω → ℕ} {C : ℕ → Ω → ℕ} {ν_C : Measure ℕ} {S : ℕ → Ω → ℕ}
    {ν_S : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN_meas : Measurable N) (hN : HasLaw N (ProbabilityTheory.poissonMeasure r) P)
    (hC : IsIIDSample C ν_C P)
    (hC0 : HasLaw (C 0) (ProbabilityTheory.genSibuyaMeasure 1 p) P)
    (hindep : IndepFun N (fun ω j ↦ C j ω) P)
    (hS : IsIIDSample S ν_S P)
    (hS0 : IdentDistrib (S 0) (fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k ω : ℝ)) / (n : ℝ)) atTop atTop := by
  have hnat_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have hS0_not_int : ¬ Integrable (fun ω ↦ (S 0 ω : ℝ)) P := by
    intro hInt
    have hInt' : Integrable (fun ω ↦ ((∑ j ∈ Finset.range (N ω), C j ω : ℕ) : ℝ)) P :=
      (hS0.comp hnat_meas).integrable_iff.mp hInt
    exact poissonSibuya_not_integrable hr hp0 hp1 hN_meas hN hC hC0 hindep hInt'
  let trunc : ℕ → ℕ → ℝ := fun M x ↦ ((min x M : ℕ) : ℝ)
  have htrunc_meas : ∀ M : ℕ, Measurable (trunc M) := fun _ ↦ measurable_from_nat
  have htrunc_int : ∀ M : ℕ, Integrable (fun ω ↦ trunc M (S 0 ω)) P := by
    intro M
    refine Integrable.of_bound ((htrunc_meas M).comp (hS.measurable 0)).aestronglyMeasurable
      (M : ℝ) ?_
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only [trunc]
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_right _ _)
  have h_slln_all : ∀ᵐ ω ∂P, ∀ M : ℕ,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, trunc M (S k ω)) / (n : ℝ))
        atTop (𝓝 (∫ ω', trunc M (S 0 ω') ∂P)) := by
    rw [ae_all_iff]
    intro M
    have hYM := hS.comp_measurable (htrunc_meas M)
    exact strong_law_ae_real (fun k ω ↦ trunc M (S k ω)) (htrunc_int M)
      (fun _ _ hij ↦ hYM.iIndepFun.indepFun hij) (fun k ↦ hYM.identDistrib k 0)
  have h_mu_atTop : Tendsto (fun M : ℕ ↦ ∫ ω', trunc M (S 0 ω') ∂P) atTop atTop := by
    have h_mono : Monotone (fun M : ℕ ↦ ∫ ω', trunc M (S 0 ω') ∂P) := by
      intro M₁ M₂ hM
      refine integral_mono (htrunc_int M₁) (htrunc_int M₂) fun ω' ↦ ?_
      dsimp only [trunc]
      exact Nat.cast_le.mpr (min_le_min_left _ hM)
    rw [tendsto_atTop]
    intro B
    by_cases h_ex : ∃ M₀ : ℕ, B ≤ ∫ ω', trunc M₀ (S 0 ω') ∂P
    · obtain ⟨M₀, hM₀⟩ := h_ex
      exact eventually_atTop.mpr ⟨M₀, fun M hM ↦ hM₀.trans (h_mono hM)⟩
    · push Not at h_ex
      exfalso
      have h_lint : ∫⁻ ω', ENNReal.ofReal (S 0 ω' : ℝ) ∂P < ⊤ := by
        have h_sup : (fun ω' ↦ ENNReal.ofReal (S 0 ω' : ℝ)) =
            fun ω' ↦ ⨆ M : ℕ, ENNReal.ofReal (trunc M (S 0 ω')) := by
          ext ω'
          refine le_antisymm ?_ (iSup_le fun M ↦ ?_)
          · exact le_iSup_of_le (S 0 ω') (by simp [trunc])
          · dsimp only [trunc]
            exact ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (min_le_left _ _))
        have h_meas_seq : ∀ M : ℕ, Measurable (fun ω' ↦ ENNReal.ofReal (trunc M (S 0 ω'))) :=
          fun M ↦ ((htrunc_meas M).comp (hS.measurable 0)).ennreal_ofReal
        rw [h_sup, lintegral_iSup h_meas_seq
          (fun M₁ M₂ hM ω' ↦ ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (min_le_min_left _ hM)))]
        refine lt_of_le_of_lt (iSup_le fun M ↦ ?_) (ENNReal.ofReal_lt_top (r := max B 0))
        rw [← ofReal_integral_eq_lintegral_ofReal (htrunc_int M)
          (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((h_ex M).le.trans (le_max_left B 0))
      exact hS0_not_int ⟨(hnat_meas.comp (hS.measurable 0)).aestronglyMeasurable,
        by simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using h_lint⟩
  refine h_slln_all.mono fun ω hω ↦ ?_
  rw [tendsto_atTop] at h_mu_atTop ⊢
  intro B
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h_mu_atTop (B + 1))
  have hM1 := hM M le_rfl
  have h_lim := Metric.tendsto_atTop.mp (hω M) (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := h_lim
  refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hdist := hN₀ n hn
  rw [Real.dist_eq, abs_lt] at hdist
  have h_le_avg : (∑ k ∈ Finset.range n, trunc M (S k ω)) / (n : ℝ) ≤
      (∑ k ∈ Finset.range n, (S k ω : ℝ)) / (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (min_le_left _ _)
  linarith [hdist.1]

end ImpactFactorCompoundPoissonSibuya

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witnesses for Sections 2 and 3:
1. A non-degenerate `IsPositiveIIDSeq` `(X_j)` taking two distinct positive values (`1/2` and `4`)
   with strictly positive logarithmic drift `𝔼[log X_0] > 0`.
2. A non-degenerate 1-shifted geometric random horizon `shiftedGeometricMeasure (1/2)`.
3. A non-degenerate Chebyshev stopping horizon `HasChebyshevPGF 2` (`N = 2 * G` for
   `G ~ shiftedGeometricMeasure (1/2)`).
4. A non-degenerate Yule–Simon/Waring citation count `IsCitationCountRV 1 1` with infinite mean.
5. A non-degenerate Sibuya citation count `ProbabilityTheory.genSibuyaMeasure 1 (1/2)`.
6. A non-degenerate Poisson submission count `ProbabilityTheory.poissonMeasure 1`. -/
theorem exists_nondegenerate_capital_and_citation_models :
    (∃ (Ω_X : Type) (_ : MeasurableSpace Ω_X) (P_X : Measure Ω_X) (_ : IsProbabilityMeasure P_X)
        (X : ℕ → Ω_X → ℝ) (ν_X : Measure ℝ),
      IsPositiveIIDSeq X ν_X P_X ∧ (∃ ω₁ ω₂, X 0 ω₁ ≠ X 0 ω₂) ∧
        0 < ∫ ω, Real.log (X 0 ω) ∂P_X) ∧
    (∃ (Ω_g : Type) (_ : MeasurableSpace Ω_g) (P_g : Measure Ω_g) (_ : IsProbabilityMeasure P_g)
        (p : unitInterval) (ν_g : Ω_g → ℕ),
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ HasLaw ν_g (shiftedGeometricMeasure p) P_g ∧
        (∃ ω₁ ω₂, ν_g ω₁ ≠ ν_g ω₂)) ∧
    (∃ (Ω_ch : Type) (_ : MeasurableSpace Ω_ch) (P_ch : Measure Ω_ch)
        (_ : IsProbabilityMeasure P_ch) (n : ℕ) (N_ch : Ω_ch → ℕ),
      2 ≤ n ∧ HasChebyshevPGF n N_ch P_ch ∧ (∃ ω₁ ω₂, N_ch ω₁ ≠ N_ch ω₂)) ∧
    (∃ (Ω_Y : Type) (_ : MeasurableSpace Ω_Y) (P_Y : Measure Ω_Y) (_ : IsProbabilityMeasure P_Y)
        (a b : ℝ) (Y : Ω_Y → ℕ),
      IsCitationCountRV a b Y P_Y ∧ 1 ≤ a ∧ (∃ ω₁ ω₂, Y ω₁ ≠ Y ω₂)) ∧
    (∃ (Ω_C : Type) (_ : MeasurableSpace Ω_C) (P_C : Measure Ω_C) (_ : IsProbabilityMeasure P_C)
        (p : ℝ) (C : Ω_C → ℕ),
      0 < p ∧ p < 1 ∧ HasLaw C (ProbabilityTheory.genSibuyaMeasure 1 p) P_C ∧
        (∃ ω₁ ω₂, C ω₁ ≠ C ω₂)) ∧
    (∃ (Ω_N : Type) (_ : MeasurableSpace Ω_N) (P_N : Measure Ω_N) (_ : IsProbabilityMeasure P_N)
        (r : ℝ≥0) (N : Ω_N → ℕ),
      0 < r ∧ HasLaw N (ProbabilityTheory.poissonMeasure r) P_N ∧
        (∃ ω₁ ω₂, N ω₁ ≠ N ω₂)) := by
  let p_half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Non-degenerate positive i.i.d. sequence on `ℕ → ℝ` with Rademacher base measure
    let μ₀ : Measure ℝ := TauCeti.Probability.rademacherMeasure
    have hμ₀ : IsProbabilityMeasure μ₀ := by
      dsimp only [μ₀]
      infer_instance
    let P_X : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ μ₀)
    let val : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 / 2 else 4
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ val (ω j)
    have hval_meas : Measurable val :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hbase : IsIIDSample (fun j (ω : ℕ → ℝ) ↦ ω j) μ₀ P_X := isIIDSample_eval_rademacherMeasure
    have hprob_X : IsProbabilityMeasure P_X := hbase.isProbabilityMeasure_left
    refine ⟨ℕ → ℝ, inferInstance, P_X, hprob_X, X, μ₀.map val, ?_, ?_, ?_⟩
    · refine ⟨hbase.comp_measurable hval_meas, ?_, ?_⟩
      · intro j ω
        dsimp only [X, val]
        split_ifs <;> norm_num
      · refine Integrable.of_bound
          ((hval_meas.comp (measurable_pi_apply 0)).log).aestronglyMeasurable
          (max |Real.log 4| |Real.log (1 / 2)|) ?_
        refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_eq_abs]
        dsimp only [X, val]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
    · refine ⟨fun _ ↦ 1, fun _ ↦ -1, ?_⟩
      dsimp only [X, val]
      norm_num
    · have hint_eq : ∫ ω, Real.log (X 0 ω) ∂P_X = ∫ x, Real.log (val x) ∂μ₀ := by
        change ∫ ω, (Real.log ∘ val) ((fun ω' : ℕ → ℝ ↦ ω' 0) ω) ∂P_X = ∫ x, Real.log (val x) ∂μ₀
        rw [← integral_map (measurable_pi_apply 0).aemeasurable
          (Real.measurable_log.comp hval_meas).aestronglyMeasurable, hbase.map_eq 0]
        rfl
      rw [hint_eq]
      have h_split : (Set.univ : Set ℝ) = ({(1 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ)ᶜ :=
        (Set.union_compl_self _).symm
      have hint_rad : Integrable (fun x ↦ Real.log (val x)) μ₀ := by
        refine Integrable.of_bound (Real.measurable_log.comp hval_meas).aestronglyMeasurable
          (max |Real.log 4| |Real.log (1 / 2)|) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp only [val]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
      have h_sing_ae : ∀ᵐ x ∂μ₀, x ∈ ({(1 : ℝ)} : Set ℝ) →
          Real.log (val x) = Real.log (val 1) :=
        ae_of_all _ fun x hx ↦ by
          simp only [Set.mem_singleton_iff] at hx
          rw [hx]
      rw [← setIntegral_univ, h_split,
        setIntegral_union disjoint_compl_right
          (measurableSet_singleton 1).compl hint_rad.integrableOn hint_rad.integrableOn,
        setIntegral_congr_ae (measurableSet_singleton 1) h_sing_ae, setIntegral_const]
      have h_compl_ae : ∀ᵐ x ∂μ₀, x ∈ ({(1 : ℝ)} : Set ℝ)ᶜ →
          Real.log (val x) = Real.log (1 / 2) := by
        dsimp only [μ₀]
        have h_diff_null :
            TauCeti.Probability.rademacherMeasure (({(1 : ℝ)} : Set ℝ)ᶜ \ {(-1 : ℝ)}) = 0 := by
          have hsub : ({(-1 : ℝ)} : Set ℝ) ⊆ ({(1 : ℝ)} : Set ℝ)ᶜ := by
            intro x hx
            simp only [Set.mem_singleton_iff] at hx
            rw [hx]
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            norm_num
          have hmeas_diff := measure_sdiff hsub (measurableSet_singleton (-1)).nullMeasurableSet
            (measure_ne_top TauCeti.Probability.rademacherMeasure _)
          rw [hmeas_diff, rademacherMeasure_compl_singleton_one,
            rademacherMeasure_singleton_neg_one, tsub_self]
        filter_upwards [compl_mem_ae_iff.mpr h_diff_null] with x hx hx1
        have hx_neg1 : x = -1 := by
          by_contra hne
          exact hx ⟨hx1, hne⟩
        simp [val, hx_neg1]
      rw [setIntegral_congr_ae (measurableSet_singleton 1).compl h_compl_ae, setIntegral_const]
      dsimp only [μ₀]
      rw [Measure.real, rademacherMeasure_singleton_one, rademacherMeasure_real_compl_singleton_one]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, val,
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]
        norm_num
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hlog4, hloghalf]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
  · -- 2. Non-degenerate 1-shifted geometric horizon (`p = 1/2`)
    refine ⟨ℕ, inferInstance, shiftedGeometricMeasure p_half, inferInstance, p_half, id,
      by norm_num [p_half], by norm_num [p_half],
      HasLaw.id, ⟨1, 2, by decide⟩⟩
  · -- 3. Non-degenerate Chebyshev stopping horizon (`n = 2`, `N = 2 * G` for `G ~ Geom₁(1/2)`)
    let P_ch : Measure ℕ := shiftedGeometricMeasure p_half
    have hprob_ch : IsProbabilityMeasure P_ch := inferInstance
    refine ⟨ℕ, inferInstance, P_ch, hprob_ch, 2, fun k ↦ 2 * k, le_rfl, ?_, ⟨1, 2, by decide⟩⟩
    rw [hasChebyshevPGF_iff]
    intro s hs
    have hlaw : HasLaw (id : ℕ → ℕ) (shiftedGeometricMeasure p_half) P_ch := HasLaw.id
    have habs : |Real.exp (-2 * s)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hpgf_id :=
      HasLaw.shiftedGeometric_pgf (by norm_num [p_half]) (by norm_num [p_half]) hlaw habs
    have hpgf_eq : TauCeti.Probability.pgf (fun k : ℕ ↦ 2 * k) P_ch (Real.exp (-s)) =
        TauCeti.Probability.pgf (id : ℕ → ℕ) P_ch (Real.exp (-2 * s)) := by
      rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
      congr 1 with k
      simp only [id_eq]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpgf_eq, hpgf_id]
    have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval (Real.exp s) =
        2 * (Real.exp s) ^ 2 - 1 := by
      rw [Polynomial.Chebyshev.T_two]
      simp
    simp only [Nat.cast_ofNat]
    rw [hT2]
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    have h2exp : 2 * (Real.exp s) ^ 2 - 1 ≠ 0 := by
      have : 1 ≤ (Real.exp s) ^ 2 := one_le_pow₀ (Real.one_le_exp hs)
      linarith
    have hexp_neg2 : Real.exp (-2 * s) = ((Real.exp s) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) * s = -((2 : ℕ) * s) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
    rw [hexp_neg2]
    dsimp only [p_half]
    have h2exp' : -1 + (Real.exp s) ^ 2 * 2 ≠ 0 := by intro h0; apply h2exp; linear_combination h0
    field_simp [pow_ne_zero 2 hexp_pos.ne', h2exp, h2exp']
    norm_num
    exact h2exp
  · -- 4. Non-degenerate Yule–Simon/Waring citation count (`a = 1`, `b = 1`)
    let r_Y : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / ((k : ℝ) * ((k : ℝ) + 1))
    let f_Y : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (r_Y k)
    have hr_Y_nonneg : ∀ k : ℕ, 0 ≤ r_Y k := fun k ↦ by
      dsimp only [r_Y]
      split_ifs <;> positivity
    have hr_Y_sum : HasSum r_Y 1 := by
      have h1 : HasSum (fun m : ℕ ↦ r_Y (m + 1)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ hr_Y_nonneg (m + 1))]
        have h_part : ∀ N : ℕ, ∑ m ∈ Finset.range N, r_Y (m + 1) = 1 - 1 / ((N : ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [r_Y, ite_eq_right (Nat.succ_ne_zero N), Nat.cast_succ]
            have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
            field_simp [h1, h2]
            ring
        have h_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h_lim
        exact h_lim.congr fun N ↦ (h_part N).symm
      refine (hasSum_nat_add_iff' 1).mp ?_
      simpa [Finset.sum_range_one, r_Y] using h1
    have hf_Y : HasSum f_Y 1 := by
      have h1 : (∑' k : ℕ, f_Y k) = 1 := by
        dsimp only [f_Y]
        rw [← ENNReal.ofReal_tsum_of_nonneg hr_Y_nonneg hr_Y_sum.summable, hr_Y_sum.tsum_eq,
          ENNReal.ofReal_one]
      rw [← h1]
      exact CompleteLattice.summable.hasSum
    have hprob_Y : IsProbabilityMeasure (Measure.sum (fun k : ℕ ↦ f_Y k • Measure.dirac k)) := by
      refine ⟨?_⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      exact hf_Y.tsum_eq
    refine ⟨ℕ, inferInstance, Measure.sum (fun k : ℕ ↦ f_Y k • Measure.dirac k), hprob_Y,
      1, 1, id, ⟨by norm_num, by norm_num, by norm_num, measurable_id, ?_, ?_⟩, le_rfl,
      ⟨1, 2, by decide⟩⟩
    · have hset : ({ω : ℕ | id ω = 0} : Set ℕ) = {0} := by ext; simp
      rw [hset, Measure.real, Measure.sum_apply _ (measurableSet_singleton 0),
        tsum_eq_single 0 (fun j hj ↦ by simp [Measure.dirac_apply', hj])]
      simp [f_Y, r_Y]
    · intro n hn
      have hset : ({ω : ℕ | id ω = n} : Set ℕ) = {n} := by ext; simp
      rw [hset, Measure.real, Measure.sum_apply _ (measurableSet_singleton n),
        tsum_eq_single n (fun j hj ↦ by simp [Measure.dirac_apply', hj])]
      simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton n),
        Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul,
        mul_one, f_Y]
      rw [ENNReal.toReal_ofReal (hr_Y_nonneg n)]
      simp only [r_Y, ite_eq_right (by omega : n ≠ 0)]
      rw [citationStopProb_def, prod_one_sub_citationStopProb_eq_pochhammer (by norm_num)
        (by norm_num) (by norm_num)]
      have hc1 : ((1 : ℝ) + 1 - 1) / 1 = 1 := by norm_num
      have hc2 : ((1 : ℝ) + 1) / 1 = 2 := by norm_num
      rw [hc1, hc2, ascPochhammer_eval_one]
      have hfac2 : (ascPochhammer ℝ (n - 1)).eval (2 : ℝ) = (n.factorial : ℝ) := by
        have h := factorial_mul_ascPochhammer ℝ 1 (n - 1)
        have h1 : (1 : ℝ) + 1 = 2 := by norm_num
        have h2 : 1 + (n - 1) = n := Nat.add_sub_of_le hn
        rw [Nat.factorial_one, Nat.cast_one, one_mul, h1, h2] at h
        exact h
      rw [hfac2]
      have hfac_rel : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
        simp [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac_rel]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : 1 * (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac0 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hn0, hn1, hfac0]
  · -- 5. Non-degenerate Sibuya citation count (`p = 1/2`)
    let P_C : Measure ℕ := ProbabilityTheory.genSibuyaMeasure 1 (1 / 2)
    have hprob_C : IsProbabilityMeasure P_C :=
      ProbabilityTheory.isProbabilityMeasure_genSibuyaMeasure le_rfl (by norm_num) (by norm_num)
    refine ⟨ℕ, inferInstance, P_C, hprob_C, 1 / 2, id, by norm_num, by norm_num,
      HasLaw.id, ⟨1, 2, by decide⟩⟩
  · -- 6. Non-degenerate Poisson submission count (`r = 1`)
    let P_N : Measure ℕ := ProbabilityTheory.poissonMeasure 1
    refine ⟨ℕ, inferInstance, P_N, inferInstance, 1, id, zero_lt_one,
      HasLaw.id, ⟨0, 1, by decide⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_09393

end
