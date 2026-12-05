module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Adrián Llinares, Dragan
   Vukotić, "Korenblum's principle for Bergman spaces with radial weights", arXiv:2307.14699,
   https://arxiv.org/abs/2307.14699, DOI: https://doi.org/10.1007/s40315-024-00543-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Universal-Covering Annulus Oscillation Bound and Schuster Truncation Analysis

This module formalizes two aspects of the holomorphic oscillation bound on the concentric
annulus `Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c` (`0 < c < 1`):

1. **Schuster's truncated product and counterexample**: defines
   `Papers.arxiv_2307_14699.schusterF` and `Papers.arxiv_2307_14699.schusterH`, establishes
   their radial limits as `c → 0⁺`, shows that `schusterF 1 c > 1` for every `c ∈ (0, 1)` (hence
   `schusterF ρ c > 1` for `ρ < 1` near `1`), and exhibits an explicit counterexample
   (`ρ = 999 / 1000`, `c = 1 / 5`, `ω = id`) where `1 < schusterF ρ c` (`1 - schusterF ρ c ^ 2 < 0`,
   making `H(ρ, c)` non-real) while the oscillation quotient is strictly positive.
2. **Globally valid universal-covering annulus bound**: defines
   `Papers.arxiv_2307_14699.annulusUnivBound`, establishes its positivity, continuity on `(c, 1)`,
   and limit `π / (2 * log ρ⁻¹)` as `c → 0⁺`, and proves the Schwarz--Pick universal-covering
   bound `Papers.arxiv_2307_14699.annulus_oscillation_le_annulusUnivBound` for every holomorphic
   map from `Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c` into `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Papers.arxiv_2307_14699.schusterF`, `Papers.arxiv_2307_14699.schusterF_def`: truncated
  product formula.
* `Papers.arxiv_2307_14699.schusterH`, `Papers.arxiv_2307_14699.schusterH_def`: auxiliary
  quotient `F / √(1 - F²)`.
* `Papers.arxiv_2307_14699.tendsto_schusterF_zero`,
  `Papers.arxiv_2307_14699.tendsto_schusterH_zero`: limits as `c → 0⁺`.
* `Papers.arxiv_2307_14699.one_lt_schusterF_counterexample`,
  `Papers.arxiv_2307_14699.one_lt_schusterF_at_one`,
  `Papers.arxiv_2307_14699.exists_lt_one_lt_schusterF`,
  `Papers.arxiv_2307_14699.schusterH_counterexample_id`: values where `schusterF ρ c > 1` and
  the resulting failure of the bound for `id`.
* `Papers.arxiv_2307_14699.annulusUnivBound`,
  `Papers.arxiv_2307_14699.annulusUnivBound_def`: universal-covering bound on concentric annuli.
* `Papers.arxiv_2307_14699.annulusUnivBound_pos`,
  `Papers.arxiv_2307_14699.continuousOn_annulusUnivBound`,
  `Papers.arxiv_2307_14699.tendsto_annulusUnivBound_zero`: positivity, continuity, and
  `c → 0⁺` limit.
* `Papers.arxiv_2307_14699.annulus_oscillation_le_annulusUnivBound`: globally valid oscillation
  estimate for holomorphic maps from the annulus into the open unit disc.

## Source correspondence

In `main.tex` (`arXiv:2307.14699`, ,
lines 292–303):
* Lines 294, 298: `Papers.arxiv_2307_14699.schusterF`, `Papers.arxiv_2307_14699.schusterH`.
* Line 302: `Papers.arxiv_2307_14699.tendsto_schusterH_zero` (with
  `Papers.arxiv_2307_14699.tendsto_schusterF_zero`).
* Repaired global bound for line 298: `Papers.arxiv_2307_14699.annulusUnivBound`,
  `Papers.arxiv_2307_14699.annulus_oscillation_le_annulusUnivBound`, and its properties
  `Papers.arxiv_2307_14699.annulusUnivBound_pos`,
  `Papers.arxiv_2307_14699.continuousOn_annulusUnivBound`,
  `Papers.arxiv_2307_14699.tendsto_annulusUnivBound_zero`.

## Formalization Notes

In `main.tex` lines 292–299, the proof of the $p \ge 1$
domination theorem cites a truncated 5-factor product `F(ρ, c)` with
prefactor `(1 - c ^ 12) / (1 - c ^ 10)` and asserts
`γ(ρ) ≤ H(ρ, c) = F(ρ, c) / √(1 - F(ρ, c) ^ 2)` for
`0 < c < 1 / 4` and `c < ρ < 1`. Although `lim_{c → 0⁺} F(ρ, c) = 2ρ / (1 + ρ²)` and
`lim_{c → 0⁺} H(ρ, c) = 2ρ / (1 - ρ²)` hold for fixed `ρ ∈ (0, 1)`, at `ρ = 1` the finite
product telescopes to `((1 - c ^ 12) / (1 - c ^ 10)) * (1 + c ^ 10) * (1 + c ^ 11) > 1` for all
`c ∈ (0, 1)`. By continuity, `F(ρ, c) > 1` on a left neighborhood of `1` inside `(c, 1)` (for
instance `F(999 / 1000, 1 / 5) > 1`), so `1 - F(ρ, c)² < 0` and `H(ρ, c)` is non-real there
(evaluating to `0` under totalized `Real.sqrt`, strictly below the oscillation quotient of `id`).
Replacing `H(ρ, c)` by `Papers.arxiv_2307_14699.annulusUnivBound ρ c` gives a bound that is
positive, continuous on `(c, 1)`, valid globally on `c < ρ < 1` for every `0 < c < 1`, and
converges to `π / (2 log ρ⁻¹)` as `c → 0⁺`.
-/

public section

namespace Papers.arxiv_2307_14699

open Filter Metric Real Set Topology
open scoped Topology

section Schuster

/-- Schuster's truncated 5-factor product `F(ρ, c)` from `main.tex` line 294. -/
noncomputable def schusterF (ρ c : ℝ) : ℝ :=
  (2 * c / ρ) * (1 + ρ ^ 2 / c) * ((1 - c ^ 12) / (1 - c ^ 10)) *
    ∏ n ∈ Finset.Icc 1 5,
      ((1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
        (1 + c ^ (2 * n)) ^ 2) /
      ((1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
        (1 + c ^ (2 * n - 1)) ^ 2)

/-- Defining formula for `Papers.arxiv_2307_14699.schusterF`. -/
lemma schusterF_def (ρ c : ℝ) :
    schusterF ρ c =
      (2 * c / ρ) * (1 + ρ ^ 2 / c) * ((1 - c ^ 12) / (1 - c ^ 10)) *
        ∏ n ∈ Finset.Icc 1 5,
          ((1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
            (1 + c ^ (2 * n)) ^ 2) /
          ((1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
            (1 + c ^ (2 * n - 1)) ^ 2) :=
  by rfl

/-- Schuster's auxiliary bound `H(ρ, c) = F(ρ, c) / √(1 - F(ρ, c)²)` from `main.tex` line 298. -/
noncomputable def schusterH (ρ c : ℝ) : ℝ :=
  schusterF ρ c / Real.sqrt (1 - schusterF ρ c ^ 2)

/-- Defining formula for `Papers.arxiv_2307_14699.schusterH`. -/
lemma schusterH_def (ρ c : ℝ) :
    schusterH ρ c = schusterF ρ c / Real.sqrt (1 - schusterF ρ c ^ 2) :=
  by rfl

private lemma prod_Icc_one_five (f : ℕ → ℝ) :
    ∏ n ∈ Finset.Icc 1 5, f n = f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide),
    Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide)]
  simp [mul_assoc]

private lemma schusterTerm_tendsto_zero {ρ : ℝ} (hρ0 : 0 < ρ) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 5) :
    Tendsto (fun c : ℝ ↦
      ((1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
        (1 + c ^ (2 * n)) ^ 2) /
      ((1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
        (1 + c ^ (2 * n - 1)) ^ 2))
      (𝓝[>] 0) (𝓝 (if n = 1 then 1 / (1 + ρ ^ 2) else 1)) := by
  have hcont : ContinuousAt (fun c : ℝ ↦
      ((1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
        (1 + c ^ (2 * n)) ^ 2) /
      ((1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
        (1 + c ^ (2 * n - 1)) ^ 2)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [(add_pos zero_lt_one (sq_pos_of_pos hρ0)).ne']
    · have hn2 : 2 ≤ n := by
        have hge := (Finset.mem_Icc.mp hn).1
        omega
      have h2n2 : 2 * n - 2 ≠ 0 := by omega
      have h2n0 : 2 * n ≠ 0 := by omega
      have h2n1 : 2 * n - 1 ≠ 0 := by omega
      simp [zero_pow h2n2, zero_pow h2n0, zero_pow h2n1]
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rcases eq_or_ne n 1 with rfl | hn1
  · simpa using ht
  · have hn2 : 2 ≤ n := by
      have hge := (Finset.mem_Icc.mp hn).1
      omega
    have h2n2 : 2 * n - 2 ≠ 0 := by omega
    have h2n1 : 2 * n - 1 ≠ 0 := by omega
    have h2n0 : 2 * n ≠ 0 := by omega
    have h2np : 2 * n + 1 ≠ 0 := by omega
    simpa [hn1, zero_pow h2n2, zero_pow h2n1, zero_pow h2n0, zero_pow h2np] using ht

/-- For fixed `ρ > 0`, Schuster's truncated product `schusterF ρ c` converges to
`2 * ρ / (1 + ρ ^ 2)` as `c → 0⁺`. -/
theorem tendsto_schusterF_zero {ρ : ℝ} (hρ0 : 0 < ρ) :
    Tendsto (fun c : ℝ ↦ schusterF ρ c) (𝓝[>] 0) (𝓝 (2 * ρ / (1 + ρ ^ 2))) := by
  have hpre : Tendsto (fun c : ℝ ↦ (2 * c / ρ) * (1 + ρ ^ 2 / c)) (𝓝[>] 0) (𝓝 (2 * ρ)) := by
    have hev : (fun c : ℝ ↦ (2 * c / ρ) * (1 + ρ ^ 2 / c)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun c : ℝ ↦ 2 * c / ρ + 2 * ρ) := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hc0 : c ≠ 0 := ne_of_gt hc
      have hρne : ρ ≠ 0 := hρ0.ne'
      field_simp
    refine Tendsto.congr' hev.symm ?_
    have hcont : ContinuousAt (fun c : ℝ ↦ 2 * c / ρ + 2 * ρ) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hfrac : Tendsto (fun c : ℝ ↦ (1 - c ^ 12) / (1 - c ^ 10)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun c : ℝ ↦ (1 - c ^ 12) / (1 - c ^ 10)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun c : ℝ ↦ ∏ n ∈ Finset.Icc 1 5,
        ((1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
          (1 + c ^ (2 * n)) ^ 2) /
        ((1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
          (1 + c ^ (2 * n - 1)) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (1 + ρ ^ 2))) := by
    simp_rw [prod_Icc_one_five]
    have h1 := schusterTerm_tendsto_zero hρ0 (by decide : 1 ∈ Finset.Icc 1 5)
    have h2 := schusterTerm_tendsto_zero hρ0 (by decide : 2 ∈ Finset.Icc 1 5)
    have h3 := schusterTerm_tendsto_zero hρ0 (by decide : 3 ∈ Finset.Icc 1 5)
    have h4 := schusterTerm_tendsto_zero hρ0 (by decide : 4 ∈ Finset.Icc 1 5)
    have h5 := schusterTerm_tendsto_zero hρ0 (by decide : 5 ∈ Finset.Icc 1 5)
    simp only [↓reduceIte, OfNat.ofNat_ne_one] at h1 h2 h3 h4 h5
    simpa using (((h1.mul h2).mul h3).mul h4).mul h5
  have hmul := ((hpre.mul hfrac).mul hprod).congr (fun c ↦ (schusterF_def ρ c).symm)
  simpa [div_eq_mul_inv, mul_assoc] using hmul

/-- For fixed `ρ ∈ (0, 1)`, Schuster's auxiliary function `schusterH ρ c` converges to
`2 * ρ / (1 - ρ ^ 2)` as `c → 0⁺`. -/
theorem tendsto_schusterH_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun c : ℝ ↦ schusterH ρ c) (𝓝[>] 0) (𝓝 (2 * ρ / (1 - ρ ^ 2))) := by
  have hF := tendsto_schusterF_zero hρ0
  have hden_lim : 1 - (2 * ρ / (1 + ρ ^ 2)) ^ 2 = ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ^ 2 := by
    have hpos : (1 : ℝ) + ρ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hnonneg : 0 ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    have h1 : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)
    have h2 : 0 < 1 + ρ ^ 2 := by positivity
    positivity
  have hsqrt_val : Real.sqrt (1 - (2 * ρ / (1 + ρ ^ 2)) ^ 2) = (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    rw [hden_lim, Real.sqrt_sq hnonneg]
  have hden : Tendsto (fun c : ℝ ↦ Real.sqrt (1 - schusterF ρ c ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
    rw [← hsqrt_val]
    exact (tendsto_const_nhds.sub (hF.pow 2)).sqrt
  have hne : (1 - ρ ^ 2) / (1 + ρ ^ 2) ≠ 0 := by
    have h1 : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)
    have h2 : 0 < 1 + ρ ^ 2 := by positivity
    positivity
  have hquot := (hF.div hden hne).congr (fun c ↦ (schusterH_def ρ c).symm)
  have hlim : (2 * ρ / (1 + ρ ^ 2)) / ((1 - ρ ^ 2) / (1 + ρ ^ 2)) = 2 * ρ / (1 - ρ ^ 2) := by
    have h1 : 1 + ρ ^ 2 ≠ 0 := by positivity
    have h2 : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
    field_simp
  rwa [hlim] at hquot

/-- Explicit counterexample showing `schusterF (999 / 1000) (1 / 5) > 1`. -/
theorem one_lt_schusterF_counterexample : (1 : ℝ) < schusterF (999 / 1000) (1 / 5) := by
  rw [schusterF_def, prod_Icc_one_five]
  norm_num

/-- At `ρ = 1`, Schuster's truncated product exceeds `1` for every `c ∈ (0, 1)`. -/
theorem one_lt_schusterF_at_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 1 < schusterF 1 c := by
  have hprod : (∏ n ∈ Finset.Icc 1 5,
      ((1 + (1 : ℝ) ^ 2 * c ^ (2 * n - 1)) * (1 + (1 : ℝ) ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
        (1 + c ^ (2 * n)) ^ 2) /
      ((1 + (1 : ℝ) ^ 2 * c ^ (2 * n - 2)) * (1 + (1 : ℝ) ^ (-2 : ℤ) * c ^ (2 * n)) *
        (1 + c ^ (2 * n - 1)) ^ 2)) =
      ((1 + c ^ 10) * (1 + c ^ 11)) / (2 * (1 + c)) := by
    rw [prod_Icc_one_five]
    norm_num
    have hp : ∀ k : ℕ, 1 + c ^ k ≠ 0 := fun k ↦ (add_pos zero_lt_one (pow_pos hc0 k)).ne'
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    have h6 := hp 6
    have h7 := hp 7
    have h8 := hp 8
    have h9 := hp 9
    field_simp
  have hF : schusterF 1 c = ((1 - c ^ 12) / (1 - c ^ 10)) * (1 + c ^ 10) * (1 + c ^ 11) := by
    rw [schusterF_def, hprod]
    have hcne : c ≠ 0 := hc0.ne'
    have h1c : 1 + c ≠ 0 := (add_pos zero_lt_one hc0).ne'
    have hc10 : 1 - c ^ 10 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hc0.le hc1 (by norm_num))).ne'
    field_simp
    ring
  rw [hF]
  have hfrac : 1 < (1 - c ^ 12) / (1 - c ^ 10) := by
    have hden : 0 < 1 - c ^ 10 := sub_pos.mpr (pow_lt_one₀ hc0.le hc1 (by norm_num))
    rw [one_lt_div hden]
    have hpow : c ^ 12 < c ^ 10 := by
      have : c ^ 12 = c ^ 10 * c ^ 2 := by ring
      rw [this]
      exact mul_lt_of_lt_one_right (pow_pos hc0 10) (pow_lt_one₀ hc0.le hc1 two_ne_zero)
    linarith
  have h10 : 1 < 1 + c ^ 10 := lt_add_of_pos_right 1 (pow_pos hc0 10)
  have h11 : 1 < 1 + c ^ 11 := lt_add_of_pos_right 1 (pow_pos hc0 11)
  have h12 : 1 < ((1 - c ^ 12) / (1 - c ^ 10)) * (1 + c ^ 10) :=
    one_lt_mul_of_lt_of_le hfrac h10.le
  exact one_lt_mul_of_lt_of_le h12 h11.le

/-- For every `c ∈ (0, 1)`, there exists `ρ ∈ (c, 1)` where `schusterF ρ c > 1`. -/
theorem exists_lt_one_lt_schusterF {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ ρ ∈ Set.Ioo c 1, 1 < schusterF ρ c := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ schusterF ρ c) 1 := by
    refine ContinuousAt.congr ?_ (Eventually.of_forall fun ρ ↦ (schusterF_def ρ c).symm)
    have h1 : ContinuousAt (fun ρ : ℝ ↦ (2 * c / ρ) * (1 + ρ ^ 2 / c) *
        ((1 - c ^ 12) / (1 - c ^ 10))) 1 := by
      refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) continuousAt_const
      exact ContinuousAt.div continuousAt_const continuousAt_id one_ne_zero
    refine h1.mul ?_
    simp_rw [prod_Icc_one_five]
    have hterm : ∀ n ∈ Finset.Icc 1 5, ContinuousAt (fun ρ : ℝ ↦
        ((1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
          (1 + c ^ (2 * n)) ^ 2) /
        ((1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
          (1 + c ^ (2 * n - 1)) ^ 2)) 1 := by
      intro n _
      have hnum : ContinuousAt (fun ρ : ℝ ↦
          (1 + ρ ^ 2 * c ^ (2 * n - 1)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n + 1)) *
            (1 + c ^ (2 * n)) ^ 2) 1 :=
        ((continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)).mul
          (continuousAt_const.add
            ((continuousAt_id.zpow₀ (-2 : ℤ) (Or.inl one_ne_zero)).mul continuousAt_const))).mul
          continuousAt_const
      have hden : ContinuousAt (fun ρ : ℝ ↦
          (1 + ρ ^ 2 * c ^ (2 * n - 2)) * (1 + ρ ^ (-2 : ℤ) * c ^ (2 * n)) *
            (1 + c ^ (2 * n - 1)) ^ 2) 1 :=
        ((continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)).mul
          (continuousAt_const.add
            ((continuousAt_id.zpow₀ (-2 : ℤ) (Or.inl one_ne_zero)).mul continuousAt_const))).mul
          continuousAt_const
      refine hnum.div hden ?_
      have hpa : 0 < 1 + (1 : ℝ) ^ 2 * c ^ (2 * n - 2) := by positivity
      have hpb : 0 < 1 + (1 : ℝ) ^ (-2 : ℤ) * c ^ (2 * n) := by positivity
      have hpc : 0 < (1 + c ^ (2 * n - 1)) ^ 2 := by positivity
      positivity
    have hc1 := hterm 1 (by decide)
    have hc2 := hterm 2 (by decide)
    have hc3 := hterm 3 (by decide)
    have hc4 := hterm 4 (by decide)
    have hc5 := hterm 5 (by decide)
    exact (((hc1.mul hc2).mul hc3).mul hc4).mul hc5
  have hev : ∀ᶠ ρ in 𝓝 (1 : ℝ), 1 < schusterF ρ c :=
    hcont.eventually (eventually_gt_nhds (one_lt_schusterF_at_one hc0 hc1))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let ρ : ℝ := 1 - min ((1 - c) / 2) (δ / 2)
  have hmin_pos : 0 < min ((1 - c) / 2) (δ / 2) :=
    lt_min (half_pos (sub_pos.mpr hc1)) (half_pos hδ0)
  have hρc : c < ρ := by
    have hle : min ((1 - c) / 2) (δ / 2) ≤ (1 - c) / 2 := min_le_left _ _
    dsimp [ρ]
    linarith
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    linarith
  have hdist : dist ρ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ1)]
    have hle : min ((1 - c) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    dsimp [ρ]
    linarith
  exact ⟨ρ, ⟨hρc, hρ1⟩, hδ hdist⟩

/-- For `c = 1 / 5`, `ρ = 999 / 1000`, `z = -(ρ : ℂ)`, and `ζ = (ρ : ℂ)`, the identity map on
`Metric.ball 0 1 \ Metric.closedBall 0 c` satisfies all hypotheses of the oscillation estimate in
`main.tex` line 298 while `1 < schusterF ρ c` (`1 - schusterF ρ c ^ 2 < 0`, making `H(ρ, c)`
non-real) and the oscillation quotient `‖id z - id ζ‖ / (1 - ‖id z‖ ^ 2)` is strictly positive. -/
theorem schusterH_counterexample_id :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 / 4 ∧ (1 / 5 : ℝ) < 999 / 1000 ∧ (999 / 1000 : ℝ) < 1 ∧
      DifferentiableOn ℂ (id : ℂ → ℂ)
        (Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 (1 / 5 : ℝ)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 (1 / 5 : ℝ), ‖(id : ℂ → ℂ) w‖ < 1) ∧
      (-((999 / 1000 : ℝ) : ℂ)) ∈ Metric.sphere (0 : ℂ) (999 / 1000 : ℝ) ∧
      ((999 / 1000 : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) (999 / 1000 : ℝ) ∧
      ‖(id : ℂ → ℂ) (-((999 / 1000 : ℝ) : ℂ))‖ ≤ ‖(id : ℂ → ℂ) ((999 / 1000 : ℝ) : ℂ)‖ ∧
      (1 : ℝ) < schusterF (999 / 1000) (1 / 5) ∧
      1 - schusterF (999 / 1000) (1 / 5) ^ 2 < 0 ∧
      0 <
        ‖(id : ℂ → ℂ) (-((999 / 1000 : ℝ) : ℂ)) - (id : ℂ → ℂ) ((999 / 1000 : ℝ) : ℂ)‖ /
          (1 - ‖(id : ℂ → ℂ) (-((999 / 1000 : ℝ) : ℂ))‖ ^ 2) := by
  have hF : (1 : ℝ) < schusterF (999 / 1000) (1 / 5) := one_lt_schusterF_counterexample
  have hsq : 1 - schusterF (999 / 1000) (1 / 5) ^ 2 < 0 := by nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, differentiableOn_id,
    fun w hw ↦ mem_ball_zero_iff.mp hw.1, ?_, ?_, ?_, hF, hsq, ?_⟩
  · simp
  · simp
  · simp
  · simp only [id_eq, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 999 / 1000)]
    have hdiff : (-((999 / 1000 : ℝ) : ℂ)) - ((999 / 1000 : ℝ) : ℂ) =
        -((1998 / 1000 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hdiff, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1998 / 1000)]
    norm_num

end Schuster

section UniversalCovering

/-- Globally valid universal-covering annulus oscillation bound
`sinh(π² / (2 log c⁻¹)) / sin(π log(ρ / c) / log c⁻¹)`. -/
noncomputable def annulusUnivBound (ρ c : ℝ) : ℝ :=
  Real.sinh (Real.pi ^ 2 / (2 * Real.log c⁻¹)) /
    Real.sin (Real.pi * Real.log (ρ / c) / Real.log c⁻¹)

/-- Defining formula for `Papers.arxiv_2307_14699.annulusUnivBound`. -/
lemma annulusUnivBound_def (ρ c : ℝ) :
    annulusUnivBound ρ c =
      Real.sinh (Real.pi ^ 2 / (2 * Real.log c⁻¹)) /
        Real.sin (Real.pi * Real.log (ρ / c) / Real.log c⁻¹) :=
  by rfl

private lemma log_inv_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < Real.log c⁻¹ :=
  Real.log_pos ((one_lt_inv₀ hc0).mpr hc1)

private lemma sin_annulus_angle_pos {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1) :
    0 < Real.sin (Real.pi * Real.log (ρ / c) / Real.log c⁻¹) := by
  have hc1 : c < 1 := hcr.trans hρ
  have hlogc : 0 < Real.log c⁻¹ := log_inv_pos hc hc1
  have hrc1 : 1 < ρ / c := (one_lt_div hc).mpr hcr
  have hlogrc_pos : 0 < Real.log (ρ / c) := Real.log_pos hrc1
  have hrc_lt : ρ / c < c⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.mpr hc) hρ
  have hlogrc_lt : Real.log (ρ / c) < Real.log c⁻¹ :=
    Real.log_lt_log (zero_lt_one.trans hrc1) hrc_lt
  have hpos : 0 < Real.pi * Real.log (ρ / c) / Real.log c⁻¹ := by positivity
  have hlt : Real.pi * Real.log (ρ / c) / Real.log c⁻¹ < Real.pi := by
    rw [div_lt_iff₀ hlogc]
    exact mul_lt_mul_of_pos_left hlogrc_lt Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- For `0 < c < ρ < 1`, `annulusUnivBound ρ c` is strictly positive. -/
theorem annulusUnivBound_pos {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1) :
    0 < annulusUnivBound ρ c := by
  rw [annulusUnivBound_def]
  have hlogc : 0 < Real.log c⁻¹ := log_inv_pos hc (hcr.trans hρ)
  have hnum : 0 < Real.sinh (Real.pi ^ 2 / (2 * Real.log c⁻¹)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  exact div_pos hnum (sin_annulus_angle_pos hc hcr hρ)

/-- For fixed `c ∈ (0, 1)`, `ρ ↦ annulusUnivBound ρ c` is continuous on `(c, 1)`. -/
theorem continuousOn_annulusUnivBound {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ContinuousOn (fun ρ ↦ annulusUnivBound ρ c) (Set.Ioo c 1) := by
  refine ContinuousOn.congr ?_ (fun ρ _ ↦ (annulusUnivBound_def ρ c).symm)
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · refine Real.continuous_sin.comp_continuousOn ?_
    refine (continuousOn_const.mul (ContinuousOn.log ?_ ?_)).div continuousOn_const ?_
    · exact continuousOn_id.div_const c
    · intro ρ hρ
      exact (div_pos (hc0.trans hρ.1) hc0).ne'
    · intro _ _
      exact (log_inv_pos hc0 hc1).ne'
  · intro ρ hρ
    exact (sin_annulus_angle_pos hc0 hρ.1 hρ.2).ne'

/-- For fixed `ρ ∈ (0, 1)`, `annulusUnivBound ρ c` converges to `π / (2 * log ρ⁻¹)` as `c → 0⁺`. -/
theorem tendsto_annulusUnivBound_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun c : ℝ ↦ annulusUnivBound ρ c) (𝓝[>] 0) (𝓝 (Real.pi / (2 * Real.log ρ⁻¹))) := by
  let t : ℝ → ℝ := fun c ↦ (Real.log c⁻¹)⁻¹
  have ht_lim : Tendsto t (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero), ?_⟩
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with c hc
    exact inv_ne_zero (log_inv_pos hc.1 hc.2).ne'
  have hsinh_slope : Tendsto (fun u : ℝ ↦ Real.sinh ((Real.pi ^ 2 / 2) * u) / u) (𝓝[≠] 0)
      (𝓝 (Real.pi ^ 2 / 2)) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.pi ^ 2 / 2) * u) (Real.pi ^ 2 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi ^ 2 / 2)
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh ((Real.pi ^ 2 / 2) * u)) (Real.pi ^ 2 / 2) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh ((Real.pi ^ 2 / 2) * 0)).comp 0 h1
    exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun u ↦ by simp [slope_def_field]
  have hsin_slope : Tendsto (fun u : ℝ ↦ Real.sin ((Real.pi * Real.log ρ⁻¹) * u) / u) (𝓝[≠] 0)
      (𝓝 (Real.pi * Real.log ρ⁻¹)) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.pi * Real.log ρ⁻¹) * u) (Real.pi * Real.log ρ⁻¹) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi * Real.log ρ⁻¹)
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sin ((Real.pi * Real.log ρ⁻¹) * u))
        (Real.pi * Real.log ρ⁻¹) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((Real.pi * Real.log ρ⁻¹) * 0)).comp 0 h1
    exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun u ↦ by simp [slope_def_field]
  have hnum : Tendsto (fun c : ℝ ↦ Real.sinh ((Real.pi ^ 2 / 2) * t c) / t c) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2 / 2)) := hsinh_slope.comp ht_lim
  have hden : Tendsto (fun c : ℝ ↦ Real.sin ((Real.pi * Real.log ρ⁻¹) * t c) / t c) (𝓝[>] 0)
      (𝓝 (Real.pi * Real.log ρ⁻¹)) := hsin_slope.comp ht_lim
  have hden_ne : Real.pi * Real.log ρ⁻¹ ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)).ne'
  have hdiv := hnum.div hden hden_ne
  have hev : (fun c : ℝ ↦
      (Real.sinh ((Real.pi ^ 2 / 2) * t c) / t c) /
        (Real.sin ((Real.pi * Real.log ρ⁻¹) * t c) / t c)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun c : ℝ ↦ annulusUnivBound ρ c) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
    have hlogc_ne : Real.log c⁻¹ ≠ 0 := (log_inv_pos hc.1 hc.2).ne'
    have htne : t c ≠ 0 := inv_ne_zero hlogc_ne
    have hlog_eq : Real.log (ρ / c) = Real.log c⁻¹ - Real.log ρ⁻¹ := by
      rw [Real.log_div hρ0.ne' hc.1.ne', Real.log_inv, Real.log_inv]
      ring
    have hang : Real.pi * Real.log (ρ / c) / Real.log c⁻¹ =
        Real.pi - (Real.pi * Real.log ρ⁻¹) * t c := by
      rw [hlog_eq, mul_sub, sub_div, mul_div_assoc, div_self hlogc_ne, mul_one]
      dsimp [t]
      ring
    rw [annulusUnivBound_def, hang, Real.sin_pi_sub]
    have harg : (Real.pi ^ 2 / 2) * t c = Real.pi ^ 2 / (2 * Real.log c⁻¹) := by
      dsimp [t]
      ring
    rw [harg, div_div_div_cancel_right₀ htne]
  have hlim : (Real.pi ^ 2 / 2) / (Real.pi * Real.log ρ⁻¹) = Real.pi / (2 * Real.log ρ⁻¹) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlr : Real.log ρ⁻¹ ≠ 0 := (Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)).ne'
    field_simp
  exact (hdiv.congr' hev).trans (by rw [hlim])

private lemma normSq_sub_conj_sub_normSq_sub (u v : ℂ) :
    ‖u - (starRingEnd ℂ) v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * u.im * v.im := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma im_cayleyInv_of_im_pos {τ₀ ξ : ℂ} (hτ₀ : 0 < τ₀.im) (hξ : ‖ξ‖ < 1) :
    1 - ξ ≠ 0 ∧ 0 < ((τ₀ - (starRingEnd ℂ) τ₀ * ξ) / (1 - ξ)).im := by
  have hden : 1 - ξ ≠ 0 := by
    intro h
    have h1 : ξ = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hξ
    exact lt_irrefl 1 hξ
  refine ⟨hden, ?_⟩
  have hIm : ((τ₀ - (starRingEnd ℂ) τ₀ * ξ) / (1 - ξ)).im =
      τ₀.im * (1 - ‖ξ‖ ^ 2) / ‖1 - ξ‖ ^ 2 := by
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  rw [hIm]
  have h1ξ : 0 < 1 - ‖ξ‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg ξ) hξ two_ne_zero)
  have hdn : 0 < ‖1 - ξ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hden) 2
  positivity

private lemma osc_le_pseudoHyperbolic_div {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (huv : ‖u‖ ≤ ‖v‖) :
    ‖u - v‖ / (1 - ‖u‖ ^ 2) ≤
      TauCeti.pseudoHyperbolicExpr u v / Real.sqrt (1 - TauCeti.pseudoHyperbolicExpr u v ^ 2) := by
  set p := TauCeti.pseudoHyperbolicExpr u v
  set D := ‖(1 : ℂ) - (starRingEnd ℂ) v * u‖
  have hp0 : 0 ≤ p := TauCeti.pseudoHyperbolicExpr_nonneg u v
  have hp1 : p < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hu hv
  have hD : 0 < D := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hu.le hv
  have hu1 : 0 < 1 - ‖u‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu
  have hv1 : 0 < 1 - ‖v‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hv
  have hp_eq : p = ‖u - v‖ / D := TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm u v
  have hdef : D ^ 2 - ‖u - v‖ ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) :=
    TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub u v
  have h1p2 : 1 - p ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / D ^ 2 := by
    rw [hp_eq]
    field_simp [hD.ne']
    linarith
  have hle_sq : 1 - p ^ 2 ≤ ((1 - ‖u‖ ^ 2) / D) ^ 2 := by
    rw [h1p2, div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    have hvu : 1 - ‖v‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 := by
      have : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) huv
      linarith
    nlinarith [hu1.le]
  have hsqrt_le : Real.sqrt (1 - p ^ 2) ≤ (1 - ‖u‖ ^ 2) / D := by
    calc Real.sqrt (1 - p ^ 2) ≤ Real.sqrt (((1 - ‖u‖ ^ 2) / D) ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = (1 - ‖u‖ ^ 2) / D := Real.sqrt_sq (div_pos hu1 hD).le
  have hsqrt_pos : 0 < Real.sqrt (1 - p ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hp0 hp1 two_ne_zero))
  calc ‖u - v‖ / (1 - ‖u‖ ^ 2) = p / ((1 - ‖u‖ ^ 2) / D) := by
        rw [hp_eq]
        field_simp [hD.ne', hu1.ne']
  _ ≤ p / Real.sqrt (1 - p ^ 2) := div_le_div_of_nonneg_left hp0 hsqrt_pos hsqrt_le

private lemma div_sqrt_one_sub_sq_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq1 : q < 1) :
    p / Real.sqrt (1 - p ^ 2) ≤ q / Real.sqrt (1 - q ^ 2) := by
  have hq0 : 0 ≤ q := hp.trans hpq
  have hq_sq : 0 < Real.sqrt (1 - q ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hq0 hq1 two_ne_zero))
  have hle : 1 - q ^ 2 ≤ 1 - p ^ 2 := by
    have : p ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith) hpq
    linarith
  have hsqrt : Real.sqrt (1 - q ^ 2) ≤ Real.sqrt (1 - p ^ 2) := Real.sqrt_le_sqrt hle
  calc p / Real.sqrt (1 - p ^ 2) ≤ q / Real.sqrt (1 - p ^ 2) :=
        div_le_div_of_nonneg_right hpq (hq_sq.le.trans hsqrt)
  _ ≤ q / Real.sqrt (1 - q ^ 2) := div_le_div_of_nonneg_left hq0 hq_sq hsqrt

private lemma arg_pos_and_lt_pi_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    0 < u.arg ∧ u.arg < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le) ?_,
    lt_of_le_of_ne (Complex.arg_le_pi u) ?_⟩
  · intro h
    have him := (Complex.arg_eq_zero_iff.mp h.symm).2
    linarith
  · intro h
    have him := (Complex.arg_eq_pi_iff.mp h).2
    linarith

private noncomputable def annulusCoverParamA (c : ℝ) : ℝ :=
  Real.pi / Real.log c⁻¹

private noncomputable def annulusCoverAngle (c ρ : ℝ) : ℝ :=
  annulusCoverParamA c * Real.log (ρ / c)

private noncomputable def annulusCoverBase (c ρ : ℝ) : ℂ :=
  Complex.exp ((annulusCoverAngle c ρ : ℂ) * Complex.I)

private noncomputable def annulusCoverMap (c ρ : ℝ) (ζ : ℂ) (ξ : ℂ) : ℂ :=
  let a := annulusCoverParamA c
  let τ₀ := annulusCoverBase c ρ
  let Cξ := (τ₀ - (starRingEnd ℂ) τ₀ * ξ) / (1 - ξ)
  (ζ / (ρ : ℂ)) * Complex.exp ((Real.log c : ℂ) - (Complex.I / (a : ℂ)) * Complex.log Cξ)

private lemma annulusCoverAngle_bounds {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1) :
    0 < annulusCoverParamA c ∧ 0 < annulusCoverAngle c ρ ∧ annulusCoverAngle c ρ < Real.pi := by
  have hlogc_pos : 0 < Real.log c⁻¹ := log_inv_pos hc (hcr.trans hρ)
  have ha_pos : 0 < annulusCoverParamA c := div_pos Real.pi_pos hlogc_pos
  have hrc1 : 1 < ρ / c := (one_lt_div hc).mpr hcr
  have hα₀_pos : 0 < annulusCoverAngle c ρ := mul_pos ha_pos (Real.log_pos hrc1)
  have hrc_lt : ρ / c < c⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.mpr hc) hρ
  have hlog_lt : Real.log (ρ / c) < Real.log c⁻¹ :=
    Real.log_lt_log (zero_lt_one.trans hrc1) hrc_lt
  have hα₀_lt : annulusCoverAngle c ρ < Real.pi := by
    dsimp [annulusCoverAngle, annulusCoverParamA]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlogc_pos]
    exact mul_lt_mul_of_pos_left hlog_lt Real.pi_pos
  exact ⟨ha_pos, hα₀_pos, hα₀_lt⟩

private lemma annulusCover_log_sum {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1) :
    Real.log c + annulusCoverAngle c ρ / annulusCoverParamA c = Real.log ρ := by
  obtain ⟨ha_pos, _, _⟩ := annulusCoverAngle_bounds hc hcr hρ
  have h1 : annulusCoverAngle c ρ / annulusCoverParamA c = Real.log (ρ / c) := by
    dsimp [annulusCoverAngle]
    exact mul_div_cancel_left₀ _ ha_pos.ne'
  rw [h1, Real.log_div (hc.trans hcr).ne' hc.ne']
  ring

private lemma annulusCoverMap_diff_maps_zero {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ) :
    DifferentiableOn ℂ (annulusCoverMap c ρ ζ) (Metric.ball (0 : ℂ) 1) ∧
      MapsTo (annulusCoverMap c ρ ζ) (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c) ∧
      annulusCoverMap c ρ ζ 0 = ζ := by
  obtain ⟨ha_pos, hα₀_pos, hα₀_lt⟩ := annulusCoverAngle_bounds hc hcr hρ
  have hρ0 : 0 < ρ := hc.trans hcr
  have hlogc_pos : 0 < Real.log c⁻¹ := log_inv_pos hc (hcr.trans hρ)
  set a := annulusCoverParamA c
  set α₀ := annulusCoverAngle c ρ
  set τ₀ := annulusCoverBase c ρ
  have hτ₀_im_pos : 0 < τ₀.im := by
    have hτ₀_im : τ₀.im = Real.sin α₀ := Complex.exp_ofReal_mul_I_im α₀
    rw [hτ₀_im]
    exact Real.sin_pos_of_pos_of_lt_pi hα₀_pos hα₀_lt
  let C : ℂ → ℂ := fun ξ ↦ (τ₀ - (starRingEnd ℂ) τ₀ * ξ) / (1 - ξ)
  let w : ℂ → ℂ := fun ξ ↦ (Real.log c : ℂ) - (Complex.I / (a : ℂ)) * Complex.log (C ξ)
  have hC_im : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, 1 - ξ ≠ 0 ∧ 0 < (C ξ).im := fun ξ hξ ↦
    im_cayleyInv_of_im_pos hτ₀_im_pos (mem_ball_zero_iff.mp hξ)
  have hC_diff : DifferentiableOn ℂ C (Metric.ball (0 : ℂ) 1) := by
    intro ξ hξ
    refine DifferentiableWithinAt.div ?_ ?_ (hC_im ξ hξ).1
    · exact (differentiableWithinAt_const τ₀).sub
        ((differentiableWithinAt_const ((starRingEnd ℂ) τ₀)).mul differentiableWithinAt_id)
    · exact (differentiableWithinAt_const (1 : ℂ)).sub differentiableWithinAt_id
  have hC_slit : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, C ξ ∈ Complex.slitPlane := fun ξ hξ ↦
    Complex.mem_slitPlane_iff.mpr (Or.inr (hC_im ξ hξ).2.ne')
  have hw_diff : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const _).sub ((differentiableOn_const _).mul (hC_diff.clog hC_slit))
  have hΦ_diff : DifferentiableOn ℂ (annulusCoverMap c ρ ζ) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const (ζ / (ρ : ℂ))).mul hw_diff.cexp).congr fun _ _ ↦ rfl
  have hζ_norm : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
  have hΦ_maps : MapsTo (annulusCoverMap c ρ ζ) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c) := by
    intro ξ hξ
    have harg := arg_pos_and_lt_pi_of_im_pos (hC_im ξ hξ).2
    have hw_re : (w ξ).re = Real.log c + (C ξ).arg / a := by
      have hsub : (Complex.I / (a : ℂ)) * Complex.log (C ξ) =
          (Complex.I * Complex.log (C ξ)) / (a : ℂ) := by ring
      dsimp [w]
      rw [hsub, Complex.div_ofReal_re, Complex.I_mul_re, Complex.log_im]
      ring
    have hlog_neg : Real.log c < (w ξ).re ∧ (w ξ).re < 0 := by
      rw [hw_re]
      refine ⟨lt_add_of_pos_right _ (div_pos harg.1 ha_pos), ?_⟩
      have hpi_a : Real.pi / a = -Real.log c := by
        dsimp [a, annulusCoverParamA]
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.log_inv]
      have hdiv_lt : (C ξ).arg / a < -Real.log c := by
        rw [← hpi_a]
        exact div_lt_div_of_pos_right harg.2 ha_pos
      linarith
    have hnormΦ : ‖annulusCoverMap c ρ ζ ξ‖ = Real.exp (w ξ).re := by
      change ‖(ζ / (ρ : ℂ)) * Complex.exp (w ξ)‖ = Real.exp (w ξ).re
      rw [norm_mul, norm_div, hζ_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        div_self hρ0.ne', one_mul, Complex.norm_exp]
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hnormΦ]
    exact ⟨by simpa using Real.exp_lt_exp.mpr hlog_neg.2,
      by simpa [Real.exp_log hc] using Real.exp_lt_exp.mpr hlog_neg.1⟩
  have hΦ_zero : annulusCoverMap c ρ ζ 0 = ζ := by
    have hC0 : C 0 = τ₀ := by simp [C]
    have hlog0 : Complex.log τ₀ = (α₀ : ℂ) * Complex.I := by
      refine Complex.log_exp ?_ ?_
      · simpa using (by linarith [Real.pi_pos, hα₀_pos] : -Real.pi < α₀)
      · simpa using hα₀_lt.le
    have hw0 : w 0 = (Real.log ρ : ℂ) := by
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      have hlog_sum : Real.log c + α₀ / a = Real.log ρ := annulusCover_log_sum hc hcr hρ
      dsimp [w]
      rw [hC0, hlog0]
      have hcalc : (Real.log c : ℂ) - Complex.I / (a : ℂ) * ((α₀ : ℂ) * Complex.I) =
          ((Real.log c + α₀ / a : ℝ) : ℂ) := by
        push_cast
        field_simp [ha_ne]
        linear_combination -((α₀ : ℂ) * Complex.I_mul_I)
      rw [hcalc, hlog_sum]
    change (ζ / (ρ : ℂ)) * Complex.exp (w 0) = ζ
    rw [hw0, ← Complex.ofReal_exp, Real.exp_log hρ0]
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    field_simp [hρc]
  exact ⟨hΦ_diff, hΦ_maps, hΦ_zero⟩

private noncomputable def annulusCoverPoint (c ρ : ℝ) (z ζ : ℂ) : ℂ :=
  let a := annulusCoverParamA c
  let τ₀ := annulusCoverBase c ρ
  let τ₁ := (Real.exp (-a * Complex.arg (z / ζ)) : ℂ) * τ₀
  (τ₁ - τ₀) / (τ₁ - (starRingEnd ℂ) τ₀)

private lemma annulusCoverPoint_mem_and_eval {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1)
    {z ζ : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) ρ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ) :
    annulusCoverPoint c ρ z ζ ∈ Metric.ball (0 : ℂ) 1 ∧
      annulusCoverMap c ρ ζ (annulusCoverPoint c ρ z ζ) = z := by
  obtain ⟨ha_pos, hα₀_pos, hα₀_lt⟩ := annulusCoverAngle_bounds hc hcr hρ
  have hρ0 : 0 < ρ := hc.trans hcr
  have hζ_norm : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
  have hz_norm : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
  set a := annulusCoverParamA c
  set α₀ := annulusCoverAngle c ρ
  set τ₀ := annulusCoverBase c ρ
  have hτ₀_im : τ₀.im = Real.sin α₀ := Complex.exp_ofReal_mul_I_im α₀
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀_pos hα₀_lt
  have hτ₀_im_pos : 0 < τ₀.im := by rw [hτ₀_im]; exact hsin_pos
  let θ : ℝ := Complex.arg (z / ζ)
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = z / ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I (z / ζ)
    rwa [norm_div, hz_norm, hζ_norm, div_self hρ0.ne', Complex.ofReal_one, one_mul] at h
  let τ₁ : ℂ := (Real.exp (-a * θ) : ℂ) * τ₀
  have hτ₁_im_pos : 0 < τ₁.im := by
    dsimp [τ₁]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hτ₀_im]
    exact mul_pos (Real.exp_pos _) hsin_pos
  have hden_ne : τ₁ - (starRingEnd ℂ) τ₀ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
    linarith
  have hξ₁_mem : annulusCoverPoint c ρ z ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖(τ₁ - τ₀) / (τ₁ - (starRingEnd ℂ) τ₀)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hdiff := normSq_sub_conj_sub_normSq_sub τ₁ τ₀
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hτ₁_im_pos) hτ₀_im_pos]
  have hΦ_ξ₁ : annulusCoverMap c ρ ζ (annulusCoverPoint c ρ z ζ) = z := by
    set ξ₁ := annulusCoverPoint c ρ z ζ
    have hξ₁_eq : ξ₁ = (τ₁ - τ₀) / (τ₁ - (starRingEnd ℂ) τ₀) := rfl
    have hτ₀_conj : τ₀ - (starRingEnd ℂ) τ₀ ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
      linarith
    have hCξ₁ : (τ₀ - (starRingEnd ℂ) τ₀ * ξ₁) / (1 - ξ₁) = τ₁ := by
      rw [hξ₁_eq]
      have h1ξ₁ : 1 - (τ₁ - τ₀) / (τ₁ - (starRingEnd ℂ) τ₀) =
          (τ₀ - (starRingEnd ℂ) τ₀) / (τ₁ - (starRingEnd ℂ) τ₀) := by
        field_simp [hden_ne]
        ring
      have hnum_ξ₁ : τ₀ - (starRingEnd ℂ) τ₀ * ((τ₁ - τ₀) / (τ₁ - (starRingEnd ℂ) τ₀)) =
          τ₁ * (τ₀ - (starRingEnd ℂ) τ₀) / (τ₁ - (starRingEnd ℂ) τ₀) := by
        field_simp [hden_ne]
        ring
      rw [h1ξ₁, hnum_ξ₁]
      field_simp [hden_ne, hτ₀_conj]
    have hτ₁_exp : τ₁ = Complex.exp (((-a * θ : ℝ) : ℂ) + (α₀ : ℂ) * Complex.I) := by
      dsimp [τ₁, τ₀, annulusCoverBase]
      rw [Complex.exp_add, Complex.ofReal_exp]
    have hlogξ₁ : Complex.log ((τ₀ - (starRingEnd ℂ) τ₀ * ξ₁) / (1 - ξ₁)) =
        ((-a * θ : ℝ) : ℂ) + (α₀ : ℂ) * Complex.I := by
      rw [hCξ₁, hτ₁_exp]
      refine Complex.log_exp ?_ ?_
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
        linarith [Real.pi_pos]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
        exact hα₀_lt.le
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hlog_sum : Real.log c + α₀ / a = Real.log ρ := annulusCover_log_sum hc hcr hρ
    have hwξ₁ : (Real.log c : ℂ) -
        (Complex.I / (a : ℂ)) * Complex.log ((τ₀ - (starRingEnd ℂ) τ₀ * ξ₁) / (1 - ξ₁)) =
        (Real.log ρ : ℂ) + (θ : ℂ) * Complex.I := by
      rw [hlogξ₁]
      have hcalc : (Real.log c : ℂ) -
          (Complex.I / (a : ℂ)) * (((-a * θ : ℝ) : ℂ) + (α₀ : ℂ) * Complex.I) =
          ((Real.log c + α₀ / a : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
        push_cast
        field_simp [ha_ne]
        linear_combination -((α₀ : ℂ) * Complex.I_mul_I)
      rw [hcalc, hlog_sum]
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact hρ0.ne')
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    change (ζ / (ρ : ℂ)) * Complex.exp _ = z
    rw [hwξ₁, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ0, hexp_θ]
    field_simp [hρc, hζ_ne]
  exact ⟨hξ₁_mem, hΦ_ξ₁⟩

private lemma annulusCoverPoint_bound {c ρ : ℝ} (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1)
    (z ζ : ℂ) :
    ‖annulusCoverPoint c ρ z ζ‖ / Real.sqrt (1 - ‖annulusCoverPoint c ρ z ζ‖ ^ 2) ≤
      annulusUnivBound ρ c := by
  obtain ⟨ha_pos, hα₀_pos, hα₀_lt⟩ := annulusCoverAngle_bounds hc hcr hρ
  set a := annulusCoverParamA c
  set α₀ := annulusCoverAngle c ρ
  set τ₀ := annulusCoverBase c ρ
  set θ : ℝ := Complex.arg (z / ζ)
  set τ₁ : ℂ := (Real.exp (-a * θ) : ℂ) * τ₀
  set ξ₁ : ℂ := annulusCoverPoint c ρ z ζ
  have hξ₁_eq : ξ₁ = (τ₁ - τ₀) / (τ₁ - (starRingEnd ℂ) τ₀) := rfl
  have hθ_abs : |θ| ≤ Real.pi := Complex.abs_arg_le_pi (z / ζ)
  have hτ₀_im : τ₀.im = Real.sin α₀ := Complex.exp_ofReal_mul_I_im α₀
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀_pos hα₀_lt
  have hτ₀_norm : ‖τ₀‖ = 1 := Complex.norm_exp_ofReal_mul_I α₀
  have hτ₁_im : τ₁.im = Real.exp (-a * θ) * Real.sin α₀ := by
    dsimp [τ₁]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hτ₀_im]
  have hden_ne : τ₁ - (starRingEnd ℂ) τ₀ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
    have h1 : 0 < τ₁.im := by rw [hτ₁_im]; exact mul_pos (Real.exp_pos _) hsin_pos
    have h0 : 0 < τ₀.im := by rw [hτ₀_im]; exact hsin_pos
    linarith
  have hden_pos : 0 < ‖τ₁ - (starRingEnd ℂ) τ₀‖ := norm_pos_iff.mpr hden_ne
  have hnum_eq : ‖τ₁ - τ₀‖ = |Real.exp (-a * θ) - 1| := by
    have hfac : τ₁ - τ₀ = ((Real.exp (-a * θ) - 1 : ℝ) : ℂ) * τ₀ := by
      dsimp [τ₁]
      push_cast
      ring
    rw [hfac, norm_mul, hτ₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1m_eq : 1 - ‖ξ₁‖ ^ 2 =
      (2 * Real.exp (-a * θ / 2) * Real.sin α₀ / ‖τ₁ - (starRingEnd ℂ) τ₀‖) ^ 2 := by
    have hξ_norm : ‖ξ₁‖ = ‖τ₁ - τ₀‖ / ‖τ₁ - (starRingEnd ℂ) τ₀‖ := by
      rw [hξ₁_eq, norm_div]
    have hdiff := normSq_sub_conj_sub_normSq_sub τ₁ τ₀
    have hexp2 : Real.exp (-a * θ / 2) ^ 2 = Real.exp (-a * θ) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hξ_norm, div_pow, one_sub_div (sq_pos_of_pos hden_pos).ne', hdiff, hτ₁_im, hτ₀_im, div_pow]
    congr 1
    calc 4 * (Real.exp (-a * θ) * Real.sin α₀) * Real.sin α₀
        = 4 * Real.exp (-a * θ / 2) ^ 2 * Real.sin α₀ ^ 2 := by rw [hexp2]; ring
    _ = (2 * Real.exp (-a * θ / 2) * Real.sin α₀) ^ 2 := by ring
  have hinner_pos :
      0 < 2 * Real.exp (-a * θ / 2) * Real.sin α₀ / ‖τ₁ - (starRingEnd ℂ) τ₀‖ := by
    positivity
  have hsqrt_ξ : Real.sqrt (1 - ‖ξ₁‖ ^ 2) =
      2 * Real.exp (-a * θ / 2) * Real.sin α₀ / ‖τ₁ - (starRingEnd ℂ) τ₀‖ := by
    rw [h1m_eq, Real.sqrt_sq hinner_pos.le]
  have hsinh_eq : |Real.exp (-a * θ) - 1| / (2 * Real.exp (-a * θ / 2)) =
      Real.sinh (|a * θ / 2|) := by
    have hexp_mul : Real.exp (-a * θ) - 1 =
        Real.exp (-a * θ / 2) * (Real.exp (-a * θ / 2) - Real.exp (a * θ / 2)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      have h1 : -a * θ / 2 + -a * θ / 2 = -a * θ := by ring
      have h2 : -a * θ / 2 + a * θ / 2 = 0 := by ring
      rw [h1, h2, Real.exp_zero]
    rw [hexp_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_comm (2 : ℝ) (Real.exp (-a * θ / 2)),
      mul_div_mul_left _ _ (Real.exp_pos _).ne', div_eq_mul_inv,
      ← abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), ← abs_mul]
    have hsinh_neg : (Real.exp (-a * θ / 2) - Real.exp (a * θ / 2)) * (2 : ℝ)⁻¹ =
        -Real.sinh (a * θ / 2) := by
      rw [Real.sinh_eq]
      have hneg : -a * θ / 2 = -(a * θ / 2) := by ring
      rw [hneg]
      ring
    rw [hsinh_neg, abs_neg, Real.abs_sinh]
  have hratio : ‖ξ₁‖ / Real.sqrt (1 - ‖ξ₁‖ ^ 2) = Real.sinh (|a * θ / 2|) / Real.sin α₀ := by
    have hξ_norm : ‖ξ₁‖ = |Real.exp (-a * θ) - 1| / ‖τ₁ - (starRingEnd ℂ) τ₀‖ := by
      rw [hξ₁_eq, norm_div, hnum_eq]
    rw [hsqrt_ξ, hξ_norm]
    have hexp_ne : Real.exp (-a * θ / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hden2 : ‖τ₁ - (starRingEnd ℂ) τ₀‖ ≠ 0 := hden_pos.ne'
    have hsin_ne : Real.sin α₀ ≠ 0 := hsin_pos.ne'
    calc (|Real.exp (-a * θ) - 1| / ‖τ₁ - (starRingEnd ℂ) τ₀‖) /
          (2 * Real.exp (-a * θ / 2) * Real.sin α₀ / ‖τ₁ - (starRingEnd ℂ) τ₀‖)
        = (|Real.exp (-a * θ) - 1| / (2 * Real.exp (-a * θ / 2))) / Real.sin α₀ := by
            field_simp [hexp_ne, hden2, hsin_ne]
    _ = Real.sinh (|a * θ / 2|) / Real.sin α₀ := by rw [hsinh_eq]
  have harg_le : |a * θ / 2| ≤ Real.pi ^ 2 / (2 * Real.log c⁻¹) := by
    have ha2 : |a * θ / 2| = (a / 2) * |θ| := by
      rw [show a * θ / 2 = (a / 2) * θ by ring, abs_mul, abs_of_pos (half_pos ha_pos)]
    rw [ha2]
    calc (a / 2) * |θ| ≤ (a / 2) * Real.pi :=
          mul_le_mul_of_nonneg_left hθ_abs (half_pos ha_pos).le
    _ = Real.pi ^ 2 / (2 * Real.log c⁻¹) := by dsimp [a, annulusCoverParamA]; ring
  have hα₀_eq : α₀ = Real.pi * Real.log (ρ / c) / Real.log c⁻¹ := by
    dsimp [α₀, annulusCoverAngle, annulusCoverParamA]
    ring
  rw [hratio, annulusUnivBound_def, ← hα₀_eq]
  exact div_le_div_of_nonneg_right (Real.sinh_le_sinh.mpr harg_le) hsin_pos.le

/-- Globally valid universal-covering annulus oscillation bound: for every holomorphic map `ω`
from `Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c` into `Metric.ball (0 : ℂ) 1` and points
`z, ζ` on `Metric.sphere (0 : ℂ) ρ` (`0 < c < ρ < 1`) with `‖ω z‖ ≤ ‖ω ζ‖`, the oscillation
quotient `‖ω z - ω ζ‖ / (1 - ‖ω z‖ ^ 2)` is bounded above by `annulusUnivBound ρ c`. -/
theorem annulus_oscillation_le_annulusUnivBound {c ρ : ℝ}
    (hc : 0 < c) (hcr : c < ρ) (hρ : ρ < 1) {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c))
    (hω_lt : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c, ‖ω w‖ < 1)
    {z ζ : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) ρ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ)
    (hle : ‖ω z‖ ≤ ‖ω ζ‖) :
    ‖ω z - ω ζ‖ / (1 - ‖ω z‖ ^ 2) ≤ annulusUnivBound ρ c := by
  obtain ⟨hΦ_diff, hΦ_maps, hΦ_zero⟩ := annulusCoverMap_diff_maps_zero hc hcr hρ hζ
  obtain ⟨hξ₁_mem, hΦ_ξ₁⟩ := annulusCoverPoint_mem_and_eval hc hcr hρ hz hζ
  have hξ₁_bound := annulusCoverPoint_bound hc hcr hρ z ζ
  have hcomp_diff : DifferentiableOn ℂ (ω ∘ annulusCoverMap c ρ ζ) (Metric.ball (0 : ℂ) 1) :=
    hω_diff.comp hΦ_diff hΦ_maps
  have hcomp_maps : MapsTo (ω ∘ annulusCoverMap c ρ ζ) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦
    mem_ball_zero_iff.mpr (hω_lt (annulusCoverMap c ρ ζ ξ) (hΦ_maps hξ))
  have hsp : TauCeti.pseudoHyperbolicExpr (ω z) (ω ζ) ≤ ‖annulusCoverPoint c ρ z ζ‖ := by
    have hle_ph := TauCeti.pseudoHyperbolicExpr_map_le hcomp_diff hcomp_maps hξ₁_mem
      (Metric.mem_ball_self zero_lt_one)
    simpa [Function.comp_apply, hΦ_ξ₁, hΦ_zero] using hle_ph
  have hz_mem_ann : z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c := by
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
      mem_sphere_zero_iff_norm.mp hz]
    exact ⟨hρ, hcr⟩
  have hζ_mem_ann : ζ ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 c := by
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
      mem_sphere_zero_iff_norm.mp hζ]
    exact ⟨hρ, hcr⟩
  have hosc1 : ‖ω z - ω ζ‖ / (1 - ‖ω z‖ ^ 2) ≤
      TauCeti.pseudoHyperbolicExpr (ω z) (ω ζ) /
        Real.sqrt (1 - TauCeti.pseudoHyperbolicExpr (ω z) (ω ζ) ^ 2) :=
    osc_le_pseudoHyperbolic_div (hω_lt z hz_mem_ann) (hω_lt ζ hζ_mem_ann) hle
  have hosc2 : TauCeti.pseudoHyperbolicExpr (ω z) (ω ζ) /
      Real.sqrt (1 - TauCeti.pseudoHyperbolicExpr (ω z) (ω ζ) ^ 2) ≤
      ‖annulusCoverPoint c ρ z ζ‖ / Real.sqrt (1 - ‖annulusCoverPoint c ρ z ζ‖ ^ 2) :=
    div_sqrt_one_sub_sq_mono (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hsp
      (mem_ball_zero_iff.mp hξ₁_mem)
  exact hosc1.trans (hosc2.trans hξ₁_bound)

end UniversalCovering

end Papers.arxiv_2307_14699
