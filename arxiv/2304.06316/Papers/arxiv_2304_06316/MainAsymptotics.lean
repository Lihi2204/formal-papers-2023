module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.AnalyticSeries
public import Papers.arxiv_2304_06316.BesselLaplace
public import Papers.arxiv_2304_06316.CircleMethodAsympBounds
public import Papers.arxiv_2304_06316.ColoredPartitionAsymptotics
public import Papers.arxiv_2304_06316.ParameterBounds

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Asymptotic Formulas, Log-Subadditivity, and Log-Concavity for $M_k(a, c; n)$

This module establishes the five main asymptotic theorems from Section 1 (`L224–283`) of
`main.tex` (`arXiv:2304.06316v1`) for all `1 ≤ k ≤ 12` and odd
modulus `c` under standard Lean axioms:

1. **Theorem 1.1 (`\label{asym-M}`, `L224–240`)**:
   - `Papers.«arxiv-2304.06316».kCrankModCount_asymp_reduced`: full asymptotic Rademacher--Bessel
     expansion for arbitrary odd `c` via reduced fractions `(\beta/\gcd(\beta,c), c/\gcd(\beta,c))`.
   - `Papers.«arxiv-2304.06316».kCrankModCount_asymp_prime`: verbatim `\eqref{eq-asym-M}` formula
     for odd prime `c`.
2. **Exponential Dominance and Theorem 1.2 (`\label{c-asym}`, `L243–249`)**:
   - `Papers.«arxiv-2304.06316».exists_abs_kCrankModCount_sub_div_le`: exponential dominance of
     `p_k(n) / c` over the non-trivial Fourier modes for all `1 ≤ k ≤ 12`, odd `c`, `a : ℤ`.
   - `Papers.«arxiv-2304.06316».kCrankModCount_isEquivalent_coloredPartitionCount` and
     `Papers.«arxiv-2304.06316».kCrankModCount_isEquivalent_asymp`.
3. **Theorem 1.4 (`\label{addi}`, `L261–267`)**:
   - `Papers.«arxiv-2304.06316».kCrankModCount_eventually_log_subadd`: asymptotic strict
     log-subadditivity $M_k(a, c; n_1) M_k(a, c; n_2) > M_k(a, c; n_1 + n_2)$.
4. **Theorem 1.5 (`\label{ineq-concave}`, `L269–275`) and Corollary 1.6 (`L278–283`)**:
   - `Papers.«arxiv-2304.06316».kCrankModCount_eventually_log_concave` (Corollary 1.6) and
     `Papers.«arxiv-2304.06316».kCrankModCount_eventually_log_concave_pair` (Theorem 1.5).

## Main declarations

- `Papers.«arxiv-2304.06316».kCrankModCount_asymp_reduced`
- `Papers.«arxiv-2304.06316».kCrankModCount_asymp_prime`
- `Papers.«arxiv-2304.06316».exists_abs_kCrankModCount_sub_div_le`
- `Papers.«arxiv-2304.06316».kCrankModCount_isEquivalent_coloredPartitionCount`
- `Papers.«arxiv-2304.06316».kCrankModCount_isEquivalent_asymp`
- `Papers.«arxiv-2304.06316».kCrankModCount_eventually_log_subadd`
- `Papers.«arxiv-2304.06316».kCrankModCount_eventually_log_concave`
- `Papers.«arxiv-2304.06316».kCrankModCount_eventually_log_concave_pair`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Theorem `\ref{asym-M}` (`L224–240`): `kCrankModCount_asymp_reduced`,
    `kCrankModCount_asymp_prime`.
  - Theorem `\ref{c-asym}` (`L243–249`): `exists_abs_kCrankModCount_sub_div_le`,
    `kCrankModCount_isEquivalent_coloredPartitionCount`, `kCrankModCount_isEquivalent_asymp`.
  - Theorem `\ref{addi}` (`L261–267`): `kCrankModCount_eventually_log_subadd`.
  - Theorem `\ref{ineq-concave}` (`L269–275`): `kCrankModCount_eventually_log_concave_pair`.
  - Corollary (`L278–283`): `kCrankModCount_eventually_log_concave`.

## Formalization notes

In `main.tex` (`\eqref{eq-asym-M}`, `L227–238`), Proposition `\ref{asym}` is substituted directly at
`(\beta, c)` for all `1 ≤ \beta < c`; for composite odd `c` with `\gcd(\beta, c) > 1`, the
parameters must be reduced to `(\beta / \gcd(\beta, c), c / \gcd(\beta, c))` so that the angle
fractions are in lowest terms. `kCrankModCount_asymp_reduced` states the sharp reduced formula for
all odd `c`, and `kCrankModCount_asymp_prime` recovers `\eqref{eq-asym-M}` verbatim for odd prime
`c`.
-/

public section

namespace Papers.arxiv_2304_06316

open Asymptotics Combinatorics Complex Filter Finset
open scoped BigOperators Nat Real Topology

/-! ### 1. Reduced-Fraction Helper and Theorem 1.1 (`\label{asym-M}`) -/

private lemma reduced_beta_Ico_props {β c : ℕ} (hodd : Odd c) (hβ1 : 1 ≤ β) (hβc : β < c) :
    let g := Nat.gcd β c
    let β₁ := β / g
    let c₁ := c / g
    0 < g ∧ 1 ≤ β₁ ∧ β₁ < c₁ ∧ Nat.Coprime β₁ c₁ ∧ Odd c₁ ∧ 3 ≤ c₁ ∧ c₁ ≤ c ∧
      (β : ℝ) / (c : ℝ) = (β₁ : ℝ) / (c₁ : ℝ) := by
  intro g β₁ c₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c hβ1
  have hβ_eq : β₁ * g = β := Nat.div_mul_cancel (Nat.gcd_dvd_left β c)
  have hc_eq : c₁ * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
  have hβ₁_pos : 1 ≤ β₁ := Nat.div_pos (Nat.le_of_dvd hβ1 (Nat.gcd_dvd_left β c)) hg_pos
  have hβ₁_lt : β₁ < c₁ := by
    by_contra hle
    push Not at hle
    have : c ≤ β := by rw [← hβ_eq, ← hc_eq]; exact Nat.mul_le_mul_right g hle
    omega
  have hc₁_odd : Odd c₁ := (Nat.odd_mul.mp (hc_eq.symm ▸ hodd)).1
  have hc₁_ge3 : 3 ≤ c₁ := by obtain ⟨m, hm⟩ := hc₁_odd; omega
  have hratio : (β : ℝ) / (c : ℝ) = (β₁ : ℝ) / (c₁ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hβR : (β : ℝ) = (β₁ : ℝ) * (g : ℝ) := by exact_mod_cast hβ_eq.symm
    have hcR : (c : ℝ) = (c₁ : ℝ) * (g : ℝ) := by exact_mod_cast hc_eq.symm
    rw [hβR, hcR, mul_div_mul_right _ _ hgR]
  exact ⟨hg_pos, hβ₁_pos, hβ₁_lt, Nat.coprime_div_gcd_div_gcd hg_pos, hc₁_odd, hc₁_ge3,
    Nat.div_le_self c g, hratio⟩

private lemma exists_kCrankModCount_asymp_bound {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ‖(kCrankModCount k a c n : ℂ) -
          ((∑' p : ℕ, coloredPartitionRademacherTerm k n p) +
            ∑ β ∈ Finset.Ico 1 c,
              Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
                (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n +
                  rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n)) /
            (c : ℂ)‖ ≤
        C * (n : ℝ) ^ ε := by
  have hc : 0 < c := hodd.pos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hbound_beta : ∀ β ∈ Finset.Ico 1 c,
      ∃ Cβ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        ‖kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n -
            (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n +
              rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n)‖ ≤
          Cβ * (n : ℝ) ^ ε := fun β hβ ↦ by
    rcases Finset.mem_Ico.mp hβ with ⟨hβ1, hβc⟩
    obtain ⟨_, hβ₁_pos, hβ₁_lt, hcop₁, hc₁_odd, _, _, hratio⟩ :=
      reduced_beta_Ico_props hodd hβ1 hβc
    obtain ⟨Cβ, hCβ, hbd⟩ := kCrankRootCoeff_asymp_bound hk1 hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop₁ hε
    exact ⟨Cβ, hCβ, fun n hn ↦ by rw [hratio]; exact hbd n hn⟩
  choose Cβ hCβ_pos hCβ_bd using hbound_beta
  let C : ℝ := (∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Cβ β hβ else 0) /
    (c : ℝ) + 1
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Cβ β hβ else 0 :=
      Finset.sum_nonneg fun β hβ ↦ by
        simp only [hβ, ↓reduceDIte]
        exact (hCβ_pos β hβ).le
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hdiff : (kCrankModCount k a c n : ℂ) -
      ((∑' p : ℕ, coloredPartitionRademacherTerm k n p) +
        ∑ β ∈ Finset.Ico 1 c,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n +
              rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n)) / (c : ℂ) =
      (∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          (kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n -
            (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n +
              rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n))) / (c : ℂ) := by
    rw [kCrankModCount_eq_sum_kCrankRootCoeff k a hc n,
      coloredPartitionCount_eq_tsum_rademacher hk1 hk12 hn, ← sub_div, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hdiff, norm_div, Complex.norm_natCast]
  have hsum_le : ‖∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          (kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n -
            (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n +
              rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n))‖ ≤
      (∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Cβ β hβ else 0) * (n : ℝ) ^ ε := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
    simp only [hβ, ↓reduceDIte]
    rw [norm_mul,
      show -2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ) =
        (((-2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hCβ_bd β hβ n hn
  calc
    ‖∑ β ∈ Finset.Ico 1 c, _‖ / (c : ℝ)
      ≤ ((∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Cβ β hβ else 0) * (n : ℝ) ^ ε) /
          (c : ℝ) := div_le_div_of_nonneg_right hsum_le hc_pos.le
    _ = ((∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Cβ β hβ else 0) / (c : ℝ)) *
          (n : ℝ) ^ ε := by ring
    _ ≤ C * (n : ℝ) ^ ε := by
        gcongr; dsimp only [C]; linarith

/-- Theorem 1.1 (`\label{asym-M}`, `main.tex:224–240`, reduced form for arbitrary odd `c`):
asymptotic Rademacher--Bessel expansion of $M_k(a, c; n)$ with $O(n^\varepsilon)$ error for all
`1 ≤ k ≤ 12`, odd `c`, `a : ℤ` (in particular any coprime `0 < a < c`), and `ε > 0`. -/
theorem kCrankModCount_asymp_reduced {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦
      (kCrankModCount k a c n : ℂ) -
        ((∑' p : ℕ, coloredPartitionRademacherTerm k n p) +
          ∑ β ∈ Finset.Ico 1 c,
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
              (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n +
                rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n)) /
          (c : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ε := by
  obtain ⟨C, _, hbd⟩ := exists_kCrankModCount_asymp_bound hk1 hk12 hodd a hε
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ε)]
  exact hbd n hn

/-- Verbatim Theorem 1.1 (`\label{asym-M}`, `\eqref{eq-asym-M}`, `main.tex:224–240`) for odd prime
`c`: explicit Rademacher--Bessel expansion of $M_k(a, c; n)$ with $O(n^\varepsilon)$ error for all
`a : ℤ` (in particular any coprime `0 < a < c`). -/
theorem kCrankModCount_asymp_prime {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hc_prime : Nat.Prime c) (hodd : Odd c) (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦
      (kCrankModCount k a c n : ℂ) -
        (((2 * Real.pi / (c : ℝ) *
            ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
            ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
          (∑' p : ℕ,
            (sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
              (Real.besselI ((k : ℝ) / 2 + 1)
                (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
                  Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ)) +
        (1 / (c : ℂ)) *
          ∑ β ∈ Finset.Ico 1 c,
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
              (2 * Real.pi * Complex.I *
                  ((((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
                  (sumB (β : ℤ) c p k (-n) 0 / (p : ℂ)) *
                    (Real.besselI ((k : ℝ) / 2)
                      (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
                        (6 * (p : ℝ))) : ℂ) +
              ((4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
                  Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) /
                  (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
                  ((∑ r ∈ (Finset.range (k * c + 1)).filter
                      (fun r ↦ 0 < deltaPlus (β : ℤ) c p r k),
                      ((deltaPlus (β : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                        sumD (β : ℤ) c p k (-n) (mPlus (β : ℤ) c p r) / (p : ℂ) *
                        (Real.besselI ((k : ℝ) / 2)
                          (Real.pi / (p : ℝ) * Real.sqrt
                            (2 * deltaPlus (β : ℤ) c p r k *
                              (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) +
                   (∑ r ∈ (Finset.range (k * c + 1)).filter
                      (fun r ↦ 0 < deltaMinus (β : ℤ) c p r k),
                      ((deltaMinus (β : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                        sumD (β : ℤ) c p k (-n) (mMinus (β : ℤ) c p r) / (p : ℂ) *
                        (Real.besselI ((k : ℝ) / 2)
                          (Real.pi / (p : ℝ) * Real.sqrt
                            (2 * deltaMinus (β : ℤ) c p r k *
                              (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)))))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ε := by
  have hc : 0 < c := hc_prime.pos
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hred := kCrankModCount_asymp_reduced hk1 hk12 hodd a hε
  refine hred.congr' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  have hradem : (∑' p : ℕ, coloredPartitionRademacherTerm k n p) / (c : ℂ) =
      ((2 * Real.pi / (c : ℝ) *
          ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
        ∑' p : ℕ,
          (sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
            (Real.besselI ((k : ℝ) / 2 + 1)
              (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
                Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ) := by
    have hsumm : Summable (coloredPartitionRademacherTerm k n) :=
      (summable_norm_coloredPartitionRademacherTerm hk1 (by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
        have hk12R : (k : ℝ) ≤ 12 := mod_cast hk12
        linarith)).of_norm
    rw [hsumm.tsum_eq_zero_add, coloredPartitionRademacherTerm_zero_right, zero_add]
    have hterm : ∀ p : ℕ, coloredPartitionRademacherTerm k n (p + 1) =
        ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
            ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
          ((sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
            (Real.besselI ((k : ℝ) / 2 + 1)
              (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
                Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ)) := fun p ↦ by
      rw [coloredPartitionRademacherTerm_def, ite_eq_right (Nat.succ_ne_zero p), mul_assoc]
    simp_rw [hterm, tsum_mul_left]
    push_cast; field_simp [hcC]
  rw [add_div, hradem]
  congr 1
  rw [div_eq_mul_inv, mul_comm, one_div]
  congr 1
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rcases Finset.mem_Ico.mp hβ with ⟨hβ1, hβc⟩
  have hgcd : Nat.gcd β c = 1 := by
    rw [Nat.gcd_comm]
    exact (hc_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      absurd (Nat.le_of_dvd hβ1 hdvd) (by omega)).gcd_eq_one
  rw [hgcd, Nat.div_one, Nat.div_one, rootSigmaOneMain_eq_besselSum hk12 hn,
    rootSigmaTwoMain_eq_besselSum hk12 hn]

/-! ### 2. Exponential Dominance and Theorem 1.2 (`\label{c-asym}`) -/

private lemma norm_sumD_div_le_one (a : ℤ) (c p k : ℕ) (n m : ℤ) (hp : 1 ≤ p) :
    ‖sumD a c p k n m / (p : ℂ)‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [norm_div, Complex.norm_natCast, div_le_one hp_pos, sumD_def, norm_mul, norm_zpow, norm_neg,
    norm_one, one_zpow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ coprimeResidues p,
      ‖dedekindOmega (h : ℤ) p ^ k *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ = 1 := fun h _ ↦ by
    rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul,
      show 2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
        (((2 * Real.pi / (p : ℝ) *
          ((n : ℝ) * (h : ℝ) + (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, coprimeResidues_def]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)

private lemma norm_sumB_div_le {a c p k : ℕ} (hodd : Odd c) (hc3 : 3 ≤ c) (hp : 1 ≤ p)
    (hcp : c ∣ p) (hcop : Nat.Coprime a c) (n m : ℤ) :
    ‖sumB (a : ℤ) c p k n m / (p : ℂ)‖ ≤
      2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [norm_div, Complex.norm_natCast, sumB_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
    one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| ≤ 1 := Real.abs_sin_le_one _
  have hsum : ‖∑ h ∈ coprimeResidues p,
      (dedekindOmega (h : ℤ) p ^ k /
          (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
      ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_dedekindOmega, one_pow, Complex.norm_real,
      Real.norm_eq_abs, one_div,
      show -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ) =
        (((-Real.pi * (a : ℝ) ^ 2 * (reducedP1 p c : ℝ) *
          (modNegInv (h : ℤ) p : ℝ) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show 2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
        (((2 * Real.pi / (p : ℝ) *
          ((n : ℝ) * (h : ℝ) + (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have htot := sum_inv_abs_sin_modNegInv_le hodd hc3 hp hcp hcop
  have hden_pos : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) :=
    mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hlog_nn : 0 ≤ 1 + Real.log (((c : ℝ) - 1) / 2) := one_add_log_half_sub_nonneg hc3
  calc
    |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| * ‖∑ h ∈ coprimeResidues p, _‖ / (p : ℝ)
      ≤ 1 * (2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
          (Real.pi * (1 - Real.pi ^ 2 / 24))) / (p : ℝ) := by
        gcongr; exact hsum.trans htot
    _ = 2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
        field_simp [hp_pos.ne', hden_pos.ne']

private lemma exists_besselI_le_const_mul_exp {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 0 < x → |Real.besselI ν x| ≤ C * Real.exp x := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Real.exists_besselI_bounds (by linarith : (-1 : ℝ) < ν)
  refine ⟨c₂, hc₂, fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (Real.besselI_pos (by linarith) hx).le]
  have h1 : x ^ ν * (1 + x) ^ (-ν - 1 / 2) ≤ 1 := by
    have hpow : x ^ ν ≤ (1 + x) ^ ν := Real.rpow_le_rpow hx.le (by linarith) hν
    have h1x_pos : 0 < 1 + x := by linarith
    have hneg : (1 + x) ^ (-ν - 1 / 2) = (1 + x) ^ (-ν) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add h1x_pos]
    have hhalf : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc
      x ^ ν * (1 + x) ^ (-ν - 1 / 2)
        ≤ (1 + x) ^ ν * ((1 + x) ^ (-ν) * (1 + x) ^ (-(1 / 2 : ℝ))) := by
          rw [hneg]; gcongr
      _ = ((1 + x) ^ ν * (1 + x) ^ (-ν)) * (1 + x) ^ (-(1 / 2 : ℝ)) := by ring
      _ = (1 + x) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ 1 := hhalf
  calc
    Real.besselI ν x ≤ c₂ * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * Real.exp x := (hbd x hx).2
    _ = c₂ * (x ^ ν * (1 + x) ^ (-ν - 1 / 2)) * Real.exp x := by ring
    _ ≤ c₂ * 1 * Real.exp x := by gcongr
    _ = c₂ * Real.exp x := by ring

private lemma rpow_le_factorial_div_mul_exp {m : ℕ} {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) :
    x ^ m ≤ ((Nat.factorial m : ℝ) / η ^ m) * Real.exp (η * x) := by
  have hterm : (η * x) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (η * x) := by
    have h := Real.sum_le_exp_of_nonneg (mul_nonneg hη.le hx) (m + 1)
    exact (Finset.single_le_sum
      (f := fun i : ℕ ↦ (η * x) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans h
  rw [mul_pow, div_le_iff₀ (by positivity)] at hterm
  have hηm : 0 < η ^ m := pow_pos hη m
  calc
    x ^ m = (η ^ m * x ^ m) / η ^ m := by field_simp [hηm.ne']
    _ ≤ (Real.exp (η * x) * (Nat.factorial m : ℝ)) / η ^ m :=
        div_le_div_of_nonneg_right hterm hηm.le
    _ = ((Nat.factorial m : ℝ) / η ^ m) * Real.exp (η * x) := by ring

private lemma deltaZero_lt_k_div {c k : ℕ} (hc3 : 3 ≤ c) :
    deltaZero c k < (k : ℝ) / 24 := by
  rw [deltaZero_def]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
  have hdiff : (k : ℝ) / 24 - deltaZero c k = ((c : ℝ) - 1) / (2 * (c : ℝ) ^ 2) := by
    rw [deltaZero_def]; field_simp [hc_pos.ne']; ring
  have hpos : 0 < ((c : ℝ) - 1) / (2 * (c : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
  linarith [deltaZero_def c k]

private lemma deltaZero_mono_c {c₁ c₂ k : ℕ} (hc₁ : 3 ≤ c₁) (hle : c₁ ≤ c₂) :
    deltaZero c₁ k ≤ deltaZero c₂ k := by
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by positivity
  have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hleR : (c₁ : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hle
  have hdiff : deltaZero c₂ k - deltaZero c₁ k =
      ((c₂ : ℝ) - (c₁ : ℝ)) * ((c₂ : ℝ) * (c₁ : ℝ) - (c₂ : ℝ) - (c₁ : ℝ)) /
        (2 * (c₂ : ℝ) ^ 2 * (c₁ : ℝ) ^ 2) := by
    rw [deltaZero_def, deltaZero_def]; field_simp [hc₁_pos.ne', hc₂_pos.ne']; ring
  have hquad : 0 ≤ (c₂ : ℝ) * (c₁ : ℝ) - (c₂ : ℝ) - (c₁ : ℝ) := by nlinarith
  have hnn : 0 ≤ deltaZero c₂ k - deltaZero c₁ k := by
    rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) hquad) (by positivity)
  linarith

/-- Exponential dominance of $p_k(n) / c$ over the non-trivial root-of-unity Fourier modes: for all
`1 ≤ k ≤ 12`, odd `c`, and `a : ℤ`, there exist `C > 0` and `η > 0` such that
`|M_k(a, c; n) - p_k(n) / c| ≤ C * exp((π √(2k/3) - η) √n)` for all `n ≥ 1`. -/
theorem exists_abs_kCrankModCount_sub_div_le {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |(kCrankModCount k a c n : ℝ) - (coloredPartitionCount k n : ℝ) / (c : ℝ)| ≤
        C * Real.exp ((Real.pi * Real.sqrt (2 * (k : ℝ) / 3) - η) * Real.sqrt (n : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with rfl | hc_gt1
  · refine ⟨1, one_pos, 1, one_pos, fun n _ ↦ ?_⟩
    have heqC : (kCrankModCount k a 1 n : ℂ) = (coloredPartitionCount k n : ℂ) := by
      rw [kCrankModCount_eq_sum_kCrankRootCoeff k a one_pos n]
      simp
    have heqZ : kCrankModCount k a 1 n = (coloredPartitionCount k n : ℤ) := by
      exact_mod_cast heqC
    have heqR : (kCrankModCount k a 1 n : ℝ) = (coloredPartitionCount k n : ℝ) := by
      exact_mod_cast heqZ
    rw [heqR, Nat.cast_one, div_one, sub_self, abs_zero]
    positivity
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
  have hc : 0 < c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set α_main : ℝ := Real.pi * Real.sqrt (2 * (k : ℝ) / 3)
  have hα_main_pos : 0 < α_main := by dsimp [α_main]; positivity
  set d₀ : ℝ := max 0 (deltaZero c k)
  have hd₀_lt : d₀ < (k : ℝ) / 24 := max_lt (by positivity) (deltaZero_lt_k_div hc3)
  set α₂ : ℝ := Real.pi * Real.sqrt (16 * d₀)
  have hα₂_lt : α₂ < α_main := by
    dsimp [α₂, α_main]
    refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) Real.pi_pos
    linarith
  set α_sub : ℝ := max (α_main / 3) α₂
  have hα_sub_lt : α_sub < α_main := max_lt (by linarith) hα₂_lt
  have hα_sub_nn : 0 ≤ α_sub := le_trans (by positivity) (le_max_left _ _)
  set η : ℝ := (α_main - α_sub) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hα_split : α_sub + η = α_main - η := by dsimp [η]; ring
  obtain ⟨C_bes, hC_bes, hbes_bd⟩ := exists_besselI_le_const_mul_exp (ν := (k : ℝ) / 2)
    (by positivity)
  have hmode : ∀ β ∈ Finset.Ico 1 c, ∃ Kβ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ‖kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n‖ ≤
        Kβ * Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := fun β hβ ↦ by
    rcases Finset.mem_Ico.mp hβ with ⟨hβ1, hβc⟩
    obtain ⟨_, hβ₁_pos, hβ₁_lt, hcop₁, hc₁_odd, hc₁_ge3, hc₁_le, hratio⟩ :=
      reduced_beta_Ico_props hodd hβ1 hβc
    set β₁ := β / Nat.gcd β c
    set c₁ := c / Nat.gcd β c
    obtain ⟨C_err, hC_err, herr_bd⟩ :=
      kCrankRootCoeff_asymp_bound hk1 hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop₁ zero_lt_one
    let C_B : ℝ := 2 * (1 + Real.log (((c₁ : ℝ) - 1) / 2)) /
      (Real.pi * (1 - Real.pi ^ 2 / 24))
    have hC_B_nn : 0 ≤ C_B := by
      have := one_add_log_half_sub_nonneg hc₁_ge3
      have := one_sub_pi_sq_div_24_pos
      dsimp [C_B]; positivity
    let K₁ : ℝ := 2 * Real.pi * C_B * C_bes
    let K₂ : ℝ := 8 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * ((k * c₁ + 1 : ℕ) : ℝ) * C_bes
    let Kβ : ℝ := (K₁ + K₂) * (1 / η) + C_err * (2 / η ^ 2) + 1
    have hKβ_pos : 0 < Kβ := by dsimp [Kβ, K₁, K₂]; positivity
    refine ⟨Kβ, hKβ_pos, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h24nk_ge : (12 : ℝ) ≤ 24 * (n : ℝ) - (k : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
      have : (k : ℝ) ≤ 12 := mod_cast hk12
      linarith
    have h24nk_pos : 0 < 24 * (n : ℝ) - (k : ℝ) := by linarith
    have hk_div_le : ((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by positivity)
      rw [div_le_one h24nk_pos]
      have : (k : ℝ) ≤ 12 := mod_cast hk12
      linarith
    have hk4_nn : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
    have hinv_24nk_le : (24 * (n : ℝ) - (k : ℝ)) ^ (-((k : ℝ) / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hcard_N : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n :
        Nat.sqrt n ^ 2 ≤ n))
    have hS1_bd : ‖rootSigmaOneMain k β₁ c₁ n‖ ≤
        K₁ * Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) := by
      rw [rootSigmaOneMain_eq_besselSum hk12 hn, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hterm : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p),
          ‖(sumB (β₁ : ℤ) c₁ p k (-n) 0 / (p : ℂ)) *
            (Real.besselI ((k : ℝ) / 2)
              (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
                (6 * (p : ℝ))) : ℂ)‖ ≤
            C_B * C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ)) := fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨hp1, _⟩, hc₁p⟩
        have hp3 : 3 ≤ p := le_trans hc₁_ge3 (Nat.le_of_dvd hp1 hc₁p)
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hx_pos : 0 < Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
            (6 * (p : ℝ)) := by positivity
        have hx_le : Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (p : ℝ)) ≤
            α_sub * Real.sqrt (n : ℝ) := by
          have hrad : Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) ≤
              6 * Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (n : ℝ) := by
            have h1 : (k : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ≤ 36 * (2 * (k : ℝ) / 3) * (n : ℝ) := by
              nlinarith
            calc
              Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ)))
                ≤ Real.sqrt (36 * (2 * (k : ℝ) / 3) * (n : ℝ)) := Real.sqrt_le_sqrt h1
              _ = Real.sqrt 36 * Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (n : ℝ) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
              _ = 6 * Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (n : ℝ) := by
                  rw [show Real.sqrt 36 = 6 by
                    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hdiv : Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (p : ℝ)) ≤
              (α_main / 3) * Real.sqrt (n : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have h2 : Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) ≤
                Real.pi * (6 * Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hrad Real.pi_pos.le
            have h3 : Real.pi * (6 * Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (n : ℝ)) =
                (α_main / 3) * Real.sqrt (n : ℝ) * (6 * 3) := by dsimp [α_main]; ring
            have h4 : (α_main / 3) * Real.sqrt (n : ℝ) * (6 * 3) ≤
                (α_main / 3) * Real.sqrt (n : ℝ) * (6 * (p : ℝ)) := by gcongr
            linarith
          exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := norm_sumB_div_le (k := k) hc₁_odd hc₁_ge3 hp1 hc₁p hcop₁ (-n) 0
        have h2 := (hbes_bd _ hx_pos).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_le) hC_bes.le)
        exact (mul_le_mul h1 h2 (abs_nonneg _) hC_B_nn).trans_eq (by ring)
      have hcard_le : (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p)).card : ℝ) ≤
          Real.sqrt (n : ℝ) := by
        have h1 : ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p)).card ≤ Nat.sqrt n :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact (by exact_mod_cast h1 : _ ≤ (Nat.sqrt n : ℝ)).trans hcard_N
      have hsum_le := (((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      calc
        2 * Real.pi * ((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) *
            ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p), _‖
          ≤ 2 * Real.pi * 1 * (Real.sqrt (n : ℝ) *
              (C_B * C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ)))) := by gcongr
        _ = K₁ * Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) := by dsimp [K₁]; ring
    have hS2_bd : ‖rootSigmaTwoMain k β₁ c₁ n‖ ≤
        K₂ * Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) := by
      rw [rootSigmaTwoMain_eq_besselSum hk12 hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpre_le : |4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
          Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) /
          (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)| ≤
          4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi := by
        rw [abs_div, abs_mul,
          abs_of_pos (by positivity : 0 < 4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi),
          abs_of_pos (Real.rpow_pos_of_pos h24nk_pos _), div_eq_mul_inv,
          ← Real.rpow_neg h24nk_pos.le]
        calc
          4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
              |Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ))| *
              (24 * (n : ℝ) - (k : ℝ)) ^ (-((k : ℝ) / 4))
            ≤ 4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * 1 * 1 := by
              gcongr; exact Real.abs_sin_le_one _
          _ = 4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi := by ring
      have hbranch_le : ∀ {p : ℕ} {δ : ℝ} {m : ℤ}, 1 ≤ p → 0 < δ → δ ≤ d₀ →
          ‖((δ ^ ((k : ℝ) / 4) : ℝ) : ℂ) * sumD (β₁ : ℤ) c₁ p k (-n) m / (p : ℂ) *
            (Real.besselI ((k : ℝ) / 2)
              (Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)‖ ≤
            C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ)) := fun {p δ m} hp1 hδ0 hδ_le ↦ by
        have hδ_pow : δ ^ ((k : ℝ) / 4) ≤ 1 :=
          Real.rpow_le_one hδ0.le (by
            have hk12R : (k : ℝ) ≤ 12 := mod_cast hk12
            linarith) (by positivity)
        have hx_pos : 0 < Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
          positivity
        have hx_le : Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
            α_sub * Real.sqrt (n : ℝ) := by
          have hp1R : (1 : ℝ) ≤ (p : ℝ) := mod_cast hp1
          have hdiv : Real.pi / (p : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hp1R
          have hrad : Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
              Real.sqrt (16 * d₀) * Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt (by nlinarith)
          have hle2 : Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
              α₂ * Real.sqrt (n : ℝ) := by
            dsimp [α₂]
            calc
              Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3)
                ≤ Real.pi * (Real.sqrt (16 * d₀) * Real.sqrt (n : ℝ)) :=
                  mul_le_mul hdiv hrad (Real.sqrt_nonneg _) Real.pi_pos.le
              _ = Real.pi * Real.sqrt (16 * d₀) * Real.sqrt (n : ℝ) := by ring
          exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        rw [mul_div_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hδ0 _)]
        have hD := norm_sumD_div_le_one (β₁ : ℤ) c₁ p k (-n) m hp1
        have hB := (hbes_bd _ hx_pos).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_le) hC_bes.le)
        calc
          δ ^ ((k : ℝ) / 4) * ‖sumD (β₁ : ℤ) c₁ p k (-n) m / (p : ℂ)‖ *
              |Real.besselI ((k : ℝ) / 2) _|
            ≤ 1 * 1 * (C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ))) := by gcongr
          _ = C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ)) := by ring
      have hp_term : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
          ‖(∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r k),
              ((deltaPlus (β₁ : ℤ) c₁ p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                sumD (β₁ : ℤ) c₁ p k (-n) (mPlus (β₁ : ℤ) c₁ p r) / (p : ℂ) *
                (Real.besselI ((k : ℝ) / 2)
                  (Real.pi / (p : ℝ) * Real.sqrt
                    (2 * deltaPlus (β₁ : ℤ) c₁ p r k *
                      (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) +
           (∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r k),
              ((deltaMinus (β₁ : ℤ) c₁ p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                sumD (β₁ : ℤ) c₁ p k (-n) (mMinus (β₁ : ℤ) c₁ p r) / (p : ℂ) *
                (Real.besselI ((k : ℝ) / 2)
                  (Real.pi / (p : ℝ) * Real.sqrt
                    (2 * deltaMinus (β₁ : ℤ) c₁ p r k *
                      (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ))‖ ≤
            2 * ((k * c₁ + 1 : ℕ) : ℝ) * (C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ))) :=
        fun p hp ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          rcases hp with ⟨⟨hp1, _⟩, hndvd⟩
          have hc₁_pos : 0 < c₁ := by omega
          have hcopZ : Int.gcd (β₁ : ℤ) c₁ = 1 := by simpa using hcop₁.gcd_eq_one
          obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt hc₁_pos hndvd hcopZ
          have hc1_le : reducedC1 p c₁ ≤ c₁ := (reducedC1_pos_and_le hc₁_pos).2
          have hdz_le : deltaZero c₁ k ≤ d₀ :=
            (deltaZero_mono_c hc₁_ge3 hc₁_le).trans (le_max_right _ _)
          have hcard_plus : (((Finset.range (k * c₁ + 1)).filter
                (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r k)).card : ℝ) ≤
              ((k * c₁ + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          have hcard_minus : (((Finset.range (k * c₁ + 1)).filter
                (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r k)).card : ℝ) ≤
              ((k * c₁ + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          have hplus := (((norm_sum_le _ _).trans
            (Finset.sum_le_sum (s := (Finset.range (k * c₁ + 1)).filter
              (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r k)) fun r hr ↦ hbranch_le hp1
                (Finset.mem_filter.mp hr).2 ((deltaPlus_le_deltaZero hl_pos hl_lt hc1_le).trans
                  hdz_le) (m := mPlus (β₁ : ℤ) c₁ p r))).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            (mul_le_mul_of_nonneg_right hcard_plus (by positivity))
          have hminus := (((norm_sum_le _ _).trans
            (Finset.sum_le_sum (s := (Finset.range (k * c₁ + 1)).filter
              (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r k)) fun r hr ↦ hbranch_le hp1
                (Finset.mem_filter.mp hr).2 ((deltaMinus_lt_deltaZero hl_pos hl_lt hc1_le).le.trans
                  hdz_le) (m := mMinus (β₁ : ℤ) c₁ p r))).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            (mul_le_mul_of_nonneg_right hcard_minus (by positivity))
          exact (norm_add_le _ _).trans (by linarith)
      have hcard_le : (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)).card : ℝ) ≤
          Real.sqrt (n : ℝ) := by
        have h1 : ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)).card ≤ Nat.sqrt n :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact (by exact_mod_cast h1 : _ ≤ (Nat.sqrt n : ℝ)).trans hcard_N
      have hsum_le := (((norm_sum_le _ _).trans (Finset.sum_le_sum hp_term)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      calc
        |4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) /
            (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)| *
            ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), _‖
          ≤ (4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi) *
              (Real.sqrt (n : ℝ) * (2 * ((k * c₁ + 1 : ℕ) : ℝ) *
                (C_bes * Real.exp (α_sub * Real.sqrt (n : ℝ))))) :=
            mul_le_mul hpre_le hsum_le (norm_nonneg _) (by positivity)
        _ = K₂ * Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) := by dsimp [K₂]; ring
    have hsqrt_abs : Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) ≤
        (1 / η) * Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by
      have h1 := rpow_le_factorial_div_mul_exp (m := 1) hη_pos (Real.sqrt_nonneg (n : ℝ))
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
      calc
        Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ))
          ≤ ((1 / η) * Real.exp (η * Real.sqrt (n : ℝ))) * Real.exp (α_sub * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (1 / η) * Real.exp ((α_sub + η) * Real.sqrt (n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = (1 / η) * Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by rw [hα_split]
    have hn_abs : (n : ℝ) ≤ (2 / η ^ 2) * Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by
      have h1 := rpow_le_factorial_div_mul_exp (m := 2) hη_pos (Real.sqrt_nonneg (n : ℝ))
      rw [Real.sq_sqrt hn_pos.le, show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at h1
      have hexp_le : Real.exp (η * Real.sqrt (n : ℝ)) ≤
          Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        rw [← hα_split]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hdecomp_tri : ‖kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n‖ ≤
        ‖rootSigmaOneMain k β₁ c₁ n‖ + ‖rootSigmaTwoMain k β₁ c₁ n‖ +
          ‖kCrankRootCoeff k ((β₁ : ℝ) / (c₁ : ℝ)) n -
            (rootSigmaOneMain k β₁ c₁ n + rootSigmaTwoMain k β₁ c₁ n)‖ := by
      rw [hratio]
      have h := norm_add_le (rootSigmaOneMain k β₁ c₁ n + rootSigmaTwoMain k β₁ c₁ n)
        (kCrankRootCoeff k ((β₁ : ℝ) / (c₁ : ℝ)) n -
          (rootSigmaOneMain k β₁ c₁ n + rootSigmaTwoMain k β₁ c₁ n))
      rw [add_sub_cancel] at h
      linarith [norm_add_le (rootSigmaOneMain k β₁ c₁ n) (rootSigmaTwoMain k β₁ c₁ n)]
    have herr_n := herr_bd n hn
    rw [Real.rpow_one] at herr_n
    calc
      ‖kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n‖
        ≤ K₁ * Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) +
            K₂ * Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ)) +
            C_err * (n : ℝ) := by linarith
      _ = (K₁ + K₂) * (Real.sqrt (n : ℝ) * Real.exp (α_sub * Real.sqrt (n : ℝ))) +
            C_err * (n : ℝ) := by ring
      _ ≤ (K₁ + K₂) * ((1 / η) * Real.exp ((α_main - η) * Real.sqrt (n : ℝ))) +
            C_err * ((2 / η ^ 2) * Real.exp ((α_main - η) * Real.sqrt (n : ℝ))) := by
          have hK12 : 0 ≤ K₁ + K₂ := by dsimp [K₁, K₂]; positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hsqrt_abs hK12)
            (mul_le_mul_of_nonneg_left hn_abs hC_err.le)
      _ = ((K₁ + K₂) * (1 / η) + C_err * (2 / η ^ 2)) *
            Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ Kβ * Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by
          gcongr; dsimp [Kβ]; linarith
  choose Kβ hKβ_pos hKβ_bd using hmode
  let C : ℝ := (∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Kβ β hβ else 0) /
    (c : ℝ) + 1
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Kβ β hβ else 0 :=
      Finset.sum_nonneg fun β hβ ↦ by
        simp only [hβ, ↓reduceDIte]
        exact (hKβ_pos β hβ).le
    dsimp [C]; positivity
  refine ⟨C, hC_pos, η, hη_pos, fun n hn ↦ ?_⟩
  have hcast : |(kCrankModCount k a c n : ℝ) - (coloredPartitionCount k n : ℝ) / (c : ℝ)| =
      ‖(kCrankModCount k a c n : ℂ) - (coloredPartitionCount k n : ℂ) / (c : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl
  have hdiff : (kCrankModCount k a c n : ℂ) - (coloredPartitionCount k n : ℂ) / (c : ℂ) =
      (∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n) / (c : ℂ) := by
    rw [kCrankModCount_eq_sum_kCrankRootCoeff k a hc n, add_div, add_sub_cancel_left]
  rw [hcast, hdiff, norm_div, Complex.norm_natCast]
  have hsum_le : ‖∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n‖ ≤
      (∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Kβ β hβ else 0) *
        Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
    simp only [hβ, ↓reduceDIte]
    rw [norm_mul,
      show -2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ) =
        (((-2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hKβ_bd β hβ n hn
  calc
    ‖∑ β ∈ Finset.Ico 1 c, _‖ / (c : ℝ)
      ≤ ((∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Kβ β hβ else 0) *
          Real.exp ((α_main - η) * Real.sqrt (n : ℝ))) / (c : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hc_pos.le
    _ = ((∑ β ∈ Finset.Ico 1 c, if hβ : β ∈ Finset.Ico 1 c then Kβ β hβ else 0) / (c : ℝ)) *
          Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by ring
    _ ≤ C * Real.exp ((α_main - η) * Real.sqrt (n : ℝ)) := by gcongr; dsimp [C]; linarith

private lemma tendsto_rpow_mul_exp_neg_sqrt {p η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-η * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil (max 0 (2 * p)) + 1
  have hm_ge : 2 * p + 1 ≤ (m : ℝ) := by
    have h1 : max 0 (2 * p) ≤ (Nat.ceil (max 0 (2 * p)) : ℝ) := Nat.le_ceil _
    have h2 : 2 * p ≤ max 0 (2 * p) := le_max_right _ _
    dsimp [m]; push_cast; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((Nat.factorial m : ℝ) / η ^ m) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp := rpow_le_factorial_div_mul_exp (m := m) hη (Real.sqrt_nonneg (n : ℝ))
  have hsq_pow : Real.sqrt (n : ℝ) ^ m = (n : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hexp_inv : Real.exp (-η * Real.sqrt (n : ℝ)) ≤
      ((Nat.factorial m : ℝ) / η ^ m) * (n : ℝ) ^ (-((m : ℝ) / 2)) := by
    rw [neg_mul, Real.exp_neg, Real.rpow_neg hn_pos.le, ← hsq_pow]
    have hsq_pos : 0 < Real.sqrt (n : ℝ) ^ m := pow_pos (Real.sqrt_pos.mpr hn_pos) m
    have h1 : (Real.exp (η * Real.sqrt (n : ℝ)))⁻¹ ≤
        ((Nat.factorial m : ℝ) / η ^ m) * (Real.sqrt (n : ℝ) ^ m)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hexp
        (mul_nonneg (inv_nonneg.mpr (Real.exp_pos (η * Real.sqrt (n : ℝ))).le)
          (inv_nonneg.mpr hsq_pos.le))
      have hL : Real.sqrt (n : ℝ) ^ m *
            ((Real.exp (η * Real.sqrt (n : ℝ)))⁻¹ * (Real.sqrt (n : ℝ) ^ m)⁻¹) =
          (Real.exp (η * Real.sqrt (n : ℝ)))⁻¹ := by
        field_simp [hsq_pos.ne', (Real.exp_pos _).ne']
      have hR : ((Nat.factorial m : ℝ) / η ^ m) * Real.exp (η * Real.sqrt (n : ℝ)) *
            ((Real.exp (η * Real.sqrt (n : ℝ)))⁻¹ * (Real.sqrt (n : ℝ) ^ m)⁻¹) =
          ((Nat.factorial m : ℝ) / η ^ m) * (Real.sqrt (n : ℝ) ^ m)⁻¹ := by
        field_simp [hsq_pos.ne', (Real.exp_pos _).ne']
      linarith
    exact h1
  calc
    (n : ℝ) ^ p * Real.exp (-η * Real.sqrt (n : ℝ))
      ≤ (n : ℝ) ^ p * (((Nat.factorial m : ℝ) / η ^ m) * (n : ℝ) ^ (-((m : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = ((Nat.factorial m : ℝ) / η ^ m) * ((n : ℝ) ^ p * (n : ℝ) ^ (-((m : ℝ) / 2))) := by ring
    _ = ((Nat.factorial m : ℝ) / η ^ m) * (n : ℝ) ^ (p - (m : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    _ ≤ ((Nat.factorial m : ℝ) / η ^ m) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (by positivity)
    _ = ((Nat.factorial m : ℝ) / η ^ m) / Real.sqrt (n : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]

/-- Theorem 1.2 (`\label{c-asym}`, first equivalence, `main.tex:243–249`):
$M_k(a, c; n) \sim p_k(n) / c$ as $n \to \infty$ for `1 ≤ k ≤ 12`, odd `c`, and `a : ℤ`
(in particular any coprime `0 < a < c`). -/
theorem kCrankModCount_isEquivalent_coloredPartitionCount {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) :
    (fun n : ℕ ↦ (kCrankModCount k a c n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (coloredPartitionCount k n : ℝ) / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hodd.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨C_dom, hC_dom, η, hη, hdom⟩ :=
    exists_abs_kCrankModCount_sub_div_le hk1 hk12 hodd a
  obtain ⟨C_pk, _, hpk_bd⟩ := coloredPartitionCount_asymp_one_div_sqrt hk1 hk12
  let M : ℕ → ℝ := fun n ↦
    2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))
  let c_pre : ℝ := 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 : ℝ) ^ (-(3 + (k : ℝ)) / 4)
  have hc_pre_pos : 0 < c_pre := by dsimp [c_pre]; positivity
  refine isEquivalent_of_tendsto_one ?_
  have hlim_zero : Tendsto (fun n : ℕ ↦
      (2 * (c : ℝ) * C_dom / c_pre) *
        ((n : ℝ) ^ ((3 + (k : ℝ)) / 4) * Real.exp (-η * Real.sqrt (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_sqrt (p := (3 + (k : ℝ)) / 4) hη).const_mul
        (2 * (c : ℝ) * C_dom / c_pre)
  have hsub : Tendsto (fun n : ℕ ↦
      (kCrankModCount k a c n : ℝ) / ((coloredPartitionCount k n : ℝ) / (c : ℝ)) - 1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim_zero
    have hN_pk : ∀ᶠ n : ℕ in atTop, C_pk / Real.sqrt (n : ℝ) ≤ 1 / 2 :=
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 1, hN_pk] with n hn hhalf
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hM_eq : M n = c_pre * (n : ℝ) ^ (-((3 + (k : ℝ)) / 4)) *
        Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (n : ℝ)) := by
      dsimp [M, c_pre]
      rw [Real.mul_rpow (by norm_num) hn_pos.le, neg_div,
        show 2 * (k : ℝ) * (n : ℝ) / 3 = (2 * (k : ℝ) / 3) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity), ← mul_assoc Real.pi]
      ring
    have hM_pos : 0 < M n := by rw [hM_eq]; positivity
    have hpk_ge : M n / 2 ≤ (coloredPartitionCount k n : ℝ) := by
      have h1 := (abs_sub_le_iff.mp ((hpk_bd n hn).trans hhalf)).2
      have h2 : 1 / 2 ≤ (coloredPartitionCount k n : ℝ) / M n := by linarith
      rw [le_div_iff₀ hM_pos] at h2
      linarith
    have hpk_pos : 0 < (coloredPartitionCount k n : ℝ) := lt_of_lt_of_le (by positivity) hpk_ge
    have hden_pos : 0 < (coloredPartitionCount k n : ℝ) / (c : ℝ) := div_pos hpk_pos hc_pos
    rw [Real.norm_eq_abs, show (kCrankModCount k a c n : ℝ) /
          ((coloredPartitionCount k n : ℝ) / (c : ℝ)) - 1 =
        ((kCrankModCount k a c n : ℝ) - (coloredPartitionCount k n : ℝ) / (c : ℝ)) /
          ((coloredPartitionCount k n : ℝ) / (c : ℝ)) by field_simp [hden_pos.ne'],
      abs_div, abs_of_pos hden_pos]
    have hden_ge : M n / (2 * (c : ℝ)) ≤ (coloredPartitionCount k n : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hc_pos]; nlinarith
    calc
      |(kCrankModCount k a c n : ℝ) - (coloredPartitionCount k n : ℝ) / (c : ℝ)| /
          ((coloredPartitionCount k n : ℝ) / (c : ℝ))
        ≤ (C_dom * Real.exp ((Real.pi * Real.sqrt (2 * (k : ℝ) / 3) - η) * Real.sqrt (n : ℝ))) /
            (M n / (2 * (c : ℝ))) :=
          div_le_div₀ (by positivity) (hdom n hn) (by positivity) hden_ge
      _ = (2 * (c : ℝ) * C_dom / c_pre) *
            ((n : ℝ) ^ ((3 + (k : ℝ)) / 4) * Real.exp (-η * Real.sqrt (n : ℝ))) := by
          rw [hM_eq, sub_mul, Real.exp_sub, Real.rpow_neg hn_pos.le, neg_mul, Real.exp_neg]
          field_simp [hc_pre_pos.ne', (Real.exp_pos _).ne',
            (Real.rpow_pos_of_pos hn_pos _).ne']
  convert hsub.add (tendsto_const_nhds (x := (1 : ℝ))) using 1
  · ext n; simp
  · norm_num

/-- Theorem 1.2 (`\label{c-asym}`, second equivalence, `main.tex:243–249`):
explicit Hardy--Ramanujan--Rademacher asymptotic formula for $M_k(a, c; n)$ as $n \to \infty$
for `1 ≤ k ≤ 12`, odd `c`, and `a : ℤ` (in particular any coprime `0 < a < c`). -/
theorem kCrankModCount_isEquivalent_asymp {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) :
    (fun n : ℕ ↦ (kCrankModCount k a c n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (2 / (c : ℝ)) * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
          (8 * (n : ℝ)) ^ (-((3 + (k : ℝ)) / 4)) *
          Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))) := by
  have h1 := kCrankModCount_isEquivalent_coloredPartitionCount hk1 hk12 hodd a
  have h2 := Asymptotics.IsEquivalent.mul (coloredPartitionCount_isEquivalent hk1 hk12)
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (c : ℝ)⁻¹))
  refine h1.trans
    ((h2.congr_left (Eventually.of_forall fun n ↦ by simp [div_eq_mul_inv])).congr_right
      (Eventually.of_forall fun n ↦ ?_))
  dsimp only [Pi.mul_apply]
  rw [neg_div]; ring

/-! ### 3. Theorem 1.4 (`\label{addi}`): Asymptotic Strict Log-Subadditivity -/

private lemma sqrt_add_sqrt_sub_sqrt_add_ge {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (1 / 2 : ℝ) * Real.sqrt y ≤ Real.sqrt x + Real.sqrt y - Real.sqrt (x + y) := by
  have hx : 0 ≤ x := le_trans hy hyx
  have h1 : Real.sqrt (x + y) ≤ Real.sqrt x + (1 / 2 : ℝ) * Real.sqrt y := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq_xy : y ≤ Real.sqrt x * Real.sqrt y := by
      rw [← Real.sqrt_mul hx]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hring : (Real.sqrt x + (1 / 2 : ℝ) * Real.sqrt y) ^ 2 =
        x + Real.sqrt x * Real.sqrt y + (1 / 4 : ℝ) * y := by
      rw [add_sq, Real.sq_sqrt hx, mul_pow, Real.sq_sqrt hy]; ring
    linarith
  linarith

/-- Theorem 1.4 (`\label{addi}`, `main.tex:261–267`): for `1 ≤ k ≤ 12`, odd `c`, and `a : ℤ`
(in particular any coprime `0 < a < c`), $M_k(a, c; n_1) M_k(a, c; n_2) > M_k(a, c; n_1 + n_2)$
for all sufficiently large $n_1, n_2$. -/
theorem kCrankModCount_eventually_log_subadd {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) :
    ∃ N : ℕ, ∀ n₁ n₂ : ℕ, N ≤ n₁ → N ≤ n₂ →
      kCrankModCount k a c n₁ * kCrankModCount k a c n₂ >
        kCrankModCount k a c (n₁ + n₂) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hodd.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let A : ℝ := (2 / (c : ℝ)) * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
    (8 : ℝ) ^ (-((3 + (k : ℝ)) / 4))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let p_exp : ℝ := (3 + (k : ℝ)) / 4
  have hp_pos : 0 < p_exp := by dsimp [p_exp]; positivity
  let α : ℝ := Real.pi * Real.sqrt (2 * (k : ℝ) / 3)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let G : ℕ → ℝ := fun n ↦
    (2 / (c : ℝ)) * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
      (8 * (n : ℝ)) ^ (-((3 + (k : ℝ)) / 4)) *
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))
  have hG_eq : ∀ n : ℕ, 1 ≤ n →
      G n = A * (n : ℝ) ^ (-p_exp) * Real.exp (α * Real.sqrt (n : ℝ)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp [G, A, p_exp, α]
    rw [Real.mul_rpow (by norm_num) hn_pos.le,
      show 2 * (k : ℝ) * (n : ℝ) / 3 = (2 * (k : ℝ) / 3) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity), ← mul_assoc Real.pi]
    ring
  have heq := kCrankModCount_isEquivalent_asymp hk1 hk12 hodd a
  have hrat : Tendsto (fun n : ℕ ↦ (kCrankModCount k a c n : ℝ) / G n) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hG_eq n hn]; exact (by positivity : 0 < A * (n : ℝ) ^ (-p_exp) *
      Real.exp (α * Real.sqrt (n : ℝ))).ne'
  have hband : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * G n ≤ (kCrankModCount k a c n : ℝ) ∧
        (kCrankModCount k a c n : ℝ) ≤ (3 / 2 : ℝ) * G n := by
    have hmem := hrat.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 3 / 2))
    filter_upwards [eventually_ge_atTop 1, hmem] with n hn hI
    have hGn : 0 < G n := by rw [hG_eq n hn]; positivity
    exact ⟨by linarith [(lt_div_iff₀ hGn).mp hI.1], by linarith [(div_lt_iff₀ hGn).mp hI.2]⟩
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ p_exp * Real.exp (-(α / 2) * Real.sqrt (n : ℝ)) < A / 6 :=
    (tendsto_rpow_mul_exp_neg_sqrt (p := p_exp) (half_pos hα_pos)).eventually
      (Iio_mem_nhds (by positivity : 0 < A / 6))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and (hband.and hsmall))
  refine ⟨N, fun n₁ n₂ hn₁ hn₂ ↦ ?_⟩
  suffices hreal : (kCrankModCount k a c (n₁ + n₂) : ℝ) <
      (kCrankModCount k a c n₁ : ℝ) * (kCrankModCount k a c n₂ : ℝ) by
    exact_mod_cast hreal
  have hsymm : ∀ m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ → m₂ ≤ m₁ →
      (kCrankModCount k a c (m₁ + m₂) : ℝ) <
        (kCrankModCount k a c m₁ : ℝ) * (kCrankModCount k a c m₂ : ℝ) := by
    intro m₁ m₂ hm₁ hm₂ hle
    obtain ⟨hm₁_1, ⟨hm₁_lo, _⟩, _⟩ := hN m₁ hm₁
    obtain ⟨hm₂_1, ⟨hm₂_lo, _⟩, hm₂_sm⟩ := hN m₂ hm₂
    obtain ⟨hm12_1, ⟨_, hm12_hi⟩, _⟩ := hN (m₁ + m₂) (by omega)
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by positivity
    have hm12_pos : (0 : ℝ) < ((m₁ + m₂ : ℕ) : ℝ) := by positivity
    have hGm₁_pos : 0 < G m₁ := by rw [hG_eq m₁ hm₁_1]; positivity
    have hGm₂_pos : 0 < G m₂ := by rw [hG_eq m₂ hm₂_1]; positivity
    have hGm12_pos : 0 < G (m₁ + m₂) := by rw [hG_eq (m₁ + m₂) hm12_1]; positivity
    have hsqrt_gap : (1 / 2 : ℝ) * Real.sqrt (m₂ : ℝ) ≤
        Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ) - Real.sqrt ((m₁ + m₂ : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      exact sqrt_add_sqrt_sub_sqrt_add_ge hm₂_pos.le (by exact_mod_cast hle)
    have hexp_ge : Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) ≤
        Real.exp (α * Real.sqrt (m₁ : ℝ)) * Real.exp (α * Real.sqrt (m₂ : ℝ)) /
          Real.exp (α * Real.sqrt ((m₁ + m₂ : ℕ) : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpow_ge : (m₂ : ℝ) ^ (-p_exp) ≤
        (m₁ : ℝ) ^ (-p_exp) * (m₂ : ℝ) ^ (-p_exp) / ((m₁ + m₂ : ℕ) : ℝ) ^ (-p_exp) := by
      rw [Real.rpow_neg hm₁_pos.le, Real.rpow_neg hm₂_pos.le, Real.rpow_neg hm12_pos.le,
        div_inv_eq_mul]
      have h1 : (m₁ : ℝ) ^ p_exp ≤ ((m₁ + m₂ : ℕ) : ℝ) ^ p_exp :=
        Real.rpow_le_rpow hm₁_pos.le (by exact_mod_cast Nat.le_add_right m₁ m₂) hp_pos.le
      have h3 : (1 : ℝ) ≤ ((m₁ : ℝ) ^ p_exp)⁻¹ * ((m₁ + m₂ : ℕ) : ℝ) ^ p_exp := by
        rw [← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hm₁_pos _)]
        exact h1
      calc
        ((m₂ : ℝ) ^ p_exp)⁻¹ = ((m₂ : ℝ) ^ p_exp)⁻¹ * 1 := (mul_one _).symm
        _ ≤ ((m₂ : ℝ) ^ p_exp)⁻¹ * (((m₁ : ℝ) ^ p_exp)⁻¹ * ((m₁ + m₂ : ℕ) : ℝ) ^ p_exp) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ((m₁ : ℝ) ^ p_exp)⁻¹ * ((m₂ : ℝ) ^ p_exp)⁻¹ * ((m₁ + m₂ : ℕ) : ℝ) ^ p_exp := by ring
    have hratio_gt : (3 / 2 : ℝ) < (1 / 4 : ℝ) * (G m₁ * G m₂ / G (m₁ + m₂)) := by
      have hkey : (6 : ℝ) < A * (m₂ : ℝ) ^ (-p_exp) * Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) := by
        rw [Real.rpow_neg hm₂_pos.le]
        have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hm₂_sm
        rw [neg_mul, Real.exp_neg] at hmul
        have hinv_gt : 6 < A * ((m₂ : ℝ) ^ p_exp)⁻¹ * Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) := by
          have h1 : 6 * (m₂ : ℝ) ^ p_exp < A * Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) := by
            have := mul_lt_mul_of_pos_right hmul (Real.exp_pos ((α / 2) * Real.sqrt (m₂ : ℝ)))
            have hL : (m₂ : ℝ) ^ p_exp * (Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)))⁻¹ * 6 *
                Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) = 6 * (m₂ : ℝ) ^ p_exp := by
              field_simp [(Real.exp_pos _).ne']
            linarith
          have hp_pos' : 0 < (m₂ : ℝ) ^ p_exp := Real.rpow_pos_of_pos hm₂_pos p_exp
          have := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hp_pos')
          have hL : 6 * (m₂ : ℝ) ^ p_exp * ((m₂ : ℝ) ^ p_exp)⁻¹ = 6 := by
            field_simp [hp_pos'.ne']
          have hR : A * Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) * ((m₂ : ℝ) ^ p_exp)⁻¹ =
              A * ((m₂ : ℝ) ^ p_exp)⁻¹ * Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) := by ring
          linarith
        exact hinv_gt
      have hG_rat : G m₁ * G m₂ / G (m₁ + m₂) =
          A * ((m₁ : ℝ) ^ (-p_exp) * (m₂ : ℝ) ^ (-p_exp) / ((m₁ + m₂ : ℕ) : ℝ) ^ (-p_exp)) *
            (Real.exp (α * Real.sqrt (m₁ : ℝ)) * Real.exp (α * Real.sqrt (m₂ : ℝ)) /
              Real.exp (α * Real.sqrt ((m₁ + m₂ : ℕ) : ℝ))) := by
        rw [hG_eq m₁ hm₁_1, hG_eq m₂ hm₂_1, hG_eq (m₁ + m₂) hm12_1]
        field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hm12_pos _).ne', (Real.exp_pos _).ne']
      have hG_ge : A * (m₂ : ℝ) ^ (-p_exp) * Real.exp ((α / 2) * Real.sqrt (m₂ : ℝ)) ≤
          G m₁ * G m₂ / G (m₁ + m₂) := by
        rw [hG_rat]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge hA_pos.le) hexp_ge (by positivity)
          (by positivity)
      linarith
    have hprod_gt : (3 / 2 : ℝ) * G (m₁ + m₂) < (1 / 4 : ℝ) * (G m₁ * G m₂) := by
      have := mul_lt_mul_of_pos_right hratio_gt hGm12_pos
      rwa [mul_assoc, div_mul_cancel₀ _ hGm12_pos.ne'] at this
    have hlo : (1 / 4 : ℝ) * (G m₁ * G m₂) ≤
        (kCrankModCount k a c m₁ : ℝ) * (kCrankModCount k a c m₂ : ℝ) := by
      calc
        (1 / 4 : ℝ) * (G m₁ * G m₂) = ((1 / 2 : ℝ) * G m₁) * ((1 / 2 : ℝ) * G m₂) := by ring
        _ ≤ (kCrankModCount k a c m₁ : ℝ) * (kCrankModCount k a c m₂ : ℝ) :=
          mul_le_mul hm₁_lo hm₂_lo (by positivity) (le_trans (by positivity) hm₁_lo)
    linarith
  rcases le_total n₂ n₁ with hle | hle
  · exact hsymm n₁ n₂ hn₁ hn₂ hle
  · simpa only [add_comm n₁ n₂, mul_comm (kCrankModCount k a c n₁ : ℝ)] using
      hsymm n₂ n₁ hn₂ hn₁ hle

/-! ### 4. Corollary 1.6 and Theorem 1.5 (`\label{ineq-concave}`): Asymptotic Log-Concavity -/

private lemma exists_abs_kCrankModCount_div_rademacherMainProfile_sub_one_le {k c : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c) (a : ℤ) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      0 < rademacherMainProfile k (n : ℝ) ∧
      |(kCrankModCount k a c n : ℝ) / (rademacherMainProfile k (n : ℝ) / (c : ℝ)) - 1| ≤
        C * Real.exp (-η * Real.sqrt (n : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hodd.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set α : ℝ := Real.pi * Real.sqrt (2 * (k : ℝ) / 3)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ :=
    exists_abs_coloredPartitionCount_sub_rademacherMainProfile_le hk1 hk12
  obtain ⟨C_mod, hC_mod, η₁, hη₁, hmod_bd⟩ :=
    exists_abs_kCrankModCount_sub_div_le hk1 hk12 hodd a
  set η₂ : ℝ := min (α / 2) η₁
  have hη₂_pos : 0 < η₂ := lt_min (half_pos hα_pos) hη₁
  set η : ℝ := η₂ / 2
  have hη_pos : 0 < η := half_pos hη₂_pos
  let c_pre : ℝ := 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 : ℝ) ^ (-(3 + (k : ℝ)) / 4)
  have hc_pre_pos : 0 < c_pre := by dsimp [c_pre]; positivity
  let M : ℕ → ℝ := fun n ↦
    2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))
  have hM_eq : ∀ n : ℕ, 1 ≤ n →
      M n = c_pre * (n : ℝ) ^ (-((3 + (k : ℝ)) / 4)) * Real.exp (α * Real.sqrt (n : ℝ)) :=
    fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      dsimp [M, c_pre, α]
      rw [Real.mul_rpow (by norm_num) hn_pos.le, neg_div,
        show 2 * (k : ℝ) * (n : ℝ) / 3 = (2 * (k : ℝ) / 3) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity), ← mul_assoc Real.pi]
      ring
  have hprof_pos : ∀ n : ℕ, 2 ≤ n → 0 < rademacherMainProfile k (n : ℝ) := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have hk12R : (k : ℝ) ≤ 12 := mod_cast hk12
    have hsub : 0 < (n : ℝ) - (k : ℝ) / 24 := by linarith
    have harg : 0 < 4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)) := by
      positivity
    have hI : 0 < Real.besselI ((k : ℝ) / 2 + 1)
        (4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) :=
      Real.besselI_pos (by linarith) harg
    rw [rademacherMainProfile_def]
    positivity
  have heq_prof := isEquivalent_rademacherMainProfile hk1
  have hrat_prof : Tendsto (fun n : ℕ ↦ rademacherMainProfile k (n : ℝ) / M n) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq_prof
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hM_eq n hn]; exact (by positivity : 0 < c_pre * (n : ℝ) ^ (-((3 + (k : ℝ)) / 4)) *
      Real.exp (α * Real.sqrt (n : ℝ))).ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and
      (hrat_prof.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  -- Tail constant for n ≥ N₀
  let m : ℕ := k + 4
  have hm_ge : (3 + (k : ℝ)) / 4 ≤ (m : ℝ) / 2 := by dsimp [m]; push_cast; linarith
  let C_tail : ℝ := 2 * (c : ℝ) * (C_rad / (c : ℝ) + C_mod) / c_pre *
    ((Nat.factorial m : ℝ) / η ^ m)
  have hC_tail_pos : 0 < C_tail := by dsimp [C_tail]; positivity
  -- Finite-prefix constant for 2 ≤ n < N₀
  let f_err : ℕ → ℝ := fun n ↦
    |(kCrankModCount k a c n : ℝ) / (rademacherMainProfile k (n : ℝ) / (c : ℝ)) - 1| *
      Real.exp (η * Real.sqrt (n : ℝ))
  let C : ℝ := max C_tail (∑ n ∈ Finset.Ico 2 N₀, f_err n) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ max C_tail (∑ n ∈ Finset.Ico 2 N₀, f_err n) :=
      le_trans hC_tail_pos.le (le_max_left _ _)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, η, hη_pos, fun n hn2 ↦ ⟨hprof_pos n hn2, ?_⟩⟩
  by_cases hnN : N₀ ≤ n
  · obtain ⟨_, hprof_lo⟩ := hN₀ n hnN
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
    have hMn_pos : 0 < M n := by rw [hM_eq n hn1]; positivity
    have hP_ge : M n / 2 ≤ rademacherMainProfile k (n : ℝ) := by
      have := (lt_div_iff₀ hMn_pos).mp hprof_lo; linarith
    have hP_pos := hprof_pos n hn2
    have hrad_exp : 2 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (n : ℝ)) =
        (α / 2) * Real.sqrt (n : ℝ) := by
      dsimp [α]
      rw [show (k : ℝ) / 24 * (n : ℝ) = ((2 * (k : ℝ) / 3) * (1 / 16)) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt (1 / 16) = 1 / 4 by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    have hdiff_le : |(kCrankModCount k a c n : ℝ) -
          rademacherMainProfile k (n : ℝ) / (c : ℝ)| ≤
        (C_rad / (c : ℝ) + C_mod) * Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) := by
      have h1 : |(coloredPartitionCount k n : ℝ) / (c : ℝ) -
            rademacherMainProfile k (n : ℝ) / (c : ℝ)| ≤
          (C_rad / (c : ℝ)) * Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) := by
        rw [← sub_div, abs_div, abs_of_pos hc_pos]
        have hrad := hrad_bd n hn1
        rw [hrad_exp] at hrad
        have hexp : Real.exp ((α / 2) * Real.sqrt (n : ℝ)) ≤
            Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith [min_le_left (α / 2) η₁]) (Real.sqrt_nonneg _))
        calc
          |(coloredPartitionCount k n : ℝ) - rademacherMainProfile k (n : ℝ)| / (c : ℝ)
            ≤ (C_rad * Real.exp ((α / 2) * Real.sqrt (n : ℝ))) / (c : ℝ) :=
              div_le_div_of_nonneg_right hrad hc_pos.le
          _ ≤ (C_rad * Real.exp ((α - η₂) * Real.sqrt (n : ℝ))) / (c : ℝ) := by gcongr
          _ = (C_rad / (c : ℝ)) * Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) := by ring
      have h2 : |(kCrankModCount k a c n : ℝ) -
            (coloredPartitionCount k n : ℝ) / (c : ℝ)| ≤
          C_mod * Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) := by
        refine (hmod_bd n hn1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          hC_mod.le)
        exact mul_le_mul_of_nonneg_right (by linarith [min_le_right (α / 2) η₁])
          (Real.sqrt_nonneg _)
      have htri := abs_add_le
        ((kCrankModCount k a c n : ℝ) - (coloredPartitionCount k n : ℝ) / (c : ℝ))
        ((coloredPartitionCount k n : ℝ) / (c : ℝ) - rademacherMainProfile k (n : ℝ) / (c : ℝ))
      rw [sub_add_sub_cancel] at htri
      linarith
    have hpow_abs : (n : ℝ) ^ ((3 + (k : ℝ)) / 4) * Real.exp (-η * Real.sqrt (n : ℝ)) ≤
        (Nat.factorial m : ℝ) / η ^ m := by
      have h1 := rpow_le_factorial_div_mul_exp (m := m) hη_pos (Real.sqrt_nonneg (n : ℝ))
      have hsq : Real.sqrt (n : ℝ) ^ m = (n : ℝ) ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [hsq] at h1
      have hle : (n : ℝ) ^ ((3 + (k : ℝ)) / 4) ≤ (n : ℝ) ^ ((m : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1R hm_ge
      have h2 := hle.trans h1
      rw [neg_mul, Real.exp_neg]
      have := mul_le_mul_of_nonneg_right h2
        (inv_nonneg.mpr (Real.exp_pos (η * Real.sqrt (n : ℝ))).le)
      rwa [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one] at this
    have hden_pos : 0 < rademacherMainProfile k (n : ℝ) / (c : ℝ) := div_pos hP_pos hc_pos
    have hden_ge : M n / (2 * (c : ℝ)) ≤ rademacherMainProfile k (n : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hc_pos]; nlinarith
    rw [show (kCrankModCount k a c n : ℝ) / (rademacherMainProfile k (n : ℝ) / (c : ℝ)) - 1 =
        ((kCrankModCount k a c n : ℝ) - rademacherMainProfile k (n : ℝ) / (c : ℝ)) /
          (rademacherMainProfile k (n : ℝ) / (c : ℝ)) by field_simp [hden_pos.ne'],
      abs_div, abs_of_pos hden_pos]
    calc
      |(kCrankModCount k a c n : ℝ) - rademacherMainProfile k (n : ℝ) / (c : ℝ)| /
          (rademacherMainProfile k (n : ℝ) / (c : ℝ))
        ≤ ((C_rad / (c : ℝ) + C_mod) * Real.exp ((α - η₂) * Real.sqrt (n : ℝ))) /
            (M n / (2 * (c : ℝ))) :=
          div_le_div₀ (by positivity) hdiff_le (by positivity) hden_ge
      _ = (2 * (c : ℝ) * (C_rad / (c : ℝ) + C_mod) / c_pre) *
            ((n : ℝ) ^ ((3 + (k : ℝ)) / 4) * Real.exp (-η * Real.sqrt (n : ℝ))) *
            Real.exp (-η * Real.sqrt (n : ℝ)) := by
          rw [hM_eq n hn1, Real.rpow_neg hn_pos.le]
          have hexp_id : Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) /
              Real.exp (α * Real.sqrt (n : ℝ)) =
              Real.exp (-η * Real.sqrt (n : ℝ)) * Real.exp (-η * Real.sqrt (n : ℝ)) := by
            rw [← Real.exp_sub, ← Real.exp_add]; congr 1; dsimp [η]; ring
          calc
            ((C_rad / (c : ℝ) + C_mod) * Real.exp ((α - η₂) * Real.sqrt (n : ℝ))) /
                (c_pre * ((n : ℝ) ^ ((3 + (k : ℝ)) / 4))⁻¹ * Real.exp (α * Real.sqrt (n : ℝ)) /
                  (2 * (c : ℝ)))
              = (2 * (c : ℝ) * (C_rad / (c : ℝ) + C_mod) / c_pre) *
                  (n : ℝ) ^ ((3 + (k : ℝ)) / 4) *
                  (Real.exp ((α - η₂) * Real.sqrt (n : ℝ)) / Real.exp (α * Real.sqrt (n : ℝ))) := by
                field_simp [hc_pre_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne',
                  (Real.exp_pos _).ne']
            _ = _ := by rw [hexp_id]; ring
      _ ≤ C_tail * Real.exp (-η * Real.sqrt (n : ℝ)) := by
          dsimp only [C_tail]; gcongr
      _ ≤ C * Real.exp (-η * Real.sqrt (n : ℝ)) := by
          gcongr; dsimp only [C]; linarith [le_max_left C_tail (∑ n ∈ Finset.Ico 2 N₀, f_err n)]
  · push Not at hnN
    have hmem : n ∈ Finset.Ico 2 N₀ := Finset.mem_Ico.mpr ⟨hn2, hnN⟩
    have hf_le : f_err n ≤ ∑ j ∈ Finset.Ico 2 N₀, f_err j :=
      Finset.single_le_sum (f := f_err) (fun j _ ↦ by dsimp [f_err]; positivity) hmem
    have hC_ge : f_err n ≤ C := by
      dsimp only [C]
      linarith [le_max_right C_tail (∑ j ∈ Finset.Ico 2 N₀, f_err j)]
    have hmul := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos (-η * Real.sqrt (n : ℝ))).le
    dsimp only [f_err] at hmul
    rwa [mul_assoc, ← Real.exp_add, show η * Real.sqrt (n : ℝ) + -η * Real.sqrt (n : ℝ) = 0 by
      ring, Real.exp_zero, mul_one] at hmul

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu1 : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu2 : u ≤ 1 / 2 := (abs_le.mp hu).2
  have h1u : 1 / 2 ≤ 1 + u := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 + u)⁻¹ - 1 = -u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    have hle : -u / (1 + u) ≤ 2 * |u| := by
      calc
        -u / (1 + u) ≤ |u| / (1 + u) :=
          div_le_div_of_nonneg_right (neg_le.mp (neg_abs_le u) |> fun h ↦ by linarith) h1u_pos.le
        _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) h1u
        _ = 2 * |u| := by ring
    linarith
  · have hlog := Real.log_le_sub_one_of_pos h1u_pos
    linarith [le_abs_self u, abs_nonneg u]

private lemma kCrankModCount_eventually_pos_and_log_concave {k c : ℕ} (hk1 : 1 ≤ k)
    (hk12 : k ≤ 12) (hodd : Odd c) (a : ℤ) :
    ∃ N : ℕ, 3 ≤ N ∧
      (∀ m : ℕ, N - 1 ≤ m → (0 : ℤ) < kCrankModCount k a c m) ∧
      (∀ n : ℕ, N ≤ n →
        kCrankModCount k a c n ^ 2 >
          kCrankModCount k a c (n - 1) * kCrankModCount k a c (n + 1)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hodd.pos
  obtain ⟨C, hC, η, hη, hrel⟩ :=
    exists_abs_kCrankModCount_div_rademacherMainProfile_sub_one_le hk1 hk12 hodd a
  obtain ⟨X₀, _, c₀, hc₀, hconc⟩ := exists_log_rademacherMainProfile_second_diff_le hk1
  have hlim_half : Tendsto (fun n : ℕ ↦ C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-η * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_sqrt (p := 0) hη
    have h2 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    simpa only [Function.comp_apply, mul_zero] using (h1.comp h2).const_mul C
  have hlim_decay : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (3 / 2 : ℝ) * (C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_sqrt (p := 3 / 2) (half_pos hη)
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h1.const_mul C)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq_ge : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) := by
      have hge : (n : ℝ) / 4 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (4 : ℝ) ≤ (n : ℝ) := mod_cast hn
        linarith
      calc
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) / 4) := by
          rw [Real.sqrt_div hn_pos.le,
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
          ring
        _ ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hge
    have hexp : Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
        Real.exp (-(η / 2) * Real.sqrt (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      (n : ℝ) ^ (3 / 2 : ℝ) * (C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ)))
        = C * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ))) := by ring
      _ ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(η / 2) * Real.sqrt (n : ℝ))) := by gcongr
  have hev_half : ∀ᶠ n : ℕ in atTop, C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
    hlim_half.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_dec : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (3 / 2 : ℝ) * (C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ))) < c₀ / 16 :=
    hlim_decay.eventually (Iio_mem_nhds (by positivity : 0 < c₀ / 16))
  have hev_X : ∀ᶠ n : ℕ in atTop, X₀ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 4).and (hev_X.and (hev_half.and hev_dec)))
  refine ⟨N, by obtain ⟨h4, _⟩ := hN N le_rfl; omega, ?_, ?_⟩
  · intro m hm
    have h4N : 4 ≤ N := (hN N le_rfl).1
    have hm2 : 2 ≤ m := by omega
    have hmp1 : N ≤ m + 1 := by omega
    obtain ⟨_, _, hhalf, _⟩ := hN (m + 1) hmp1
    rw [Nat.add_sub_cancel] at hhalf
    obtain ⟨hP_pos, hrel_m⟩ := hrel m hm2
    have hu_le : |(kCrankModCount k a c m : ℝ) /
        (rademacherMainProfile k (m : ℝ) / (c : ℝ)) - 1| ≤ 1 / 2 := hrel_m.trans hhalf
    have hlo : 1 / 2 ≤ (kCrankModCount k a c m : ℝ) /
        (rademacherMainProfile k (m : ℝ) / (c : ℝ)) := by linarith [(abs_le.mp hu_le).1]
    have hposR : (0 : ℝ) < (kCrankModCount k a c m : ℝ) := by
      have hden : 0 < rademacherMainProfile k (m : ℝ) / (c : ℝ) := div_pos hP_pos hc_pos
      have := (le_div_iff₀ hden).mp hlo
      linarith
    exact_mod_cast hposR
  · intro n hn
    obtain ⟨hn4, hnX, hhalf, hdec⟩ := hN n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_ge2 : 2 ≤ n - 1 := by omega
    have hn_ge2 : 2 ≤ n := by omega
    have hnp1_ge2 : 2 ≤ n + 1 := by omega
    obtain ⟨hPm_pos, hrel_m⟩ := hrel (n - 1) hnm1_ge2
    obtain ⟨hP0_pos, hrel_0⟩ := hrel n hn_ge2
    obtain ⟨hPp_pos, hrel_p⟩ := hrel (n + 1) hnp1_ge2
    have hmono_exp : ∀ j : ℕ, n - 1 ≤ j →
        C * Real.exp (-η * Real.sqrt (j : ℝ)) ≤
          C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ)) := fun j hj ↦ by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have hsq : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hj)
      nlinarith
    set δn : ℝ := C * Real.exp (-η * Real.sqrt ((n - 1 : ℕ) : ℝ))
    have hu_m : |(kCrankModCount k a c (n - 1) : ℝ) /
        (rademacherMainProfile k ((n - 1 : ℕ) : ℝ) / (c : ℝ)) - 1| ≤ δn := hrel_m
    have hu_0 : |(kCrankModCount k a c n : ℝ) /
        (rademacherMainProfile k (n : ℝ) / (c : ℝ)) - 1| ≤ δn :=
      hrel_0.trans (hmono_exp n (by omega))
    have hu_p : |(kCrankModCount k a c (n + 1) : ℝ) /
        (rademacherMainProfile k ((n + 1 : ℕ) : ℝ) / (c : ℝ)) - 1| ≤ δn :=
      hrel_p.trans (hmono_exp (n + 1) (by omega))
    have hlog_eq : ∀ (j : ℕ) (hPj : 0 < rademacherMainProfile k (j : ℝ))
        (huj : |(kCrankModCount k a c j : ℝ) /
          (rademacherMainProfile k (j : ℝ) / (c : ℝ)) - 1| ≤ δn),
        0 < (kCrankModCount k a c j : ℝ) ∧
        |Real.log (kCrankModCount k a c j : ℝ) -
          (Real.log (rademacherMainProfile k (j : ℝ)) - Real.log (c : ℝ))| ≤ 2 * δn := by
      intro j hPj huj
      set u := (kCrankModCount k a c j : ℝ) /
        (rademacherMainProfile k (j : ℝ) / (c : ℝ)) - 1
      have hu_half : |u| ≤ 1 / 2 := huj.trans hhalf
      have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_half).1]
      have hden_pos : 0 < rademacherMainProfile k (j : ℝ) / (c : ℝ) := div_pos hPj hc_pos
      have hMj_eq : (kCrankModCount k a c j : ℝ) =
          (rademacherMainProfile k (j : ℝ) / (c : ℝ)) * (1 + u) := by
        dsimp only [u]; field_simp [hden_pos.ne']; ring
      have hMj_pos : 0 < (kCrankModCount k a c j : ℝ) := by rw [hMj_eq]; positivity
      refine ⟨hMj_pos, ?_⟩
      rw [hMj_eq, Real.log_mul hden_pos.ne' h1u_pos.ne', Real.log_div hPj.ne' hc_pos.ne',
        add_sub_cancel_left]
      exact (abs_log_one_add_le_two_mul hu_half).trans (by linarith)
    obtain ⟨hMm_pos, hlm⟩ := hlog_eq (n - 1) hPm_pos hu_m
    obtain ⟨hM0_pos, hl0⟩ := hlog_eq n hP0_pos hu_0
    obtain ⟨hMp_pos, hlp⟩ := hlog_eq (n + 1) hPp_pos hu_p
    obtain ⟨_, _, _, h2diff⟩ := hconc (n : ℝ) hnX
    rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
      at hlm
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl] at hlp
    have hδ_lt : 8 * δn < c₀ * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      have hpow_pos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      rw [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        lt_div_iff₀ hpow_pos]
      linarith
    have hlog_lt :
        Real.log (kCrankModCount k a c (n - 1) : ℝ) +
            Real.log (kCrankModCount k a c (n + 1) : ℝ) <
          2 * Real.log (kCrankModCount k a c n : ℝ) := by
      linarith [(abs_le.mp hlm).2, (abs_le.mp hlp).2, (abs_le.mp hl0).1]
    have hreal : (kCrankModCount k a c (n - 1) : ℝ) *
          (kCrankModCount k a c (n + 1) : ℝ) <
        (kCrankModCount k a c n : ℝ) ^ 2 := by
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_add, Real.exp_log hMm_pos, Real.exp_log hMp_pos,
        show 2 * Real.log (kCrankModCount k a c n : ℝ) =
          Real.log (kCrankModCount k a c n : ℝ) +
            Real.log (kCrankModCount k a c n : ℝ) by ring,
        Real.exp_add, Real.exp_log hM0_pos, ← sq] at hexp
      exact hexp
    exact_mod_cast hreal

/-- Corollary 1.6 (`main.tex:278–283`): for `1 ≤ k ≤ 12`, odd `c`, and `a : ℤ` (in particular any
coprime `0 < a < c`), $M_k(a, c; n)$ is asymptotically strictly log-concave:
$M_k(a, c; n)^2 > M_k(a, c; n - 1) M_k(a, c; n + 1)$ for all sufficiently large $n$. -/
theorem kCrankModCount_eventually_log_concave {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      kCrankModCount k a c n ^ 2 >
        kCrankModCount k a c (n - 1) * kCrankModCount k a c (n + 1) := by
  obtain ⟨N, _, _, hconc⟩ := kCrankModCount_eventually_pos_and_log_concave hk1 hk12 hodd a
  exact ⟨N, hconc⟩

/-- Theorem 1.5 (`\label{ineq-concave}`, `main.tex:269–275`): for `1 ≤ k ≤ 12`, odd `c`, and
`a : ℤ` (in particular any coprime `0 < a < c`),
$M_k(a, c; n_1) M_k(a, c; n_2) > M_k(a, c; n_1 - 1) M_k(a, c; n_2 + 1)$
for all sufficiently large $n_1, n_2$ with $n_1 < n_2 + 1$. -/
theorem kCrankModCount_eventually_log_concave_pair {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hodd : Odd c) (a : ℤ) :
    ∃ N : ℕ, ∀ n₁ n₂ : ℕ, N ≤ n₁ → N ≤ n₂ → n₁ < n₂ + 1 →
      kCrankModCount k a c n₁ * kCrankModCount k a c n₂ >
        kCrankModCount k a c (n₁ - 1) * kCrankModCount k a c (n₂ + 1) := by
  obtain ⟨N, _, hpos, hconc⟩ :=
    kCrankModCount_eventually_pos_and_log_concave hk1 hk12 hodd a
  refine ⟨N, fun n₁ n₂ hn₁ hn₂ hlt ↦ ?_⟩
  have hle : n₁ ≤ n₂ := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hn₂ hlt hle
  induction d with
  | zero =>
    simpa only [Nat.add_zero, sq] using hconc n₁ hn₁
  | succ d ih =>
    have hstep := hconc (n₁ + d + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    have hpos_d : (0 : ℤ) < kCrankModCount k a c (n₁ + d) := hpos (n₁ + d) (by omega)
    have hpos_d1 : (0 : ℤ) < kCrankModCount k a c (n₁ + d + 1) :=
      hpos (n₁ + d + 1) (by omega)
    have hpos_m1 : (0 : ℤ) < kCrankModCount k a c (n₁ - 1) := hpos (n₁ - 1) (by omega)
    have hmul :
        (kCrankModCount k a c (n₁ - 1) * kCrankModCount k a c (n₁ + d + 1)) *
            (kCrankModCount k a c (n₁ + d) * kCrankModCount k a c (n₁ + d + 2)) <
          (kCrankModCount k a c n₁ * kCrankModCount k a c (n₁ + d)) *
            kCrankModCount k a c (n₁ + d + 1) ^ 2 := by
      have h1 : (0 : ℤ) ≤ kCrankModCount k a c (n₁ - 1) *
          kCrankModCount k a c (n₁ + d + 1) := mul_nonneg hpos_m1.le hpos_d1.le
      have h2 : (0 : ℤ) < kCrankModCount k a c (n₁ + d) *
          kCrankModCount k a c (n₁ + d + 2) :=
        mul_pos hpos_d (hpos (n₁ + d + 2) (by omega))
      exact mul_lt_mul'' ih hstep h1 h2.le
    have hfactor : (0 : ℤ) <
        kCrankModCount k a c (n₁ + d) * kCrankModCount k a c (n₁ + d + 1) :=
      mul_pos hpos_d hpos_d1
    have hrew :
        (kCrankModCount k a c (n₁ - 1) * kCrankModCount k a c (n₁ + d + 2)) *
            (kCrankModCount k a c (n₁ + d) * kCrankModCount k a c (n₁ + d + 1)) <
          (kCrankModCount k a c n₁ * kCrankModCount k a c (n₁ + d + 1)) *
            (kCrankModCount k a c (n₁ + d) * kCrankModCount k a c (n₁ + d + 1)) := by
      linarith
    have hres := lt_of_mul_lt_mul_right hrew hfactor.le
    simpa only [Nat.add_assoc] using hres

end Papers.arxiv_2304_06316
