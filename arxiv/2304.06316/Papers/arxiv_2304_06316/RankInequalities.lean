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

public import Papers.arxiv_2304_06316.CircleMethodExplicitBounds
public import Papers.arxiv_2304_06316.CircleMethodTailBounds
public import Papers.arxiv_2304_06316.BesselLaplace

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cosine-Difference Decomposition and Literal Disproofs of Lemma `\ref{b-main}`

This module covers the cosine-difference decomposition (`L812–857`), constructive Poisson-integral
bounds for `Real.besselI`, and literal disproofs of Lemma `\ref{b-main}` (`L861–879`, `L1184`) of
`main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms. The
repaired Lemma `\ref{b-main}` and Theorem `\ref{ineq-M3}` (`L253–259`) are proved in
`Papers.«arxiv-2304.06316».RankUnimodality`.

1. **Cosine-Difference Decomposition (`L812–857`)**:
   `diffSigmaOneBeta`, `diffSigmaTwoBetaBranch`, `diffSigmaTwoBetaPlus`, `diffSigmaTwoBetaMinus`,
   `diffMainT1`, `diffMainT1_eq_summand_one`, `kCrankModCount_sub_eq_decomp`.
2. **Constructive Poisson-Integral Bounds for `Real.besselI`**:
   `besselI_le_of_poisson`, `besselI_ge_of_poisson`.
3. **Literal Disproofs of Lemma `\ref{b-main}` (`L861–879`, `L1184`)**:
   `literalTildeT0`–`literalTildeT3`, `not_b_main_literal_T2`,
   `not_b_main_literal_T0_composite`, `not_b_main_literal_T3_dominates`.

## Formalization notes

Lemma `\ref{b-main}` (`L861–879`) and `L1184` contain three discrepancies:
(1) in `\tilde{T}_2`, `(p = 1, r \ge 1)` terms can exceed `\delta_0 / 6` (at odd `k = 11, c = 5`,
`2 \delta^+ / 3 = 107/900 > 227/3600 = \delta_0 / 6`, `not_b_main_literal_T2`);
(2) in `\tilde{T}_0`, composite odd moduli `c` have `\gcd(\beta, c) > 1` reducing to
`c_1 = c / \gcd(\beta, c) < c` (`not_b_main_literal_T0_composite`); and
(3) `\tilde{T}_3` has an extraneous `n^{1/2}` factor on the leading Bessel term
(`not_b_main_literal_T3_dominates`).
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-! ### 1. Cosine-Difference Decomposition and Leading Term $T_1$ -/

/-- Arithmetic properties of the reduced pair `(\beta_1, c_1) = (\beta, c) / \gcd(\beta, c)` for
odd `c` and `1 ≤ \beta ≤ (c - 1) / 2`. -/
theorem reduced_beta_props {β c : ℕ} (hc_odd : Odd c) (hβ1 : 1 ≤ β)
    (hβc : β ≤ (c - 1) / 2) :
    let g := Nat.gcd β c
    let β₁ := β / g
    let c₁ := c / g
    0 < g ∧ 1 ≤ β₁ ∧ β₁ < c₁ ∧ 2 * β₁ ≤ c₁ - 1 ∧ Nat.Coprime β₁ c₁ ∧ Odd c₁ ∧
      3 ≤ c₁ ∧ c₁ ≤ c ∧ (β : ℝ) / (c : ℝ) = (β₁ : ℝ) / (c₁ : ℝ) := by
  intro g β₁ c₁
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hc_odd; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c hβ1
  have hβ_eq : β₁ * g = β := Nat.div_mul_cancel (Nat.gcd_dvd_left β c)
  have hc_eq : c₁ * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
  have hβ₁_pos : 1 ≤ β₁ := Nat.div_pos (Nat.le_of_dvd hβ1 (Nat.gcd_dvd_left β c)) hg_pos
  have h2β_lt : 2 * β₁ < c₁ := by
    have hlt : 2 * β < c := by omega
    rw [← hβ_eq, ← hc_eq] at hlt; nlinarith
  have hc₁_odd : Odd c₁ := (Nat.odd_mul.mp (hc_eq.symm ▸ hc_odd)).1
  have hc₁_ge3 : 3 ≤ c₁ := by obtain ⟨m, hm⟩ := hc₁_odd; omega
  have hratio : (β : ℝ) / (c : ℝ) = (β₁ : ℝ) / (c₁ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hβR : (β : ℝ) = (β₁ : ℝ) * (g : ℝ) := by exact_mod_cast hβ_eq.symm
    have hcR : (c : ℝ) = (c₁ : ℝ) * (g : ℝ) := by exact_mod_cast hc_eq.symm
    rw [hβR, hcR, mul_div_mul_right _ _ hgR]
  exact ⟨hg_pos, hβ₁_pos, by omega, by omega, Nat.coprime_div_gcd_div_gcd hg_pos, hc₁_odd,
    hc₁_ge3, Nat.div_le_self c g, hratio⟩

/-- Cosine-difference $\Sigma_1$ contribution $S_\beta(a, b, c; n)$ for `1 ≤ β ≤ (c - 1) / 2`
(`L818`, `L823`), reduced via $(\beta_1, c_1) = (\beta, c) / \gcd(\beta, c)$. -/
noncomputable def diffSigmaOneBeta (k : ℕ) (a b : ℤ) (c β n : ℕ) : ℝ :=
  let g := Nat.gcd β c
  (2 / (c : ℝ)) * rhoCoeff a b c β * (rootSigmaOneMain k (β / g) (c / g) n).re

/-- Definitional unfolding of `diffSigmaOneBeta`. -/
theorem diffSigmaOneBeta_def (k : ℕ) (a b : ℤ) (c β n : ℕ) :
    diffSigmaOneBeta k a b c β n =
      (2 / (c : ℝ)) * rhoCoeff a b c β *
        (rootSigmaOneMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n).re := by rfl

/-- Generic cosine-difference $\Sigma_2^\pm$ branch contribution (`L819`, `L827`) for exponent
function `δfn` and shift function `mfn`, reduced via `(\beta_1, c_1) = (\beta, c) / \gcd(\beta, c)`.
-/
noncomputable def diffSigmaTwoBetaBranch (k : ℕ) (a b : ℤ) (c β n : ℕ)
    (δfn : ℤ → ℕ → ℕ → ℕ → ℕ → ℝ) (mfn : ℤ → ℕ → ℕ → ℕ → ℤ) : ℝ :=
  let β₁ := β / Nat.gcd β c
  let c₁ := c / Nat.gcd β c
  (2 / (c : ℝ)) * rhoCoeff a b c β *
    (2 * (Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) : ℂ) *
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
        ∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k),
          sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r) *
            mainBesselTerm k p n (δfn (β₁ : ℤ) c₁ p r k)).re

/-- Definitional unfolding of `diffSigmaTwoBetaBranch`. -/
theorem diffSigmaTwoBetaBranch_def (k : ℕ) (a b : ℤ) (c β n : ℕ)
    (δfn : ℤ → ℕ → ℕ → ℕ → ℕ → ℝ) (mfn : ℤ → ℕ → ℕ → ℕ → ℤ) :
    diffSigmaTwoBetaBranch k a b c β n δfn mfn =
      let β₁ := β / Nat.gcd β c
      let c₁ := c / Nat.gcd β c
      (2 / (c : ℝ)) * rhoCoeff a b c β *
        (2 * (Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) : ℂ) *
          ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
            ∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k),
              sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r) *
                mainBesselTerm k p n (δfn (β₁ : ℤ) c₁ p r k)).re := by rfl

/-- Cosine-difference $\Sigma_2^+$ contribution $T_\beta^+(a, b, c; n)$ (`L819`, `L827`), reduced
via $(\beta_1, c_1) = (\beta, c) / \gcd(\beta, c)$. -/
noncomputable def diffSigmaTwoBetaPlus (k : ℕ) (a b : ℤ) (c β n : ℕ) : ℝ :=
  diffSigmaTwoBetaBranch k a b c β n deltaPlus mPlus

/-- Definitional unfolding of `diffSigmaTwoBetaPlus`. -/
theorem diffSigmaTwoBetaPlus_def (k : ℕ) (a b : ℤ) (c β n : ℕ) :
    diffSigmaTwoBetaPlus k a b c β n =
      diffSigmaTwoBetaBranch k a b c β n deltaPlus mPlus := by rfl

/-- Cosine-difference $\Sigma_2^-$ contribution $T_\beta^-(a, b, c; n)$ (`L819`, `L827`), reduced
via $(\beta_1, c_1) = (\beta, c) / \gcd(\beta, c)$. -/
noncomputable def diffSigmaTwoBetaMinus (k : ℕ) (a b : ℤ) (c β n : ℕ) : ℝ :=
  diffSigmaTwoBetaBranch k a b c β n deltaMinus mMinus

/-- Definitional unfolding of `diffSigmaTwoBetaMinus`. -/
theorem diffSigmaTwoBetaMinus_def (k : ℕ) (a b : ℤ) (c β n : ℕ) :
    diffSigmaTwoBetaMinus k a b c β n =
      diffSigmaTwoBetaBranch k a b c β n deltaMinus mMinus := by rfl

/-- Leading main term $T_1$ of $M_k(a, c; n) - M_k(b, c; n)$ (`L855`). -/
noncomputable def diffMainT1 (k : ℕ) (a b : ℤ) (c n : ℕ) : ℝ :=
  rhoCoeff a b c 1 *
    (8 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * (deltaZero c k) ^ ((k : ℝ) / 4) *
      Real.sin (Real.pi / (c : ℝ)) / ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4))) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3))

/-- Definitional unfolding of `diffMainT1`. -/
theorem diffMainT1_def (k : ℕ) (a b : ℤ) (c n : ℕ) :
    diffMainT1 k a b c n =
      rhoCoeff a b c 1 *
        (8 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * (deltaZero c k) ^ ((k : ℝ) / 4) *
          Real.sin (Real.pi / (c : ℝ)) /
          ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4))) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by rfl

private lemma diffSigmaTwoBetaPlus_add_minus (k : ℕ) (a b : ℤ) (c β n : ℕ) :
    diffSigmaTwoBetaPlus k a b c β n + diffSigmaTwoBetaMinus k a b c β n =
      (2 / (c : ℝ)) * rhoCoeff a b c β *
        (rootSigmaTwoMain k (β / Nat.gcd β c) (c / Nat.gcd β c) n).re := by
  rw [diffSigmaTwoBetaPlus_def, diffSigmaTwoBetaMinus_def, diffSigmaTwoBetaBranch_def,
    diffSigmaTwoBetaBranch_def, rootSigmaTwoMain_def, ← mul_add, ← Complex.add_re, ← mul_add,
    ← Finset.sum_add_distrib]

private lemma besselTerm_rewrite {k p n : ℕ} (hk12 : k ≤ 12) (hn : 1 ≤ n) (hp1 : 1 ≤ p)
    {β₁ c₁ : ℕ} {δ : ℝ} (hδ : 0 < δ) (D : ℂ) :
    (2 * (Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) : ℂ) * (D * mainBesselTerm k p n δ)).re =
      (4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) /
          (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        (δ ^ ((k : ℝ) / 4) * (D.re / (p : ℝ)) *
          Real.besselI ((k : ℝ) / 2)
            (Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h24nk : 0 < 24 * (n : ℝ) - (k : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn; have : (k : ℝ) ≤ 12 := mod_cast hk12; linarith
  have hpow : (24 * δ / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) =
      (24 : ℝ) ^ ((k : ℝ) / 4) * δ ^ ((k : ℝ) / 4) /
        (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) := by
    rw [Real.div_rpow (by positivity) h24nk.le, Real.mul_rpow (by norm_num) hδ.le]
  rw [mainBesselTerm_def, hpow]
  set r₀ : ℝ := Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ))
  set r₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((24 : ℝ) ^ ((k : ℝ) / 4) * δ ^ ((k : ℝ) / 4) /
    (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3))
  have hC : 2 * (r₀ : ℂ) * (D * (r₁ : ℂ)) = ((2 * r₀ * r₁ : ℝ) : ℂ) * D := by push_cast; ring
  rw [hC, Complex.re_ofReal_mul]; dsimp only [r₀, r₁]; field_simp [hp_pos.ne']; ring

/-- Real Bessel-sum expansion of `diffSigmaTwoBetaBranch` (`L827–831`). -/
theorem diffSigmaTwoBetaBranch_eq_besselSum {k : ℕ} {a b : ℤ} {c β n : ℕ}
    (hk12 : k ≤ 12) (hn : 1 ≤ n)
    (δfn : ℤ → ℕ → ℕ → ℕ → ℕ → ℝ) (mfn : ℤ → ℕ → ℕ → ℕ → ℤ) :
    let β₁ := β / Nat.gcd β c
    let c₁ := c / Nat.gcd β c
    diffSigmaTwoBetaBranch k a b c β n δfn mfn =
      (2 / (c : ℝ)) * rhoCoeff a b c β *
        (4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) /
          (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
          ∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k),
            δfn (β₁ : ℤ) c₁ p r k ^ ((k : ℝ) / 4) *
              ((sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r)).re / (p : ℝ)) *
              Real.besselI ((k : ℝ) / 2)
                (Real.pi / (p : ℝ) *
                  Real.sqrt (2 * δfn (β₁ : ℤ) c₁ p r k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by
  intro β₁ c₁
  rw [diffSigmaTwoBetaBranch_def]
  have hre : (2 * (Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) : ℂ) *
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
        ∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k),
          sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r) *
            mainBesselTerm k p n (δfn (β₁ : ℤ) c₁ p r k)).re =
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
        ∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k),
          (2 * (Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) : ℂ) *
            (sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r) *
              mainBesselTerm k p n (δfn (β₁ : ℤ) c₁ p r k))).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum, Complex.re_sum]
  change (2 / (c : ℝ)) * rhoCoeff a b c β * _ = _
  rw [hre, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [besselTerm_rewrite hk12 hn hp1 (Finset.mem_filter.mp hr).2 (β₁ := β₁) (c₁ := c₁)]; ring

private lemma deltaPlus_one_one_zero {c k : ℕ} (hc : 3 ≤ c) :
    deltaPlus (1 : ℤ) c 1 0 k = deltaZero c k := by
  have hcZ : (1 : ℤ) < (c : ℤ) := by omega
  have hred1 : reducedP1 1 c = 1 := by rw [reducedP1_def, Nat.gcd_one_left, Nat.div_one]
  have hredc : reducedC1 1 c = c := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
  have hL : paramL (1 : ℤ) 1 c = 1 := by
    rw [paramL_def, hred1, hredc, Nat.cast_one, mul_one, Int.emod_eq_of_lt zero_le_one hcZ]
  rw [deltaPlus_def, deltaZero_def, hL, hredc]; simp [one_div]; ring

private lemma sumD_one_one_eq_one {c k : ℕ} (hc : 3 ≤ c) (n m : ℤ) :
    sumD (1 : ℤ) c 1 k n m = 1 := by
  have hcZ : (1 : ℤ) < (c : ℤ) := by omega
  have hred1 : reducedP1 1 c = 1 := by rw [reducedP1_def, Nat.gcd_one_left, Nat.div_one]
  have hredc : reducedC1 1 c = c := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
  have hL : paramL (1 : ℤ) 1 c = 1 := by
    rw [paramL_def, hred1, hredc, Nat.cast_one, mul_one, Int.emod_eq_of_lt zero_le_one hcZ]
  rw [sumD_def, hL, coprimeResidues_one, Finset.sum_singleton]
  simp [dedekindOmega_one_right, modNegInv_one_right]

/-- Identification of `diffMainT1 k a b c n` with the `(β = 1, p = 1, r = 0, +)` summand of
`diffSigmaTwoBetaPlus k a b c 1 n` (`L846–855`). -/
theorem diffMainT1_eq_summand_one {k : ℕ} {a b : ℤ} {c n : ℕ} (hc : 3 ≤ c)
    (hk12 : k ≤ 12) (hn : 1 ≤ n) (hδ : 0 < deltaZero c k) :
    let d := deltaPlus (1 : ℤ) c 1 0 k
    diffMainT1 k a b c n =
      (2 / (c : ℝ)) * rhoCoeff a b c 1 *
        (2 * (Real.sin (Real.pi * (1 : ℝ) / (c : ℝ)) : ℂ) *
          (sumD (1 : ℤ) c 1 k (-n) (mPlus (1 : ℤ) c 1 0) *
            mainBesselTerm k 1 n d)).re := by
  intro d
  have hd_eq : d = deltaZero c k := deltaPlus_one_one_zero hc
  have hD_eq : sumD (1 : ℤ) c 1 k (-n) (mPlus (1 : ℤ) c 1 0) = 1 := sumD_one_one_eq_one hc _ _
  have hbt := besselTerm_rewrite (k := k) (p := 1) (n := n) hk12 hn le_rfl
    (hd_eq.symm ▸ hδ) (β₁ := 1) (c₁ := c) (sumD (1 : ℤ) c 1 k (-n) (mPlus (1 : ℤ) c 1 0))
  simp only [Nat.cast_one] at hbt
  rw [hbt, hd_eq, hD_eq, Complex.one_re, diffMainT1_def]
  simp only [div_one, mul_one]
  ring

/-- Exact Bessel-sum expansion of `T_1^+(a, b, c; n) - T_1` obtained by splitting off the
`(p = 1, r = 0)` leading term from `diffSigmaTwoBetaPlus k a b c 1 n`. -/
theorem diffSigmaTwoBetaPlus_one_sub_diffMainT1 {k : ℕ} {a b : ℤ} {c n : ℕ}
    (hc : 3 ≤ c) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hδ : 0 < deltaZero c k) :
    diffSigmaTwoBetaPlus k a b c 1 n - diffMainT1 k a b c n =
      (2 / (c : ℝ)) * rhoCoeff a b c 1 *
        (4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (1 : ℝ) / (c : ℝ)) /
          (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        ((∑ r ∈ ((Finset.range (k * c + 1)).filter
              (fun r ↦ 0 < deltaPlus (1 : ℤ) c 1 r k)).erase 0,
            deltaPlus (1 : ℤ) c 1 r k ^ ((k : ℝ) / 4) *
              ((sumD (1 : ℤ) c 1 k (-n) (mPlus (1 : ℤ) c 1 r)).re / ((1 : ℕ) : ℝ)) *
              Real.besselI ((k : ℝ) / 2)
                (Real.pi / ((1 : ℕ) : ℝ) *
                  Real.sqrt (2 * deltaPlus (1 : ℤ) c 1 r k * (24 * (n : ℝ) - (k : ℝ)) / 3))) +
          ∑ p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p)).erase 1,
            ∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (1 : ℤ) c p r k),
              deltaPlus (1 : ℤ) c p r k ^ ((k : ℝ) / 4) *
                ((sumD (1 : ℤ) c p k (-n) (mPlus (1 : ℤ) c p r)).re / (p : ℝ)) *
                Real.besselI ((k : ℝ) / 2)
                  (Real.pi / (p : ℝ) *
                    Real.sqrt (2 * deltaPlus (1 : ℤ) c p r k *
                      (24 * (n : ℝ) - (k : ℝ)) / 3))) := by
  have hp1_mem : 1 ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.sqrt_pos.mpr hn⟩, fun hdvd ↦ ?_⟩
    have := Nat.le_of_dvd zero_lt_one hdvd; omega
  have hr0_mem : 0 ∈ (Finset.range (k * c + 1)).filter
      (fun r ↦ 0 < deltaPlus (1 : ℤ) c 1 r k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [deltaPlus_one_one_zero hc]⟩
  have hrew := diffSigmaTwoBetaBranch_eq_besselSum (k := k) (a := a) (b := b) (c := c) (β := 1)
    (n := n) hk12 hn deltaPlus mPlus
  rw [← diffSigmaTwoBetaPlus_def] at hrew
  simp only [Nat.gcd_one_left, Nat.div_one, Nat.cast_one] at hrew
  rw [hrew, ← Finset.add_sum_erase _ _ hp1_mem, ← Finset.add_sum_erase _ _ hr0_mem]
  have hmain := diffMainT1_eq_summand_one hc hk12 hn hδ (a := a) (b := b)
  dsimp only at hmain
  have hδ10 : 0 < deltaPlus (1 : ℤ) c 1 0 k := by rwa [deltaPlus_one_one_zero hc]
  have hbt := besselTerm_rewrite (k := k) (p := 1) (n := n) hk12 hn le_rfl hδ10
    (β₁ := 1) (c₁ := c) (sumD (1 : ℤ) c 1 k (-n) (mPlus (1 : ℤ) c 1 0))
  simp only [Nat.cast_one] at hbt ⊢
  rw [hmain, hbt]; ring

/-- Exact cosine-difference circle-method decomposition of $M_k(a, c; n) - M_k(b, c; n)$ for odd
$c \ge 3$ and $n \ge 1$ (`L812–831`). -/
theorem kCrankModCount_sub_eq_decomp (k : ℕ) (a b : ℤ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c)
    (hn : 1 ≤ n) :
    ((kCrankModCount k a c n - kCrankModCount k b c n : ℤ) : ℝ) =
      (∑ β ∈ Finset.Icc 1 ((c - 1) / 2),
        (diffSigmaOneBeta k a b c β n + diffSigmaTwoBetaPlus k a b c β n +
          diffSigmaTwoBetaMinus k a b c β n)) +
      (2 / (c : ℝ)) * ∑ β ∈ Finset.Icc 1 ((c - 1) / 2),
        let β₁ := β / Nat.gcd β c
        let c₁ := c / Nat.gcd β c
        rhoCoeff a b c β *
          (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n +
            crankS2Tail k β₁ c₁ n + crankHatS1Err k β₁ c₁ n + crankHatS2Err k β₁ c₁ n).re := by
  rw [kCrankModCount_sub_eq_sum_cos k a b hc_odd hc n, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  obtain ⟨_, hβ₁_pos, hβ₁_lt, _, _, hc₁_odd, _, _, hratio⟩ :=
    reduced_beta_props hc_odd (Finset.mem_Icc.mp hβ).1 (Finset.mem_Icc.mp hβ).2
  set β₁ := β / Nat.gcd β c; set c₁ := c / Nat.gcd β c
  rw [hratio, kCrankRootCoeff_eq_decomp (k := k) hc₁_odd hβ₁_pos hβ₁_lt hn]
  have hre : (rootSigmaOneMain k β₁ c₁ n + rootSigmaTwoMain k β₁ c₁ n + crankS2 k β₁ c₁ n +
      crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n + crankS2Tail k β₁ c₁ n +
      crankHatS1Err k β₁ c₁ n + crankHatS2Err k β₁ c₁ n).re =
      (rootSigmaOneMain k β₁ c₁ n).re + (rootSigmaTwoMain k β₁ c₁ n).re +
        (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n +
          crankS2Tail k β₁ c₁ n + crankHatS1Err k β₁ c₁ n + crankHatS2Err k β₁ c₁ n).re := by
    simp only [Complex.add_re]; ring
  have h1 := diffSigmaOneBeta_def k a b c β n
  have h2 := diffSigmaTwoBetaPlus_add_minus k a b c β n
  dsimp only at h1 h2 ⊢; rw [hre]; linarith

/-! ### 2. Constructive Poisson-Integral Bounds for `Real.besselI` -/

private lemma intervalIntegrable_poissonCosh {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
      volume (-1) 1 := by
  have heq : (fun s : ℝ ↦ Real.cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
      fun s ↦ (1 / 2 : ℝ) * (Real.exp (-(-x) * s) * (1 - s ^ 2) ^ (ν - 1 / 2) +
        Real.exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) := by
    ext s; rw [Real.cosh_eq]; simp only [neg_mul, neg_neg]; ring
  rw [heq]
  exact ((Real.intervalIntegrable_poissonBesselI hν (-x)).add
    (Real.intervalIntegrable_poissonBesselI hν x)).const_mul (1 / 2)

/-- Constructive Poisson-integral upper bound on `Real.besselI`: for `1 / 2 ≤ ν` and `0 < x`,
`I_ν(x) ≤ (x / 2)^ν / (Γ(ν + 1/2) * √π) * 2 * exp x`. -/
theorem besselI_le_of_poisson {ν x : ℝ} (hν : 1 / 2 ≤ ν) (hx : 0 < x) :
    Real.besselI ν x ≤
      (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) * 2 * Real.exp x := by
  have hν_gt : -1 / 2 < ν := by linarith
  rw [Real.besselI_eq_poisson_integral_cosh hν_gt hx]
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpref : 0 ≤ (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) := by positivity
  have hint : ∫ s in (-1 : ℝ)..1, Real.cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) ≤
      2 * Real.exp x := by
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intervalIntegrable_poissonCosh hν_gt x)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ Real.exp x) volume (-1) 1)
      fun s hs ↦ by
        have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have hrpow : (1 - s ^ 2) ^ (ν - 1 / 2) ≤ 1 :=
          Real.rpow_le_one h1s_nn (by nlinarith) (by linarith)
        have hcosh : Real.cosh (x * s) ≤ Real.exp x := by
          rw [Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (by nlinarith [hs.2] : x * s ≤ x),
            Real.exp_le_exp.mpr (by nlinarith [hs.1] : -(x * s) ≤ x)]
        exact (mul_le_mul hcosh hrpow (Real.rpow_nonneg h1s_nn _)
          (Real.exp_pos x).le).trans_eq (mul_one _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  calc _ ≤ (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) * (2 * Real.exp x) :=
        mul_le_mul_of_nonneg_left hint hpref
    _ = _ := by ring

/-- Constructive Poisson-integral lower bound on `Real.besselI`: for `1 / 2 ≤ ν`, `0 < x`, and
`0 < η ≤ 1`, integrating over `[1 - η, 1 - η / 2]` gives
`(x / 2)^ν / (Γ(ν + 1/2) * √π) * ((η / 2)^(ν + 1/2) / 2) * exp((1 - η) * x) ≤ I_ν(x)`. -/
theorem besselI_ge_of_poisson {ν x η : ℝ} (hν : 1 / 2 ≤ ν) (hx : 0 < x) (hη0 : 0 < η)
    (hη1 : η ≤ 1) :
    (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) *
        ((η / 2) ^ (ν + 1 / 2) / 2) * Real.exp ((1 - η) * x) ≤
      Real.besselI ν x := by
  have hν_gt : -1 / 2 < ν := by linarith
  rw [Real.besselI_eq_poisson_integral_cosh hν_gt hx]
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpref : 0 ≤ (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) := by positivity
  let f : ℝ → ℝ := fun s ↦ Real.cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)
  have hf_int : IntervalIntegrable f volume (-1) 1 := intervalIntegrable_poissonCosh hν_gt x
  have hm1_a : (-1 : ℝ) ≤ 1 - η := by linarith
  have ha_b : 1 - η ≤ 1 - η / 2 := by linarith
  have hb_1 : 1 - η / 2 ≤ (1 : ℝ) := by linarith
  have hI_L : IntervalIntegrable f volume (-1) (1 - η) := hf_int.mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hm1_a, by linarith⟩)))
  have hI_M : IntervalIntegrable f volume (1 - η) (1 - η / 2) := hf_int.mono_set
    (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hm1_a, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_1⟩)))
  have hI_R : IntervalIntegrable f volume (1 - η / 2) 1 := hf_int.mono_set
    (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_1⟩)) Set.right_mem_uIcc)
  have hf_nn : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f s := fun s hs ↦
    mul_nonneg (Real.cosh_pos _).le (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
  have hL_nn : 0 ≤ ∫ s in (-1 : ℝ)..(1 - η), f s :=
    intervalIntegral.integral_nonneg hm1_a fun s hs ↦ hf_nn s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hR_nn : 0 ≤ ∫ s in (1 - η / 2)..1, f s :=
    intervalIntegral.integral_nonneg hb_1 fun s hs ↦
      hf_nn s ⟨(by linarith : (-1 : ℝ) ≤ 1 - η / 2).trans hs.1, hs.2⟩
  have hsplit : (∫ s in (-1 : ℝ)..(1 - η), f s) + (∫ s in (1 - η)..(1 - η / 2), f s) +
      (∫ s in (1 - η / 2)..1, f s) = ∫ s in (-1 : ℝ)..1, f s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI_L hI_M,
      intervalIntegral.integral_add_adjacent_intervals (hI_L.trans hI_M) hI_R]
  let c₀ : ℝ := Real.exp ((1 - η) * x) / 2 * (η / 2) ^ (ν - 1 / 2)
  have hM_lb : ((η / 2) ^ (ν + 1 / 2) / 2) * Real.exp ((1 - η) * x) ≤
      ∫ s in (1 - η)..(1 - η / 2), f s := by
    have hpt : ∀ s ∈ Set.Icc (1 - η) (1 - η / 2), c₀ ≤ f s := fun s hs ↦ by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hcosh : Real.exp ((1 - η) * x) / 2 ≤ Real.cosh (x * s) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (by nlinarith [hs.1] : (1 - η) * x ≤ x * s),
          Real.exp_pos (-(x * s))]
      exact mul_le_mul hcosh (Real.rpow_le_rpow (by positivity)
        (by nlinarith [hs.2, hs0, hη0, hη1]) (by linarith)) (by positivity) (Real.cosh_pos _).le
    have hmono := intervalIntegral.integral_mono_on ha_b intervalIntegrable_const hI_M hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hr : (η / 2) * (η / 2) ^ (ν - 1 / 2) = (η / 2) ^ (ν + 1 / 2) := by
      nth_rw 1 [← Real.rpow_one (η / 2)]; rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have heq : ((1 - η / 2) - (1 - η)) * c₀ =
        ((η / 2) ^ (ν + 1 / 2) / 2) * Real.exp ((1 - η) * x) := by
      dsimp only [c₀]; linear_combination (Real.exp ((1 - η) * x) / 2) * hr
    linarith
  calc _ = (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) *
          (((η / 2) ^ (ν + 1 / 2) / 2) * Real.exp ((1 - η) * x)) := by ring
    _ ≤ (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) *
          ∫ s in (-1 : ℝ)..1, f s := by gcongr; linarith

/-! ### 3. Literal Disproofs of Lemma `\ref{b-main}` -/

/-- Literal $\tilde{T}_0$ bound in Lemma `\ref{b-main}` (`L864`). -/
noncomputable def literalTildeT0 (k c n : ℕ) : ℝ :=
  16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ (1 / 2 : ℝ) /
      ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) * (1 - Real.pi ^ 2 / 24)) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (c : ℝ)))

/-- Definitional unfolding of `literalTildeT0`. -/
theorem literalTildeT0_def (k c n : ℕ) :
    literalTildeT0 k c n =
      16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) *
          (n : ℝ) ^ (1 / 2 : ℝ) /
          ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) * (1 - Real.pi ^ 2 / 24)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (c : ℝ))) := by rfl

/-- Literal $\tilde{T}_1$ bound in Lemma `\ref{b-main}` (`L868`). -/
noncomputable def literalTildeT1 (k c n : ℕ) : ℝ :=
  2 * (k : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * deltaZero c k ^ ((k : ℝ) / 4) /
      (3 * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
    ((n : ℝ) ^ (1 / 2 : ℝ) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 6)) +
      Real.besselI ((k : ℝ) / 2)
        (Real.pi * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3)))

/-- Definitional unfolding of `literalTildeT1`. -/
theorem literalTildeT1_def (k c n : ℕ) :
    literalTildeT1 k c n =
      2 * (k : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * deltaZero c k ^ ((k : ℝ) / 4) /
          (3 * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        ((n : ℝ) ^ (1 / 2 : ℝ) *
            Real.besselI ((k : ℝ) / 2)
              (Real.pi * Real.sqrt (deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 6)) +
          Real.besselI ((k : ℝ) / 2)
            (Real.pi * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3))) := by rfl

/-- Literal $\tilde{T}_2$ bound in Lemma `\ref{b-main}` (`L871`). -/
noncomputable def literalTildeT2 (k c n : ℕ) : ℝ :=
  2 * (k : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * deltaZero c k ^ ((k : ℝ) / 4) *
      (n : ℝ) ^ (1 / 2 : ℝ) / (3 * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi * Real.sqrt (deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 6))

/-- Definitional unfolding of `literalTildeT2`. -/
theorem literalTildeT2_def (k c n : ℕ) :
    literalTildeT2 k c n =
      2 * (k : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * deltaZero c k ^ ((k : ℝ) / 4) *
          (n : ℝ) ^ (1 / 2 : ℝ) / (3 * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 6)) := by rfl

/-- Literal $\tilde{T}_3$ bound in Lemma `\ref{b-main}` (`L875`). -/
noncomputable def literalTildeT3 (k c n : ℕ) : ℝ :=
  2 * (k : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * deltaZero c k ^ ((k : ℝ) / 4) *
      (n : ℝ) ^ (1 / 2 : ℝ) / (3 * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3))

/-- Definitional unfolding of `literalTildeT3`. -/
theorem literalTildeT3_def (k c n : ℕ) :
    literalTildeT3 k c n =
      2 * (k : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * deltaZero c k ^ ((k : ℝ) / 4) *
          (n : ℝ) ^ (1 / 2 : ℝ) / (3 * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by rfl

/-- Trivial bound `|(sumD β₁ c₁ p k n m).re / p| ≤ 1` for `1 ≤ p` (`L907`). -/
theorem norm_sumD_div_le (β₁ : ℤ) (c₁ p k : ℕ) (n m : ℤ) (hp : 1 ≤ p) :
    |(sumD β₁ c₁ p k n m).re / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hD_le : |(sumD β₁ c₁ p k n m).re| ≤ (p : ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [sumD_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ coprimeResidues p,
        ‖dedekindOmega (h : ℤ) p ^ k * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ = 1 := fun h _ ↦ by
      rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul,
        show 2 * Real.pi * Complex.I / (p : ℂ) *
            ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
          (((2 * Real.pi / (p : ℝ) * ((n : ℝ) * (h : ℝ) +
            (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, coprimeResidues_def]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)
  rw [abs_div, abs_of_pos hp_pos, div_le_one hp_pos]; exact hD_le

/-- Cardinality of any filtered subset of `Finset.Icc 1 (Nat.sqrt n)` is at most `n ^ (1 / 2)`. -/
theorem card_filter_Icc_sqrt_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hle : ((Finset.Icc 1 (Nat.sqrt n)).filter P).card ≤ Nat.sqrt n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
  calc _ ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hle
    _ = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
    _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _

/-- Elementary exponential dominance over `n ^ (1 / 2)`: for `n > (2 C₂ / (C₁ γ²))²`,
`C₂ * n ^ (1 / 2) < C₁ * exp (γ * √(24 n - k))`. -/
theorem exp_gap_beats_sqrt {C₁ C₂ γ : ℝ} {k n : ℕ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hγ : 0 < γ) (hk12 : k ≤ 12) (hn1 : 1 ≤ n)
    (hn : (2 * C₂ / (C₁ * γ ^ 2)) ^ 2 < (n : ℝ)) :
    C₂ * (n : ℝ) ^ (1 / 2 : ℝ) < C₁ * Real.exp (γ * Real.sqrt (24 * (n : ℝ) - (k : ℝ))) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
  have hkR : (k : ℝ) ≤ 12 := mod_cast hk12
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h4 : (γ * Real.sqrt (n : ℝ)) ^ 2 / 2 < Real.exp (γ * Real.sqrt (n : ℝ)) := by
    have ht := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ γ * Real.sqrt (n : ℝ)) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
    norm_num at ht
    have : 0 < 1 + γ * Real.sqrt (n : ℝ) + (γ * Real.sqrt (n : ℝ)) ^ 3 / 6 := by positivity
    linarith
  have hsq : 2 * C₂ / (C₁ * γ ^ 2) < Real.sqrt (n : ℝ) := (Real.lt_sqrt (by positivity)).mpr hn
  have h5 : C₂ < C₁ * (γ ^ 2 / 2) * Real.sqrt (n : ℝ) := by
    rwa [show 2 * C₂ / (C₁ * γ ^ 2) = C₂ / (C₁ * (γ ^ 2 / 2)) by ring,
      div_lt_iff₀' (by positivity : 0 < C₁ * (γ ^ 2 / 2))] at hsq
  have h6 : C₂ * Real.sqrt (n : ℝ) < C₁ * ((γ * Real.sqrt (n : ℝ)) ^ 2 / 2) := by
    calc C₂ * Real.sqrt (n : ℝ)
        < C₁ * (γ ^ 2 / 2) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_lt_mul_of_pos_right h5 (Real.sqrt_pos.mpr hn_pos)
      _ = C₁ * ((γ * Real.sqrt (n : ℝ)) ^ 2 / 2) := by rw [mul_pow]; ring
  calc C₂ * (n : ℝ) ^ (1 / 2 : ℝ) = C₂ * Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ < C₁ * ((γ * Real.sqrt (n : ℝ)) ^ 2 / 2) := h6
    _ < C₁ * Real.exp (γ * Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left h4 hC₁
    _ ≤ C₁ * Real.exp (γ * Real.sqrt (24 * (n : ℝ) - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith)) hγ.le)) hC₁.le

/-- Literal disproof of Lemma `\ref{b-main}` (`L871`, `\tilde{T}_2`) at odd `k = 11` (`5 ≤ k ≤ 12`),
odd `c = 5`, `a = 0, b = 1, β = 1`: the `(p = 1, r = 1)` term has exponent `107/600`, giving
Bessel argument `\pi \sqrt{(107/900)(24n - 11)}` which dominates `\tilde{T}_2`'s
`\pi \sqrt{(227/3600)(24n - 11)}`. -/
theorem not_b_main_literal_T2 :
    ∃ n : ℕ, 1 ≤ n ∧
      literalTildeT2 11 5 n < |diffSigmaTwoBetaPlus 11 0 1 5 1 n - diffMainT1 11 0 1 5 n| := by
  have hc3 : (3 : ℕ) ≤ 5 := by decide
  have hδ0 : deltaZero 5 11 = 227 / 600 := by rw [deltaZero_def]; norm_num
  have hδ1 : deltaPlus (1 : ℤ) 5 1 1 11 = 107 / 600 := by
    have hred1 : reducedP1 1 5 = 1 := by rw [reducedP1_def, Nat.gcd_one_left, Nat.div_one]
    have hredc : reducedC1 1 5 = 5 := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
    have hL : paramL (1 : ℤ) 1 5 = 1 := by simp [paramL_def, hred1, hredc]
    rw [deltaPlus_def, hL, hredc]; norm_num
  have hρ_pos : 0 < rhoCoeff 0 1 5 1 := rhoCoeff_one_pos hc3 le_rfl (by decide) (by decide)
  have hsin_pos : 0 < Real.sin (Real.pi * 1 / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [mul_one]; exact div_lt_self Real.pi_pos (by norm_num))
  have hI_mono := (strictMonoOn_besselI (by norm_num : (0 : ℝ) ≤ 11 / 2)).monotoneOn
  set α₁ : ℝ := Real.pi * Real.sqrt (107 / 900); set α₂ : ℝ := Real.pi * Real.sqrt (227 / 3600)
  have hα_lt : α₂ < α₁ :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) Real.pi_pos
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₂_pos : 0 < α₂ := by dsimp [α₂]; positivity
  set η : ℝ := (α₁ - α₂) / (2 * α₁); set γ : ℝ := (α₁ - α₂) / 2
  have hη0 : 0 < η := div_pos (sub_pos.mpr hα_lt) (by positivity)
  have hη1 : η ≤ 1 := by dsimp [η]; rw [div_le_one (by positivity)]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hG : 0 < Real.Gamma ((11 / 2 : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  let P₁ : ℝ := (2 / 5) * rhoCoeff 0 1 5 1 *
    (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi * Real.sin (Real.pi * 1 / 5)) *
    (107 / 600 : ℝ) ^ ((11 : ℝ) / 4)
  let C₁ : ℝ := P₁ * ((α₁ / 2) ^ (11 / 2 : ℝ) / (Real.Gamma ((11 / 2 : ℝ) + 1 / 2) *
    Real.sqrt Real.pi) * ((η / 2) ^ ((11 / 2 : ℝ) + 1 / 2) / 2))
  let C₂ : ℝ := ((2 / 5) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi) * 56 *
    (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) +
    2 * 11 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi * (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) / 3) *
    ((α₂ / 2) ^ (11 / 2 : ℝ) / (Real.Gamma ((11 / 2 : ℝ) + 1 / 2) * Real.sqrt Real.pi) * 2)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, P₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max 1 ((2 * C₂ / (C₁ * γ ^ 2)) ^ 2))
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn_gt).le
  refine ⟨n, hn1, ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
  set X : ℝ := 24 * (n : ℝ) - 11
  have hX_pos : 0 < X := by dsimp [X]; linarith
  set x₁ : ℝ := α₁ * Real.sqrt X; set x₂ : ℝ := α₂ * Real.sqrt X
  have hx₁_eq : Real.pi * Real.sqrt (2 * deltaPlus (1 : ℤ) 5 1 1 11 * X / 3) = x₁ := by
    dsimp [x₁, α₁]; rw [hδ1, show 2 * (107 / 600 : ℝ) * X / 3 = (107 / 900 : ℝ) * X by ring,
      Real.sqrt_mul (by norm_num), mul_assoc]
  have hx₂_eq : Real.pi * Real.sqrt (deltaZero 5 11 * X / 6) = x₂ := by
    dsimp [x₂, α₂]; rw [hδ0, show (227 / 600 : ℝ) * X / 6 = (227 / 3600 : ℝ) * X by ring,
      Real.sqrt_mul (by norm_num), mul_assoc]
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hx₂_pos : 0 < x₂ := by dsimp [x₂]; positivity
  have hx_gap : (1 - η) * x₁ = γ * Real.sqrt X + x₂ := by
    dsimp [x₁, x₂, η, γ]; field_simp [hα₁_pos.ne']; ring
  have hx_pow : ∀ α : ℝ, 0 ≤ α →
      (α * Real.sqrt X / 2) ^ (11 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) =
      (α / 2) ^ (11 / 2 : ℝ) := fun α hα ↦ by
    rw [show α * Real.sqrt X / 2 = (α / 2) * Real.sqrt X by ring,
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hX_pos.le, show (1 / 2 : ℝ) * (11 / 2 : ℝ) = (11 : ℝ) / 4 by norm_num]
    field_simp [(Real.rpow_pos_of_pos hX_pos ((11 : ℝ) / 4)).ne']
  have h11_r : ((11 : ℕ) : ℝ) = 11 := by norm_num
  have hrew := diffSigmaTwoBetaPlus_one_sub_diffMainT1 hc3 (by decide : 11 ≤ 12) hn1
    (by rw [hδ0]; norm_num) (a := 0) (b := 1)
  rw [h11_r] at hrew
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one, mul_one] at hrew
  let pref : ℝ := (2 / 5) * rhoCoeff 0 1 5 1 *
    (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi * Real.sin (Real.pi * 1 / 5) / X ^ ((11 : ℝ) / 4))
  let term : ℕ → ℕ → ℝ := fun p r ↦ deltaPlus (1 : ℤ) 5 p r 11 ^ ((11 : ℝ) / 4) *
    ((sumD (1 : ℤ) 5 p 11 (-n) (mPlus (1 : ℤ) 5 p r)).re / (p : ℝ)) *
    Real.besselI (11 / 2 : ℝ)
      (Real.pi / (p : ℝ) * Real.sqrt (2 * deltaPlus (1 : ℤ) 5 p r 11 * X / 3))
  let R : ℕ → Finset ℕ := fun p ↦ (Finset.range (11 * 5 + 1)).filter
    (fun r ↦ 0 < deltaPlus (1 : ℤ) 5 p r 11)
  let P : Finset ℕ := ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 5 ∣ p)).erase 1
  let A : ℝ := pref * ∑ r ∈ (R 1).erase 0, term 1 r
  let B : ℝ := pref * ∑ p ∈ P, ∑ r ∈ R p, term p r
  have hrew' : diffSigmaTwoBetaPlus 11 0 1 5 1 n - diffMainT1 11 0 1 5 n = A + B := by
    rw [hrew]; dsimp [A, B, pref, term, R, P, X]; simp only [Nat.cast_one, div_one, mul_one]; ring
  have hA_lb : C₁ * Real.exp (γ * Real.sqrt X) * Real.exp x₂ ≤ A := by
    have hS_nn : ∀ r ∈ (R 1).erase 0, 0 ≤ term 1 r := fun r hr ↦ by
      have hr0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
      dsimp [term]; rw [sumD_one_one_eq_one hc3, Complex.one_re, Nat.cast_one, div_one, mul_one]
      exact mul_nonneg (Real.rpow_nonneg hr0.le _)
        (Real.besselI_pos (by norm_num) (by positivity)).le
    have hr1 : 1 ∈ (R 1).erase 0 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by decide), by rw [hδ1]; norm_num⟩⟩
    have hsingle := Finset.single_le_sum hS_nn hr1
    have ht1 : term 1 1 =
        deltaPlus (1 : ℤ) 5 1 1 11 ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₁ := by
      dsimp [term]
      rw [sumD_one_one_eq_one hc3, Complex.one_re]
      simp only [Nat.cast_one, div_one, mul_one]
      rw [hx₁_eq]
    rw [ht1] at hsingle
    have hI_lb := besselI_ge_of_poisson (ν := 11 / 2) (x := x₁) (η := η) (by norm_num) hx₁_pos
      hη0 hη1
    calc C₁ * Real.exp (γ * Real.sqrt X) * Real.exp x₂
        = C₁ * Real.exp ((1 - η) * x₁) := by rw [hx_gap, Real.exp_add]; ring
      _ = P₁ * (1 / X ^ ((11 : ℝ) / 4)) * ((x₁ / 2) ^ (11 / 2 : ℝ) /
            (Real.Gamma ((11 / 2 : ℝ) + 1 / 2) * Real.sqrt Real.pi) *
            ((η / 2) ^ ((11 / 2 : ℝ) + 1 / 2) / 2) * Real.exp ((1 - η) * x₁)) := by
          dsimp [C₁, x₁]; rw [← hx_pow α₁ hα₁_pos.le]; ring
      _ ≤ P₁ * (1 / X ^ ((11 : ℝ) / 4)) * Real.besselI (11 / 2 : ℝ) x₁ := by gcongr
      _ = pref * (deltaPlus (1 : ℤ) 5 1 1 11 ^ ((11 : ℝ) / 4) *
            Real.besselI (11 / 2 : ℝ) x₁) := by
          rw [hδ1]; dsimp [P₁, pref]; ring
      _ ≤ A := mul_le_mul_of_nonneg_left hsingle (by dsimp [pref]; positivity)
  have hB_ub : |B| + literalTildeT2 11 5 n ≤ C₂ * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₂ := by
    have hI₂_nn : 0 ≤ Real.besselI (11 / 2 : ℝ) x₂ := (Real.besselI_pos (by norm_num) hx₂_pos).le
    have hp2_term : ∀ p ∈ P, |∑ r ∈ R p, term p r| ≤
        56 * (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ := fun p hp ↦ by
      have hp_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast (by
        have : p ≠ 1 := (Finset.mem_erase.mp hp).1; omega : 2 ≤ p)
      have hl := paramL_pos_and_lt (a := (1 : ℤ)) (p := p) (c := 5) (by decide) hp_mem.2 (by decide)
      have hc1_le := (reducedC1_pos_and_le (p := p) (c := 5) (by decide)).2
      have hterm : ∀ r ∈ R p, |term p r| ≤
          (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ :=
        fun r hr ↦ by
          have hr0 := (Finset.mem_filter.mp hr).2
          have hδ_le : deltaPlus (1 : ℤ) 5 p r 11 ≤ 227 / 600 :=
            hδ0 ▸ deltaPlus_le_deltaZero hl.1 hl.2 hc1_le
          have harg_pos : 0 < Real.pi / (p : ℝ) *
              Real.sqrt (2 * deltaPlus (1 : ℤ) 5 p r 11 * X / 3) := by positivity
          have harg_le : Real.pi / (p : ℝ) *
              Real.sqrt (2 * deltaPlus (1 : ℤ) 5 p r 11 * X / 3) ≤ x₂ := by
            have h1 : Real.pi / (p : ℝ) ≤ Real.pi / 2 :=
              div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hp2
            have h2 : Real.sqrt (2 * deltaPlus (1 : ℤ) 5 p r 11 * X / 3) ≤
                Real.sqrt (2 * (227 / 600 : ℝ) * X / 3) := Real.sqrt_le_sqrt (by gcongr)
            calc _ ≤ (Real.pi / 2) * Real.sqrt (2 * (227 / 600 : ℝ) * X / 3) := by gcongr
              _ = x₂ := by
                  rw [← hx₂_eq, hδ0]
                  have hhalf : Real.pi / 2 = Real.pi * Real.sqrt (1 / 4) := by
                    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                    ring
                  rw [hhalf, mul_assoc, ← Real.sqrt_mul (by norm_num)]; congr 2; ring
          have hIb := hI_mono (Set.mem_Ioi.mpr harg_pos) (Set.mem_Ioi.mpr hx₂_pos) harg_le
          have hD := norm_sumD_div_le 1 5 p 11 (-n) (mPlus (1 : ℤ) 5 p r) hp1
          have hIp_nn : 0 ≤ Real.besselI (11 / 2 : ℝ) (Real.pi / (p : ℝ) *
              Real.sqrt (2 * deltaPlus (1 : ℤ) 5 p r 11 * X / 3)) :=
            (Real.besselI_pos (by norm_num) harg_pos).le
          dsimp [term]
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _), abs_of_nonneg hIp_nn]
          calc _ ≤ (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * 1 * Real.besselI (11 / 2 : ℝ) x₂ := by gcongr
            _ = _ := by rw [mul_one]
      have hcard_r : ((R p).card : ℝ) ≤ 56 :=
        mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      calc |∑ r ∈ R p, term p r| ≤ ∑ r ∈ R p, |term p r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ R p, (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ :=
            Finset.sum_le_sum hterm
        _ = ((R p).card : ℝ) * ((227 / 600 : ℝ) ^ ((11 : ℝ) / 4) *
              Real.besselI (11 / 2 : ℝ) x₂) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 56 * ((227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂) := by gcongr
        _ = _ := by ring
    have hcard_p : (P.card : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))).trans
        (card_filter_Icc_sqrt_le n _)
    have hp2_ub : |B| ≤ (2 / 5) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi) * 56 *
        (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) *
        Real.besselI (11 / 2 : ℝ) x₂ := by
      have hρ2 := abs_rhoCoeff_le_two 0 1 5 1
      have hsin1 := Real.abs_sin_le_one (Real.pi * 1 / 5)
      have hsum_p : |∑ p ∈ P, ∑ r ∈ R p, term p r| ≤
          (n : ℝ) ^ (1 / 2 : ℝ) *
            (56 * (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂) := by
        calc _ ≤ ∑ p ∈ P, |∑ r ∈ R p, term p r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ P, 56 * (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ :=
              Finset.sum_le_sum hp2_term
          _ = (P.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard_p (by positivity)
      dsimp [B, pref]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5),
        abs_div, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi),
        abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
      calc _ ≤ (2 / 5 : ℝ) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi * 1 /
              X ^ ((11 : ℝ) / 4)) *
            ((n : ℝ) ^ (1 / 2 : ℝ) *
              (56 * (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂)) := by
            gcongr
        _ = _ := by ring
    have hT2_eq : literalTildeT2 11 5 n =
        (2 * 11 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi * (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) / 3) *
          (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ := by
      rw [literalTildeT2_def, h11_r, hx₂_eq, hδ0]; dsimp [X]; ring
    have hI₂_ub := besselI_le_of_poisson (ν := 11 / 2) (x := x₂) (by norm_num) hx₂_pos
    calc |B| + literalTildeT2 11 5 n
        ≤ ((2 / 5) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi) * 56 *
              (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) +
            2 * 11 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi *
              (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) / 3) *
          (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ := by
          rw [hT2_eq]
          linarith [hp2_ub, show ((2 / 5) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi) * 56 *
            (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) + 2 * 11 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi *
            (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) / 3) * (n : ℝ) ^ (1 / 2 : ℝ) /
            X ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ =
            (2 / 5) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi) * 56 *
            (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) * (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) *
            Real.besselI (11 / 2 : ℝ) x₂ +
            (2 * 11 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi *
              (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) / 3) *
            (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) * Real.besselI (11 / 2 : ℝ) x₂ by ring]
      _ ≤ ((2 / 5) * 2 * (4 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi) * 56 *
              (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) +
            2 * 11 * (24 : ℝ) ^ ((11 : ℝ) / 4) * Real.pi *
              (227 / 600 : ℝ) ^ ((11 : ℝ) / 4) / 3) *
          (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((11 : ℝ) / 4) *
          ((x₂ / 2) ^ (11 / 2 : ℝ) / (Real.Gamma ((11 / 2 : ℝ) + 1 / 2) * Real.sqrt Real.pi) * 2 *
            Real.exp x₂) := by gcongr
      _ = C₂ * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₂ := by
          dsimp [C₂, x₂]; rw [← hx_pow α₂ hα₂_pos.le]; ring
  have hbeat : C₂ * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₂ <
      C₁ * Real.exp (γ * Real.sqrt X) * Real.exp x₂ :=
    mul_lt_mul_of_pos_right (exp_gap_beats_sqrt (k := 11) (n := n) hC₁_pos hC₂_pos.le hγ_pos
      (by decide) hn1 (lt_of_le_of_lt (le_max_right _ _) hn_gt)) (Real.exp_pos x₂)
  have htri : A - |B| ≤ |A + B| :=
    (by linarith [neg_abs_le B] : A - |B| ≤ A + B).trans (le_abs_self _)
  rw [hrew']; linarith

private lemma modNegInv_one_three : modNegInv 1 3 = 2 := by
  have h1 := mul_modNegInv_modEq_neg_one (h := 1) (p := 3) (by decide)
  have hnn : 0 ≤ modNegInv 1 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_nonneg _ (by decide)
  have hlt : modNegInv 1 3 < 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [one_mul, Int.modEq_iff_dvd] at h1; obtain ⟨q, hq⟩ := h1; omega

private lemma modNegInv_two_three : modNegInv 2 3 = 1 := by
  have h1 := mul_modNegInv_modEq_neg_one (h := 2) (p := 3) (by decide)
  have hnn : 0 ≤ modNegInv 2 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_nonneg _ (by decide)
  have hlt : modNegInv 2 3 < 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [Int.modEq_iff_dvd] at h1; obtain ⟨q, hq⟩ := h1; omega

private lemma sumB_one_three_three_neg_thirtyThree :
    sumB (1 : ℤ) 3 3 3 (-33) 0 = -2 * Complex.I := by
  have hds2 : GaussSum.dedekindSum 2 3 = -1 / 18 := by
    rw [show (2 : ℤ) = -1 + 1 * 3 by norm_num, GaussSum.dedekindSum_add_mul,
      GaussSum.dedekindSum_neg_left, GaussSum.dedekindSum_one_three]; norm_num
  have hcexp : Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show -(Real.pi / 2 : ℝ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    simp
  have hcop : coprimeResidues 3 = {1, 2} := by
    ext x; rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hcx⟩ ↦ by interval_cases x <;> simp_all, by rintro (rfl | rfl) <;> decide⟩
  have hred : reducedP1 3 3 = 1 := by rw [reducedP1_def, Nat.gcd_self, Nat.div_self (by decide)]
  rw [sumB_def, hcop, Finset.sum_pair (by decide), hred]
  simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
    Int.cast_zero, mul_one]
  rw [modNegInv_one_three, modNegInv_two_three]
  simp only [Int.cast_ofNat, Int.cast_one, zero_mul, add_zero, mul_one]
  have hsin1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsin2 : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have he1 : Complex.exp (2 * Real.pi * Complex.I / 3 * (-33)) = 1 := by
    rw [show 2 * Real.pi * Complex.I / 3 * (-33 : ℂ) =
      ((-11 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have he2 : Complex.exp (2 * Real.pi * Complex.I / 3 * (-33 * 2)) = 1 := by
    rw [show 2 * Real.pi * Complex.I / 3 * (-33 * 2 : ℂ) =
      ((-22 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have ho1 : dedekindOmega 1 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 1 ^ 2 * 2 / 3) =
      -Complex.I := by
    rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
    rw [GaussSum.dedekindSum_one_three, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * (((1 / 18 : ℚ) : ℂ))) +
        (-Real.pi * Complex.I * 1 ^ 2 * 2 / 3) = -(Real.pi / 2 : ℝ) * Complex.I by
      push_cast; norm_num; ring, hcexp]
  have ho2 : dedekindOmega 2 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 1 ^ 2 / 3) =
      -Complex.I := by
    rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
    rw [hds2, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * (((-1 / 18 : ℚ) : ℂ))) +
        (-Real.pi * Complex.I * 1 ^ 2 / 3) = -(Real.pi / 2 : ℝ) * Complex.I by
      push_cast; norm_num; ring, hcexp]
  rw [hsin1, hsin2, he1, he2, mul_one, mul_one,
    show (-1 : ℂ) ^ ((1 : ℤ) * 3 + 1) = 1 by norm_num, one_mul,
    div_mul_eq_mul_div, ho1, div_mul_eq_mul_div, ho2]
  have hsq3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 3 / 2 ≠ 0)
  field_simp [hsq3]; ring

/-- Literal disproof of Lemma `\ref{b-main}` (`L864`, `\tilde{T}_0`) for composite modulus
`c = 9` at `k = 3, a = 0, b = 1, β = 3, n = 33`: since `\gcd(3, 9) = 3`, `S_3` reduces to
`c_1 = 3` and `p = 3` enters with Bessel argument `\mu(33)/3 > \mu(33)/9`. -/
theorem not_b_main_literal_T0_composite :
    ∃ n : ℕ, 1 ≤ n ∧ literalTildeT0 3 9 n < |diffSigmaOneBeta 3 0 1 9 3 n| := by
  refine ⟨33, by decide, ?_⟩
  have hgcd : Nat.gcd 3 9 = 3 := by decide
  have hρ : rhoCoeff 0 1 9 3 = 3 / 2 := by
    rw [rhoCoeff_def]; norm_num
    rw [show 2 * Real.pi * 3 / 9 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hsqrt33 : Nat.sqrt 33 = 5 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have hfilt : (Finset.Icc 1 (Nat.sqrt 33)).filter (fun p ↦ 3 ∣ p) = {3} := by
    rw [hsqrt33]; ext x; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨⟨h1, h5⟩, hd⟩ ↦ by interval_cases x <;> simp_all, by rintro rfl; decide⟩
  set r263 : ℝ := (1 / 263 : ℝ) ^ ((3 : ℝ) / 4)
  have hr263_pos : 0 < r263 := by dsimp [r263]; positivity
  set x₁ : ℝ := Real.pi * Real.sqrt 263 / 6; set x₀ : ℝ := x₁ / 3
  have hx1_eq : Real.pi * Real.sqrt (3 * (24 * 33 - 3)) / (6 * 3) = x₁ := by
    rw [show (3 : ℝ) * (24 * 33 - 3) = 9 * 263 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp [x₁]; ring
  have hx0_eq : Real.pi * Real.sqrt (3 * (24 * 33 - 3)) / (6 * 9) = x₀ := by
    dsimp [x₀]; rw [← hx1_eq]; ring
  have hdiff_eq : diffSigmaOneBeta 3 0 1 9 3 33 =
      (4 * Real.pi / 9 * Real.besselI (3 / 2) x₁) * r263 := by
    rw [diffSigmaOneBeta_def, hgcd, show 3 / 3 = 1 by decide, show 9 / 3 = 3 by decide, hρ,
      rootSigmaOneMain_eq_besselSum (by decide) (by decide), hfilt, Finset.sum_singleton]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [show (3 : ℝ) / (24 * 33 - 3) = 1 / 263 by norm_num, hx1_eq,
      sumB_one_three_three_neg_thirtyThree]
    have hpow : (((1 / 263 : ℝ) ^ ((3 : ℝ) / 4) : ℝ) : ℂ) = (r263 : ℂ) := rfl
    have hcmul : 2 * (Real.pi : ℂ) * Complex.I * (r263 : ℂ) *
        ((-2 * Complex.I) / 3 * (Real.besselI (3 / 2) x₁ : ℂ)) =
        ((4 * Real.pi / 3 * r263 * Real.besselI (3 / 2) x₁ : ℝ) : ℂ) := by
      push_cast; linear_combination -(4 * (Real.pi : ℂ) * (r263 : ℂ) *
        (Real.besselI (3 / 2) x₁ : ℂ) / 3) * Complex.I_sq
    rw [show (3 : ℝ) / 2 = (3 / 2 : ℝ) by norm_num, hpow, hcmul, Complex.ofReal_re]; ring
  have hsq263_lo : 16.2 < Real.sqrt 263 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq263_hi : Real.sqrt 263 < 16.3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have hx1_lo : 8.4 < x₁ := by
    dsimp [x₁]; rw [lt_div_iff₀ (by norm_num)]; nlinarith only [hsq263_lo, hpi_lo]
  have hx1_hi : x₁ < 8.6 := by
    dsimp [x₁]; rw [div_lt_iff₀ (by norm_num)]
    nlinarith only [hsq263_lo, hsq263_hi, hpi_lo, hpi_hi]
  have hx0_lo : 2.8 < x₀ := by dsimp [x₀]; linarith only [hx1_lo]
  have hx0_hi : x₀ < 2.87 := by dsimp [x₀]; linarith only [hx1_hi]
  have he_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_x1 : (4060 : ℝ) < Real.exp x₁ := by
    have hexp8 : (2900 : ℝ) < Real.exp 8 := by
      rw [show Real.exp 8 = (Real.exp 1) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
      linarith only [pow_lt_pow_left₀ he_lo (by norm_num) (by decide : 8 ≠ 0),
        show (2900 : ℝ) < (2.71 : ℝ) ^ 8 by norm_num]
    have hsplit : Real.exp 8 * Real.exp (x₁ - 8) = Real.exp x₁ := by
      rw [← Real.exp_add]; congr 1; ring
    have h14 : (1.4 : ℝ) ≤ Real.exp (x₁ - 8) := by
      linarith only [Real.add_one_le_exp (x₁ - 8), hx1_lo]
    nlinarith only [hexp8, hsplit, h14, Real.exp_pos (x₁ - 8)]
  have hI1_lb : (479 : ℝ) < Real.besselI (3 / 2) x₁ := by
    rw [Real.besselI_three_halves (by linarith only [hx1_lo])]
    have hsq_rad : (0.073 : ℝ) < 2 / (Real.pi * x₁) := by
      rw [lt_div_iff₀ (by nlinarith only [hpi_lo, hx1_lo])]
      nlinarith only [hpi_lo, hpi_hi, hx1_lo, hx1_hi]
    have hsq_lb : (0.27 : ℝ) < Real.sqrt (2 / (Real.pi * x₁)) :=
      Real.lt_sqrt_of_sq_lt (by linarith only [hsq_rad, show (0.27 : ℝ) ^ 2 < 0.073 by norm_num])
    have hcosh_lb : (0.4375 : ℝ) * Real.exp x₁ < Real.cosh x₁ - Real.sinh x₁ / x₁ := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hcoef : (0.875 : ℝ) < 1 - 1 / x₁ := by
        have h18 : 1 / x₁ < 0.125 := by
          rw [div_lt_iff₀ (by linarith only [hx1_lo])]; linarith only [hx1_lo]
        linarith only [h18]
      have h1 := mul_lt_mul_of_pos_right hcoef (Real.exp_pos x₁)
      have h2 : 0 ≤ (1 + 1 / x₁) * Real.exp (-x₁) := by positivity
      have heq : (Real.exp x₁ + Real.exp (-x₁)) / 2 - (Real.exp x₁ - Real.exp (-x₁)) / 2 / x₁ =
          ((1 - 1 / x₁) * Real.exp x₁ + (1 + 1 / x₁) * Real.exp (-x₁)) / 2 := by
        field_simp [(by linarith only [hx1_lo] : x₁ ≠ 0)]; ring
      rw [heq]; linarith only [h1, h2]
    nlinarith only [hsq_lb, hcosh_lb, hexp_x1, Real.exp_pos x₁,
      show (479 : ℝ) < 0.27 * (0.4375 * 4060) by norm_num]
  have hI0_ub : Real.besselI (3 / 2) x₀ < 5.05 := by
    have hexp_x0 : Real.exp x₀ < 20.2 := by
      have hle : Real.exp x₀ ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith only [hx0_hi])
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num] at hle
      have h3 := pow_lt_pow_left₀ he_hi (Real.exp_pos _).le (by decide : 3 ≠ 0)
      linarith only [hle, h3, show (2.72 : ℝ) ^ 3 < 20.2 by norm_num]
    have hle := besselI_three_halves_le (by linarith only [hx0_lo] : 0 < x₀)
    have hsq_lb : (4 : ℝ) < Real.sqrt (2 * Real.pi * x₀) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith only [hpi_lo, hx0_lo])
    have hdiv : Real.exp x₀ / Real.sqrt (2 * Real.pi * x₀) < 20.2 / 4 :=
      (div_lt_div_of_pos_right hexp_x0 (by linarith only [hsq_lb])).trans_le
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_lb.le)
    linarith only [hle, hdiv, show (20.2 : ℝ) / 4 = 5.05 by norm_num]
  have hdiff_lb : (665 : ℝ) * r263 < |diffSigmaOneBeta 3 0 1 9 3 33| := by
    rw [hdiff_eq, abs_of_pos (mul_pos (mul_pos (by positivity)
      (by linarith only [hI1_lb])) hr263_pos)]
    have ha : (1.39 : ℝ) < 4 * Real.pi / 9 := by linarith only [hpi_lo]
    exact mul_lt_mul_of_pos_right (by nlinarith only [ha, hI1_lb]) hr263_pos
  have hratio : (3 : ℝ) ^ ((3 : ℝ) / 4) / (24 * 33 - 3 : ℝ) ^ ((3 : ℝ) / 4) = r263 := by
    rw [← Real.div_rpow (by norm_num) (by norm_num),
      show (3 : ℝ) / (24 * 33 - 3) = 1 / 263 by norm_num]
  have hT0_eq : literalTildeT0 3 9 33 =
      (16 * (1 + Real.log 4) * Real.sqrt 33 /
        (9 * (1 - Real.pi ^ 2 / 24)) * Real.besselI (3 / 2) x₀) * r263 := by
    rw [literalTildeT0_def]; simp only [Nat.cast_ofNat]
    rw [show ((9 : ℝ) - 1) / 2 = 4 by norm_num, hx0_eq,
      show (33 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 33 by rw [Real.sqrt_eq_rpow]]
    have hden1 : (9 * (1 - Real.pi ^ 2 / 24) : ℝ) ≠ 0 :=
      (mul_pos (by norm_num) one_sub_pi_sq_div_24_pos).ne'
    have hden2 : ((24 * 33 - 3 : ℝ) ^ ((3 : ℝ) / 4)) ≠ 0 := by positivity
    calc _ = (16 * (1 + Real.log 4) * Real.sqrt 33 / (9 * (1 - Real.pi ^ 2 / 24)) *
            Real.besselI (3 / 2) x₀) *
          ((3 : ℝ) ^ ((3 : ℝ) / 4) / (24 * 33 - 3 : ℝ) ^ ((3 : ℝ) / 4)) := by
            field_simp [hden1, hden2]
      _ = _ := by rw [hratio]
  have hT0_ub : literalTildeT0 3 9 33 < (364 : ℝ) * r263 := by
    rw [hT0_eq]
    have hlog_nn : 0 ≤ 1 + Real.log 4 := by
      linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hlog_le : 1 + Real.log 4 ≤ 4 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsq33 : Real.sqrt 33 < 5.8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hden_lb : (0.58 : ℝ) < 1 - Real.pi ^ 2 / 24 := by nlinarith only [hpi_hi, hpi_lo]
    have hnum_le : 16 * (1 + Real.log 4) * Real.sqrt 33 < 371.2 := by
      have h1 : 16 * (1 + Real.log 4) * Real.sqrt 33 ≤ 16 * 4 * Real.sqrt 33 := by gcongr
      linarith only [h1, hsq33]
    have hfac : 16 * (1 + Real.log 4) * Real.sqrt 33 / (9 * (1 - Real.pi ^ 2 / 24)) < 72 := by
      rw [div_lt_iff₀ (by linarith only [hden_lb])]; linarith only [hnum_le, hden_lb]
    have hI0_nn : 0 ≤ Real.besselI (3 / 2) x₀ :=
      (Real.besselI_pos (by norm_num) (by linarith only [hx0_lo])).le
    have hprod : 16 * (1 + Real.log 4) * Real.sqrt 33 / (9 * (1 - Real.pi ^ 2 / 24)) *
        Real.besselI (3 / 2) x₀ < 364 := by
      have h1 := mul_lt_mul' hfac.le hI0_ub hI0_nn (by norm_num)
      linarith only [h1, show (72 : ℝ) * 5.05 = 363.6 by norm_num]
    exact mul_lt_mul_of_pos_right hprod hr263_pos
  nlinarith only [hdiff_lb, hT0_ub, hr263_pos]

/-- Literal disproof of Lemma `\ref{b-main}` (`L875`, `\tilde{T}_3`, and `L1184`) at
`k = 5, a = 0, b = 1, c = 5`: the extraneous `n^{1/2}` factor in `\tilde{T}_3` makes
`diffMainT1 5 0 1 5 n ≤ literalTildeT3 5 5 n` for all `n ≥ 1`. -/
theorem not_b_main_literal_T3_dominates :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → diffMainT1 5 0 1 5 n ≤ literalTildeT3 5 5 n := by
  refine ⟨1, fun n hn ↦ ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h24nk : 0 < 24 * (n : ℝ) - 5 := by linarith
  have hδ0 : 0 < deltaZero 5 5 := deltaZero_pos (Or.inl ⟨by decide, by decide⟩)
  have hnsqrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hcoeff : rhoCoeff 0 1 5 1 * (8 * Real.sin (Real.pi / 5) / 5) ≤
      2 * 5 * (n : ℝ) ^ (1 / 2 : ℝ) / 3 := by
    have hρ0 : 0 ≤ rhoCoeff 0 1 5 1 :=
      (rhoCoeff_one_pos (by decide) le_rfl (by decide) (by decide)).le
    have hρ2 : rhoCoeff 0 1 5 1 ≤ 2 := (abs_le.mp (abs_rhoCoeff_le_two 0 1 5 1)).2
    have hsin0 : 0 ≤ Real.sin (Real.pi / 5) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by norm_num))
    have hsin1 : Real.sin (Real.pi / 5) ≤ 1 := Real.sin_le_one _
    have h1 : rhoCoeff 0 1 5 1 * (8 * Real.sin (Real.pi / 5) / 5) ≤ 2 * (8 * 1 / 5) := by gcongr
    linarith
  let tail : ℝ := (24 : ℝ) ^ ((5 : ℝ) / 4) * Real.pi * deltaZero 5 5 ^ ((5 : ℝ) / 4) /
      (24 * (n : ℝ) - 5) ^ ((5 : ℝ) / 4) *
    Real.besselI ((5 : ℝ) / 2) (Real.pi * Real.sqrt (2 * deltaZero 5 5 * (24 * (n : ℝ) - 5) / 3))
  have htail_nn : 0 ≤ tail := by
    have hI := Real.besselI_pos (by norm_num : (-1 : ℝ) < 5 / 2) (by positivity :
      0 < Real.pi * Real.sqrt (2 * deltaZero 5 5 * (24 * (n : ℝ) - 5) / 3))
    dsimp [tail]; positivity
  rw [diffMainT1_def, literalTildeT3_def]; simp only [Nat.cast_ofNat]
  have hl : rhoCoeff 0 1 5 1 * (8 * (24 : ℝ) ^ ((5 : ℝ) / 4) * Real.pi *
        deltaZero 5 5 ^ ((5 : ℝ) / 4) * Real.sin (Real.pi / 5) /
        (5 * (24 * (n : ℝ) - 5) ^ ((5 : ℝ) / 4))) *
      Real.besselI ((5 : ℝ) / 2)
        (Real.pi * Real.sqrt (2 * deltaZero 5 5 * (24 * (n : ℝ) - 5) / 3)) =
      (rhoCoeff 0 1 5 1 * (8 * Real.sin (Real.pi / 5) / 5)) * tail := by dsimp [tail]; ring
  have hr : 2 * 5 * (24 : ℝ) ^ ((5 : ℝ) / 4) * Real.pi * deltaZero 5 5 ^ ((5 : ℝ) / 4) *
        (n : ℝ) ^ (1 / 2 : ℝ) / (3 * (24 * (n : ℝ) - 5) ^ ((5 : ℝ) / 4)) *
      Real.besselI ((5 : ℝ) / 2)
        (Real.pi * Real.sqrt (2 * deltaZero 5 5 * (24 * (n : ℝ) - 5) / 3)) =
      (2 * 5 * (n : ℝ) ^ (1 / 2 : ℝ) / 3) * tail := by dsimp [tail]; ring
  rw [hl, hr]; exact mul_le_mul_of_nonneg_right hcoeff htail_nn

end Papers.arxiv_2304_06316
