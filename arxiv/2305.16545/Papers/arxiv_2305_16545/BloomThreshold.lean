module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Coleman, David Torres Ramos, Vihan
   Lakshman, Chen Luo, Anshumali Shrivastava, "CARAMEL: A Succinct Read-Only Lookup Table via
   Compressed Static Functions", arXiv:2305.16545, https://arxiv.org/abs/2305.16545. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2305_16545.CodingEntropy
public import Papers.arxiv_2305_16545.Defs

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CARAMEL: Entropy Threshold for Bloom-Enhanced CSFs (Theorem 2)

This module formalizes Section 4.1 (`main.tex:474-490`) and Appendix A (`main.tex:731-772`) of
`arXiv:2305.16545`, establishing the exact analytic properties of the Bloom-filter threshold, the
repaired finite-`N` and asymptotic versions of Theorem 2, and
concrete compiling counterexamples documenting the literal-statement discrepancies in the source
preprint.

## Main definitions

* `Papers.arxiv_2305_16545.pmfExpect`: finite expectation `∑ ω, (p ω).toReal * g ω`.
* `Papers.arxiv_2305_16545.binomialPMF`: concrete `Binomial(n, ε)` distribution modeling the
  false-positive count `f'₀`.
* `Papers.arxiv_2305_16545.csfCodeCost`, `csfTotalCost`, `bloomCodeCost`, `bloomTotalCost`:
  exact cost models `C_C` and `C_B` (`main.tex:477, 481, 738, 742`).

## Main results

* `Papers.arxiv_2305_16545.bloomThresholdRatio_min_at_optimal`: unique global optimality of
  `ε⋆ = (c / (δ ln 2)) * ((1 - α) / α)`.
* `Papers.arxiv_2305_16545.bloomThresholdRatio_at_optimal_le_one_always`: algebraic identity
  `Φ(α, δ, ε⋆) = ε⋆ (1 - ln ε⋆) ≤ 1` for all `α ∈ (0, 1)`, `δ > 0`, showing why `ε⋆ ≤ 1` is the
  actual binding threshold (`α ≥ c / (c + δ ln 2)`, ≈ `65.6%` for `δ = 1.089`).
* `Papers.arxiv_2305_16545.when_does_bloom_help_codeCost`,
  `when_does_bloom_help_fullCost`, `when_does_bloom_help_asymptotic`: sharp repaired versions of
  Theorem 2 (`\label{thm:when_does_bloom_help}`, `main.tex:487-490, 731-735`).
* Formalization-note counterexamples: `literal_thm2_vacuous_invalid_fpr_counterexample`,
  `sec4_missing_delta_suboptimal_counterexample`,
  `arbitrary_huffman_tiebreak_depth_jump_counterexample`, `maxdepth_iff_min_freq_counterexample`.
-/

public section

namespace Papers.arxiv_2305_16545

open Cslib.Algorithms.Lean.Huffman
open scoped BigOperators

section CostModelAndExpectation

/-- Finite expectation of a real-valued random variable `g` under a `PMF` on a finite sample
space `Ω`. -/
noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (p : PMF Ω) (g : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω).toReal * g ω

theorem pmfExpect_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (a : ℝ) :
    pmfExpect p (fun _ => a) = a := by
  simp only [pmfExpect, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

theorem pmfExpect_add {Ω : Type*} [Fintype Ω] (p : PMF Ω) (g h : Ω → ℝ) :
    pmfExpect p (fun ω => g ω + h ω) = pmfExpect p g + pmfExpect p h := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

theorem pmfExpect_mul_left {Ω : Type*} [Fintype Ω] (p : PMF Ω) (a : ℝ) (g : Ω → ℝ) :
    pmfExpect p (fun ω => a * g ω) = a * pmfExpect p g := by
  simp only [pmfExpect, Finset.mul_sum, mul_left_comm]

theorem pmfExpect_mono {Ω : Type*} [Fintype Ω] (p : PMF Ω) {g h : Ω → ℝ}
    (hle : ∀ ω, g ω ≤ h ω) : pmfExpect p g ≤ pmfExpect p h :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) ENNReal.toReal_nonneg

/-- Concrete `Binomial(n, ε)` distribution on `Fin (n + 1)` modeling the false-positive count
`f'₀` among `n = f₀` keys with value `v₀` passing a Bloom filter of false-positive rate `ε`. -/
noncomputable def binomialPMF (n : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : PMF (Fin (n + 1)) :=
  PMF.ofFintype
    (fun k : Fin (n + 1) =>
      ENNReal.ofReal ((Nat.choose n k.1 : ℝ) * ε ^ k.1 * (1 - ε) ^ (n - k.1))) <| by
    have hnonneg : ∀ k : Fin (n + 1),
        0 ≤ (Nat.choose n k.1 : ℝ) * ε ^ k.1 * (1 - ε) ^ (n - k.1) := fun k => by
      have h1' : 0 ≤ 1 - ε := sub_nonneg.mpr h1
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnonneg k]
    have hsum :
        (∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * ε ^ k.1 * (1 - ε) ^ (n - k.1)) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ) * ε ^ k * (1 - ε) ^ (n - k))]
      calc
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * ε ^ k * (1 - ε) ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), ε ^ k * (1 - ε) ^ (n - k) * (Nat.choose n k : ℝ) :=
              Finset.sum_congr rfl fun k _ => by ring
        _ = (ε + (1 - ε)) ^ n := (add_pow ε (1 - ε) n).symm
        _ = 1 := by rw [add_sub_cancel, one_pow]
    rw [hsum, ENNReal.ofReal_one]

private theorem choose_succ_mul_succ (m k : ℕ) :
    Nat.choose (m + 1) (k + 1) * (k + 1) = (m + 1) * Nat.choose m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      calc
        Nat.choose (m + 2) (k + 2) * (k + 2)
          = Nat.choose (m + 1) (k + 1) * (k + 2) + Nat.choose (m + 1) (k + 2) * (k + 2) := by
              rw [Nat.choose_succ_succ, Nat.add_mul]
        _ = (Nat.choose (m + 1) (k + 1) * (k + 1) + Nat.choose (m + 1) (k + 1)) +
              Nat.choose (m + 1) (k + 2) * (k + 2) := by
              rw [Nat.mul_succ]
        _ = ((m + 1) * Nat.choose m k + (Nat.choose m k + Nat.choose m (k + 1))) +
              (m + 1) * Nat.choose m (k + 1) := by
              rw [h1, h2, Nat.choose_succ_succ]
        _ = (m + 2) * Nat.choose (m + 1) (k + 1) := by
              rw [Nat.choose_succ_succ]; ring

/-- The expected value of `Binomial(n, ε)` equals `ε * n` (`E[f'₀] = ε f₀`, `main.tex:756`). -/
theorem pmfExpect_binomialPMF (n : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    pmfExpect (binomialPMF n h0 h1) (fun k => (k.1 : ℝ)) = ε * (n : ℝ) := by
  have h1' : 0 ≤ 1 - ε := sub_nonneg.mpr h1
  have htoReal : ∀ k : Fin (n + 1),
      (binomialPMF n h0 h1 k).toReal =
        (Nat.choose n k.1 : ℝ) * ε ^ k.1 * (1 - ε) ^ (n - k.1) := fun k => by
    simp only [binomialPMF, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (by positivity)
  simp only [pmfExpect, htoReal]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (Nat.choose n k : ℝ) * ε ^ k * (1 - ε) ^ (n - k) * (k : ℝ))]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) (k + 1) : ℝ) * ε ^ (k + 1) * (1 - ε) ^ (m + 1 - (k + 1)) *
            ((k + 1 : ℕ) : ℝ) =
          ε * ((m + 1 : ℕ) : ℝ) *
            ((Nat.choose m k : ℝ) * ε ^ k * (1 - ε) ^ (m - k)) := by
      intro k _
      have hch : (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
        exact_mod_cast choose_succ_mul_succ m k
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, pow_succ]
      calc
        (Nat.choose (m + 1) (k + 1) : ℝ) * (ε ^ k * ε) * (1 - ε) ^ (m - k) * ((k + 1 : ℕ) : ℝ)
          = ((Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (ε * ε ^ k * (1 - ε) ^ (m - k)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) *
              (ε * ε ^ k * (1 - ε) ^ (m - k)) := by rw [hch]
        _ = ε * ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * ε ^ k * (1 - ε) ^ (m - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 :
        (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ε ^ k * (1 - ε) ^ (m - k)) = 1 := by
      calc
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * ε ^ k * (1 - ε) ^ (m - k)
          = ∑ k ∈ Finset.range (m + 1), ε ^ k * (1 - ε) ^ (m - k) * (Nat.choose m k : ℝ) :=
              Finset.sum_congr rfl fun k _ => by ring
        _ = (ε + (1 - ε)) ^ m := (add_pow ε (1 - ε) m).symm
        _ = 1 := by rw [add_sub_cancel, one_pow]
    rw [hsum1, mul_one]

/-- Filtered frequency function obtained by replacing the dominant value `v₀`'s count with `f'₀`
(`F' = {f'₀, f₁, ..., f_{z-1}}`, `main.tex:751`). -/
def filteredFreq {Val : Type*} [DecidableEq Val] (f : Val → ℕ) (v₀ : Val) (f'₀ : ℕ) : Val → ℕ :=
  fun v => if v = v₀ then f'₀ else f v

/-- Core CSF cost excluding the canonical Huffman length-header term `D_e`:
`δ * ∑ f_i l_i + D_V` (`main.tex:477, 738`). -/
noncomputable def csfCodeCost {Val : Type*} (δ : ℝ) (T : CodeTree Val) (f : Val → ℕ)
    (D_V : ℝ) : ℝ :=
  δ * ((T.weightedPathLength f : ℕ) : ℝ) + D_V

/-- Full CSF cost `C_C = δ * ∑ f_i l_i + D_V + D_e` (`main.tex:477, 738`), where
`D_e = z * ⌈log₂ l_max⌉`. -/
noncomputable def csfTotalCost {Val : Type*} (δ : ℝ) (T : CodeTree Val) (f : Val → ℕ)
    (D_V : ℝ) (z : ℕ) : ℝ :=
  csfCodeCost δ T f D_V + (huffmanDictHeaderBits z T.maxDepth : ℝ)

/-- Core Bloom-enhanced CSF cost excluding the canonical Huffman length-header term `D_{e'}`:
`δ * ∑ f'_i l'_i + D_V + c * log₂(1/ε) * (N - f₀)` (`main.tex:481, 742`). -/
noncomputable def bloomCodeCost {Val : Type*} (δ c ε : ℝ) (T' : CodeTree Val) (f' : Val → ℕ)
    (D_V : ℝ) (nonDomCount : ℕ) : ℝ :=
  δ * ((T'.weightedPathLength f' : ℕ) : ℝ) + D_V + bloomFilterBits c ε nonDomCount

/-- Full Bloom-enhanced CSF cost `C_B = δ * ∑ f'_i l'_i + D_V + D_{e'} + c * log₂(1/ε) * (N - f₀)`
(`main.tex:481, 742`). -/
noncomputable def bloomTotalCost {Val : Type*} (δ c ε : ℝ) (T' : CodeTree Val) (f' : Val → ℕ)
    (D_V : ℝ) (z nonDomCount : ℕ) : ℝ :=
  bloomCodeCost δ c ε T' f' D_V nonDomCount + (huffmanDictHeaderBits z T'.maxDepth : ℝ)

end CostModelAndExpectation

section AnalyticThreshold

/-- Positivity of `optimalBloomFPR c δ α` on `0 < c`, `0 < δ`, `0 < α < 1`. -/
theorem optimalBloomFPR_pos {c δ α : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < optimalBloomFPR c δ α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  rw [optimalBloomFPR_eq_div_log]
  positivity

/-- Exact algebraic identity:
`bloomThresholdRatio c δ α ε = ε⋆ * ln(1 / ε) + ε` where `ε⋆ = optimalBloomFPR c δ α`. -/
theorem bloomThresholdRatio_eq_mul_log {c δ α ε : ℝ} (hδ : 0 < δ) (hα0 : 0 < α) :
    bloomThresholdRatio c δ α ε =
      optimalBloomFPR c δ α * Real.log (1 / ε) + ε := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [bloomThresholdRatio_eq_add, optimalBloomFPR_eq_div_log, Real.logb]
  field_simp [hlog2, ne_of_gt hδ, ne_of_gt hα0]

/-- Exact value at `ε = ε⋆`: `bloomThresholdRatio c δ α ε⋆ = ε⋆ * (1 - ln ε⋆)`. -/
theorem bloomThresholdRatio_at_optimal_eq {c δ α : ℝ} (hδ : 0 < δ) (hα0 : 0 < α) :
    bloomThresholdRatio c δ α (optimalBloomFPR c δ α) =
      optimalBloomFPR c δ α * (1 - Real.log (optimalBloomFPR c δ α)) := by
  rw [bloomThresholdRatio_eq_mul_log hδ hα0, one_div, Real.log_inv]
  ring

/-- **Unique Global Minimizer of the Bloom Threshold Ratio (`main.tex:768-770`)**:
for `0 < c`, `0 < δ`, `0 < α < 1`, `ε⋆ = (c / (δ ln 2)) * ((1 - α) / α)` uniquely minimizes
`ε ↦ bloomThresholdRatio c δ α ε` over all `ε > 0`. -/
theorem bloomThresholdRatio_min_at_optimal {c δ α ε : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    bloomThresholdRatio c δ α (optimalBloomFPR c δ α) ≤ bloomThresholdRatio c δ α ε := by
  set x := optimalBloomFPR c δ α
  have hx : 0 < x := optimalBloomFPR_pos hc hδ hα0 hα1
  rw [bloomThresholdRatio_eq_mul_log hδ hα0, bloomThresholdRatio_eq_mul_log hδ hα0]
  have hdiff : x * Real.log (1 / ε) + ε - (x * Real.log (1 / x) + x) =
      x * (ε / x - 1 - Real.log (ε / x)) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div (ne_of_gt hε) (ne_of_gt hx)]
    field_simp [ne_of_gt hx]
    ring
  have hlog : Real.log (ε / x) ≤ ε / x - 1 := Real.log_le_sub_one_of_pos (div_pos hε hx)
  have hnonneg : 0 ≤ x * (ε / x - 1 - Real.log (ε / x)) :=
    mul_nonneg (le_of_lt hx) (by linarith)
  linarith

/-- Strict optimality at `ε ≠ ε⋆`: any `ε > 0` with `ε ≠ ε⋆` gives a strictly larger threshold
ratio than `ε⋆`. -/
theorem bloomThresholdRatio_lt_of_ne_optimal {c δ α ε : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hne : ε ≠ optimalBloomFPR c δ α) :
    bloomThresholdRatio c δ α (optimalBloomFPR c δ α) < bloomThresholdRatio c δ α ε := by
  set x := optimalBloomFPR c δ α
  have hx : 0 < x := optimalBloomFPR_pos hc hδ hα0 hα1
  rw [bloomThresholdRatio_eq_mul_log hδ hα0, bloomThresholdRatio_eq_mul_log hδ hα0]
  have hdiff : x * Real.log (1 / ε) + ε - (x * Real.log (1 / x) + x) =
      x * (ε / x - 1 - Real.log (ε / x)) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div (ne_of_gt hε) (ne_of_gt hx)]
    field_simp [ne_of_gt hx]
    ring
  have hratio_ne : ε / x ≠ 1 := fun h => hne ((div_eq_one_iff_eq (ne_of_gt hx)).mp h)
  have hlog : Real.log (ε / x) < ε / x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hε hx) hratio_ne
  have hpos : 0 < x * (ε / x - 1 - Real.log (ε / x)) := mul_pos hx (by linarith)
  linarith

/-- **Key Algebraic Identity (Formalization Note for `main.tex:488, 733`)**:
for EVERY `0 < c`, `0 < δ`, `0 < α < 1`, the threshold inequality
`bloomThresholdRatio c δ α (optimalBloomFPR c δ α) ≤ 1` holds unconditionally (because
`x (1 - ln x) ≤ 1` for all `x > 0`), with strict inequality `< 1` iff `ε⋆ ≠ 1`! -/
theorem bloomThresholdRatio_at_optimal_le_one_always {c δ α : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    bloomThresholdRatio c δ α (optimalBloomFPR c δ α) ≤ 1 := by
  have hmin := bloomThresholdRatio_min_at_optimal hc hδ hα0 hα1 (by norm_num : (0 : ℝ) < 1)
  have hat1 : bloomThresholdRatio c δ α 1 = 1 := bloomThresholdRatio_one c δ α
  linarith

/-- Strict inequality `bloomThresholdRatio c δ α ε⋆ < 1` whenever `ε⋆ ≠ 1`. -/
theorem bloomThresholdRatio_at_optimal_lt_one_of_ne_one {c δ α : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hα0 : 0 < α) (hα1 : α < 1) (hne : optimalBloomFPR c δ α ≠ 1) :
    bloomThresholdRatio c δ α (optimalBloomFPR c δ α) < 1 := by
  have hlt := bloomThresholdRatio_lt_of_ne_optimal hc hδ hα0 hα1
    (by norm_num : (0 : ℝ) < 1) hne.symm
  have hat1 : bloomThresholdRatio c δ α 1 = 1 := bloomThresholdRatio_one c δ α
  linarith

/-- Exact threshold characterization for validity `ε⋆ ≤ 1`:
`optimalBloomFPR c δ α ≤ 1 ↔ c / (c + δ * ln 2) ≤ α`. -/
theorem optimalBloomFPR_le_one_iff {c δ α : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hα0 : 0 < α) :
    optimalBloomFPR c δ α ≤ 1 ↔ c / (c + δ * Real.log 2) ≤ α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < c + δ * Real.log 2 := by positivity
  have hdl : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  rw [optimalBloomFPR_eq_div_log, div_mul_div_comm, div_le_one (mul_pos hdl hα0), div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Strict validity characterization `ε⋆ < 1 ↔ c / (c + δ * ln 2) < α`. -/
theorem optimalBloomFPR_lt_one_iff {c δ α : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hα0 : 0 < α) :
    optimalBloomFPR c δ α < 1 ↔ c / (c + δ * Real.log 2) < α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < c + δ * Real.log 2 := by positivity
  have hdl : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  rw [optimalBloomFPR_eq_div_log, div_mul_div_comm, div_lt_one (mul_pos hdl hα0), div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- When `ε⋆ ≥ 1` (equivalently `α ≤ c / (c + δ ln 2)`), EVERY valid false-positive rate
`ε ∈ (0, 1)` satisfies `1 < bloomThresholdRatio c δ α ε` strictly! -/
theorem one_lt_bloomThresholdRatio_of_one_le_optimal {c δ α ε : ℝ} (hδ : 0 < δ)
    (hα0 : 0 < α) (hge : 1 ≤ optimalBloomFPR c δ α) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < bloomThresholdRatio c δ α ε := by
  rw [bloomThresholdRatio_eq_mul_log hδ hα0]
  have hinv_gt : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos hinv_gt
  have hstep1 : Real.log (1 / ε) ≤ optimalBloomFPR c δ α * Real.log (1 / ε) := by
    nlinarith
  have hlog_gt : 1 - ε < Real.log (1 / ε) := by
    have hlt := Real.log_lt_sub_one_of_pos hε0 (ne_of_lt hε1)
    rw [one_div, Real.log_inv]
    linarith
  linarith

/-- Practical interpretation verification (`main.tex:523`): for `c = 1.44` and `δ = 1.089`
(`s = 3`, `main.tex:301`), the true validity threshold `c / (c + δ ln 2)` lies strictly between
`65%` and `66%` (`≈ 65.6%`). -/
theorem practical_threshold_approx_65_percent :
    (65 / 100 : ℝ) < bloomConst / (bloomConst + (1089 / 1000 : ℝ) * Real.log 2) ∧
      bloomConst / (bloomConst + (1089 / 1000 : ℝ) * Real.log 2) < (66 / 100 : ℝ) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hden : 0 < bloomConst + (1089 / 1000 : ℝ) * Real.log 2 := by
    rw [bloomConst_eq_rat]; linarith
  constructor
  · rw [lt_div_iff₀ hden, bloomConst_eq_rat]; linarith
  · rw [div_lt_iff₀ hden, bloomConst_eq_rat]; linarith

end AnalyticThreshold

section AppendixProofSteps

variable {Val : Type*}

/-- Step 1 of Appendix A (`main.tex:750`): by Huffman optimality for the filtered frequencies
`F' = filteredFreq f v₀ f'₀`, any Huffman tree `T'` for `F'` has weighted path length at most that
of the original tree `T` evaluated under `F'`. -/
theorem huffman_filtered_wpl_le [DecidableEq Val] {syms : List Val} {f : Val → ℕ}
    {v₀ : Val} {f'₀ : ℕ} {T T' : CodeTree Val}
    (hbuild' : IsHuffmanBuild (filteredFreq f v₀ f'₀) (syms.map .leaf) T')
    (hperm : T.leaves.Perm syms) :
    T'.weightedPathLength (filteredFreq f v₀ f'₀) ≤
      T.weightedPathLength (filteredFreq f v₀ f'₀) :=
  hbuild'.weightedPathLength_le T hperm

/-- Exact difference identity (`main.tex:754-755`): changing only `v₀`'s frequency from `f v₀` to
`f'₀` changes `T.weightedPathLength` by `(f'₀ - f v₀) * codeTreeLength T v₀`. -/
theorem weightedPathLength_filteredFreq_sub [DecidableEq Val] {s : Finset Val}
    {v₀ : Val} (hv₀ : v₀ ∈ s) {T : CodeTree Val} (hperm : T.leaves.Perm s.toList)
    (f : Val → ℕ) (f'₀ : ℕ) :
    ((T.weightedPathLength (filteredFreq f v₀ f'₀) : ℕ) : ℝ) -
        ((T.weightedPathLength f : ℕ) : ℝ) =
      ((f'₀ : ℝ) - (f v₀ : ℝ)) * (codeTreeLength T v₀ : ℝ) := by
  rw [weightedPathLength_eq_finsetSum hperm (filteredFreq f v₀ f'₀),
    weightedPathLength_eq_finsetSum hperm f]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hsingle : ∑ v ∈ s,
        ((filteredFreq f v₀ f'₀ v : ℝ) * (codeTreeLength T v : ℝ) -
          (f v : ℝ) * (codeTreeLength T v : ℝ)) =
      ((filteredFreq f v₀ f'₀ v₀ : ℝ) * (codeTreeLength T v₀ : ℝ) -
        (f v₀ : ℝ) * (codeTreeLength T v₀ : ℝ)) := by
    refine Finset.sum_eq_single v₀ ?_ (fun h => absurd hv₀ h)
    intro v _ hne
    simp [filteredFreq, hne]
  rw [hsingle]
  simp only [filteredFreq, ↓reduceIte]
  ring

/-- Core expectation bound (`main.tex:753-757`): for any finite probability distribution `p` on `Ω`
with false-positive count `fp : Ω → ℕ` satisfying `E[fp] = ε * f v₀`, and any family of Huffman
trees `T' ω` for `filteredFreq f v₀ (fp ω)`:
`E[bloomCodeCost] - csfCodeCost ≤ δ * (ε - 1) * f v₀ * l₀ + c * log₂(1/ε) * (N - f v₀)`. -/
theorem expected_bloomCodeCost_sub_csfCodeCost_le [DecidableEq Val] {Ω : Type*} [Fintype Ω]
    {s : Finset Val} {v₀ : Val} (hv₀ : v₀ ∈ s) {f : Val → ℕ}
    {T : CodeTree Val} (hperm : T.leaves.Perm s.toList)
    {δ c ε D_V : ℝ} (hδ : 0 ≤ δ) (nonDomCount : ℕ)
    (p : PMF Ω) (fp : Ω → ℕ) (hmean : pmfExpect p (fun ω => (fp ω : ℝ)) = ε * (f v₀ : ℝ))
    (T' : Ω → CodeTree Val)
    (hbuild' : ∀ ω, IsHuffmanBuild (filteredFreq f v₀ (fp ω)) (s.toList.map .leaf) (T' ω)) :
    pmfExpect p (fun ω =>
        bloomCodeCost δ c ε (T' ω) (filteredFreq f v₀ (fp ω)) D_V nonDomCount) -
        csfCodeCost δ T f D_V ≤
      δ * (ε - 1) * (f v₀ : ℝ) * (codeTreeLength T v₀ : ℝ) +
        bloomFilterBits c ε nonDomCount := by
  have hpt : ∀ ω,
      bloomCodeCost δ c ε (T' ω) (filteredFreq f v₀ (fp ω)) D_V nonDomCount ≤
        csfCodeCost δ T f D_V + bloomFilterBits c ε nonDomCount +
          δ * ((fp ω : ℝ) - (f v₀ : ℝ)) * (codeTreeLength T v₀ : ℝ) := by
    intro ω
    have hwpl_nat := huffman_filtered_wpl_le (hbuild' ω) hperm
    have hwpl_real : (( (T' ω).weightedPathLength (filteredFreq f v₀ (fp ω)) : ℕ) : ℝ) ≤
        ((T.weightedPathLength (filteredFreq f v₀ (fp ω)) : ℕ) : ℝ) := by
      exact_mod_cast hwpl_nat
    have hdiff := weightedPathLength_filteredFreq_sub hv₀ hperm f (fp ω)
    have hdiff' :
        δ * ((T.weightedPathLength (filteredFreq f v₀ (fp ω)) : ℕ) : ℝ) -
            δ * ((T.weightedPathLength f : ℕ) : ℝ) =
          δ * ((fp ω : ℝ) - (f v₀ : ℝ)) * (codeTreeLength T v₀ : ℝ) := by
      have h := congrArg (δ * ·) hdiff
      linarith [h, mul_assoc δ ((fp ω : ℝ) - (f v₀ : ℝ)) (codeTreeLength T v₀ : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left hwpl_real hδ
    unfold bloomCodeCost csfCodeCost
    linarith
  have hexp_le := pmfExpect_mono p hpt
  have hrhs_eq :
      pmfExpect p (fun ω => csfCodeCost δ T f D_V + bloomFilterBits c ε nonDomCount +
          δ * ((fp ω : ℝ) - (f v₀ : ℝ)) * (codeTreeLength T v₀ : ℝ)) =
        csfCodeCost δ T f D_V + bloomFilterBits c ε nonDomCount +
          δ * (ε - 1) * (f v₀ : ℝ) * (codeTreeLength T v₀ : ℝ) := by
    have hre : (fun ω => csfCodeCost δ T f D_V + bloomFilterBits c ε nonDomCount +
        δ * ((fp ω : ℝ) - (f v₀ : ℝ)) * (codeTreeLength T v₀ : ℝ)) =
        fun ω => (csfCodeCost δ T f D_V + bloomFilterBits c ε nonDomCount -
          δ * (f v₀ : ℝ) * (codeTreeLength T v₀ : ℝ)) +
          (δ * (codeTreeLength T v₀ : ℝ)) * (fp ω : ℝ) := by
      funext ω; ring
    rw [hre, pmfExpect_add, pmfExpect_const, pmfExpect_mul_left, hmean]
    ring
  linarith

/-- Step 4 of Appendix A (`main.tex:761`): if `1 ≤ l_max` and `l'_max ≤ l_max + 1`, then
`D_{e'} - D_e = z * ⌈log₂ l'_max⌉ - z * ⌈log₂ l_max⌉ ≤ z`. -/
theorem huffmanDictHeaderBits_sub_le_of_maxDepth_le_succ {z lmax lmax' : ℕ}
    (hl : 1 ≤ lmax) (hle : lmax' ≤ lmax + 1) :
    (huffmanDictHeaderBits z lmax' : ℝ) - (huffmanDictHeaderBits z lmax : ℝ) ≤ (z : ℝ) := by
  have hclog_step : Nat.clog 2 lmax' ≤ Nat.clog 2 lmax + 1 := by
    have h1 : lmax' ≤ 2 ^ (Nat.clog 2 lmax + 1) := by
      have hpow : lmax ≤ 2 ^ Nat.clog 2 lmax := Nat.le_pow_clog (by norm_num) lmax
      rw [Nat.pow_succ]
      omega
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr h1
  have hnat : huffmanDictHeaderBits z lmax' ≤ huffmanDictHeaderBits z lmax + z := by
    unfold huffmanDictHeaderBits
    have hmul := Nat.mul_le_mul_left z hclog_step
    simpa [Nat.mul_add] using hmul
  have hreal : (huffmanDictHeaderBits z lmax' : ℝ) ≤ (huffmanDictHeaderBits z lmax : ℝ) + (z : ℝ) :=
    by exact_mod_cast hnat
  linarith

/-- Unconditional deterministic bound on the canonical Huffman dictionary header:
for any `CodeTree` on `z` leaves, `D_e ≤ z * ⌈log₂(z - 1)⌉`. -/
theorem huffmanDictHeaderBits_le_of_leaves_length {T : CodeTree Val} {z : ℕ}
    (hz : T.leaves.length = z) :
    huffmanDictHeaderBits z T.maxDepth ≤ z * Nat.clog 2 (z - 1) := by
  rw [huffmanDictHeaderBits_eq_mul_clog]
  have hdepth : T.maxDepth ≤ z - 1 := hz ▸ codeTree_maxDepth_le_pred_leaves T
  exact Nat.mul_le_mul_left z (Nat.clog_mono_right 2 hdepth)

end AppendixProofSteps

section MainBloomThresholdTheorem

variable {Val : Type*}

private theorem dominant_lt_sum_of_two_le {s : Finset Val}
    (hs2 : 2 ≤ s.card) {v₀ : Val} (hv₀ : v₀ ∈ s) {f : Val → ℕ}
    (hf_pos : ∀ v ∈ s, 0 < f v) :
    0 < f v₀ ∧ f v₀ < ∑ v ∈ s, f v := by
  classical
  have hf0_pos : 0 < f v₀ := hf_pos v₀ hv₀
  have herase_ne : (s.erase v₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_erase_of_mem hv₀
    rw [hemp, Finset.card_empty] at hcard
    omega
  obtain ⟨v₁, hv₁⟩ := herase_ne
  have hv₁_mem : v₁ ∈ s := Finset.mem_of_mem_erase hv₁
  have hv₁_pos : 0 < f v₁ := hf_pos v₁ hv₁_mem
  have hsum_split : ∑ v ∈ s, f v = f v₀ + ∑ v ∈ s.erase v₀, f v :=
    (Finset.add_sum_erase s f hv₀).symm
  have herase_pos : 0 < ∑ v ∈ s.erase v₀, f v :=
    lt_of_lt_of_le hv₁_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv₁)
  exact ⟨hf0_pos, by omega⟩

/-- **Theorem 2 — Core Coding+Filter Form (`\label{thm:when_does_bloom_help}`,
`main.tex:487-490, 731-735`)**:
Given `s : Finset Val` with `|s| ≥ 2` unique values, dominant value `v₀ ∈ s`, strictly positive
frequencies `f` on `s` summing to `N = ∑ v ∈ s, f v`, normalized frequency `α = f v₀ / N`,
CSF overhead `δ > 0`, and Bloom filter constant `c > 0`:
if `ε⋆ = optimalBloomFPR c δ α ≤ 1` (equivalently `c / (c + δ ln 2) ≤ α`), then:
1. `ε⋆ ∈ (0, 1]` is a valid false-positive rate;
2. the optimal filter length `bloomFilterBits c ε⋆ (N - f v₀)` is nonnegative and uniquely
   minimizes the coding+filter upper bound;
3. for any finite probability space `(p, fp)` with `E[fp] = ε⋆ * f v₀` and per-outcome Huffman
   trees `T' ω`, `E[bloomCodeCost] ≤ csfCodeCost`. -/
theorem when_does_bloom_help_codeCost [DecidableEq Val] {Ω : Type*} [Fintype Ω]
    {s : Finset Val} (hs2 : 2 ≤ s.card) {v₀ : Val} (hv₀ : v₀ ∈ s)
    {f : Val → ℕ} (hf_pos : ∀ v ∈ s, 0 < f v)
    {δ c D_V : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {T : CodeTree Val} (hperm : T.leaves.Perm s.toList)
    (hvalid_fpr : optimalBloomFPR c δ ((f v₀ : ℝ) / ((∑ v ∈ s, f v : ℕ) : ℝ)) ≤ 1)
    (p : PMF Ω) (fp : Ω → ℕ)
    (hmean : pmfExpect p (fun ω => (fp ω : ℝ)) =
      optimalBloomFPR c δ ((f v₀ : ℝ) / ((∑ v ∈ s, f v : ℕ) : ℝ)) * (f v₀ : ℝ))
    (T' : Ω → CodeTree Val)
    (hbuild' : ∀ ω, IsHuffmanBuild (filteredFreq f v₀ (fp ω)) (s.toList.map .leaf) (T' ω)) :
    let N : ℕ := ∑ v ∈ s, f v
    let α : ℝ := (f v₀ : ℝ) / (N : ℝ)
    let epsOpt : ℝ := optimalBloomFPR c δ α
    0 < epsOpt ∧ epsOpt ≤ 1 ∧ 0 ≤ bloomFilterBits c epsOpt (N - f v₀) ∧
      pmfExpect p (fun ω =>
        bloomCodeCost δ c epsOpt (T' ω) (filteredFreq f v₀ (fp ω)) D_V (N - f v₀)) ≤
        csfCodeCost δ T f D_V := by
  intro N α epsOpt
  obtain ⟨hf0_pos, hf0_lt⟩ := dominant_lt_sum_of_two_le hs2 hv₀ hf_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans hf0_pos hf0_lt)
  have hf0_posR : (0 : ℝ) < f v₀ := Nat.cast_pos.mpr hf0_pos
  have hf0_ltR : (f v₀ : ℝ) < N := Nat.cast_lt.mpr hf0_lt
  have hα0 : 0 < α := div_pos hf0_posR hN_pos
  have hα1 : α < 1 := (div_lt_one hN_pos).mpr hf0_ltR
  have hε_pos : 0 < epsOpt := optimalBloomFPR_pos hc hδ hα0 hα1
  have hbits_nonneg : 0 ≤ bloomFilterBits c epsOpt (N - f v₀) := by
    rw [bloomFilterBits_eq_mul_logb]
    have hinv : 1 ≤ 1 / epsOpt := (one_le_div hε_pos).mpr hvalid_fpr
    have hlog : 0 ≤ Real.logb 2 (1 / epsOpt) := Real.logb_nonneg (by norm_num) hinv
    positivity
  have hstep := expected_bloomCodeCost_sub_csfCodeCost_le (c := c) (D_V := D_V) hv₀ hperm
    (le_of_lt hδ) (N - f v₀) p fp hmean T' hbuild'
  -- Since `|s| ≥ 2`, `codeTreeLength T v₀ ≥ 1`, and since `epsOpt ≤ 1`, `epsOpt - 1 ≤ 0`.
  have hT_len : 2 ≤ T.leaves.length := by
    rw [hperm.length_eq, Finset.length_toList]
    exact hs2
  have hT_nodup : T.leaves.Nodup := hperm.nodup_iff.mpr s.nodup_toList
  have hv0_mem : v₀ ∈ T.leaves := hperm.symm.subset (Finset.mem_toList.mpr hv₀)
  have hl0_ge1 : (1 : ℝ) ≤ (codeTreeLength T v₀ : ℝ) := by
    exact_mod_cast one_le_codeTreeLength_of_two_le hT_nodup hT_len hv0_mem
  have hsub_nonpos : δ * (epsOpt - 1) * (f v₀ : ℝ) * (codeTreeLength T v₀ : ℝ) ≤
      δ * (epsOpt - 1) * (f v₀ : ℝ) := by
    have hcoeff : δ * (epsOpt - 1) * (f v₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδ) (sub_nonpos.mpr hvalid_fpr))
        (le_of_lt hf0_posR)
    nlinarith
  have hnonDom : ((N - f v₀ : ℕ) : ℝ) = (N : ℝ) * (1 - α) := by
    have hle : f v₀ ≤ N := le_of_lt hf0_lt
    rw [Nat.cast_sub hle]
    dsimp only [α]
    field_simp [ne_of_gt hN_pos]
  have hratio_rel :
      δ * (epsOpt - 1) * (f v₀ : ℝ) + bloomFilterBits c epsOpt (N - f v₀) =
        δ * (f v₀ : ℝ) * (bloomThresholdRatio c δ α epsOpt - 1) := by
    rw [bloomFilterBits_eq_mul_logb, bloomThresholdRatio_eq_add, hnonDom]
    dsimp only [α]
    field_simp [ne_of_gt hδ, ne_of_gt hf0_posR, ne_of_gt hN_pos]
    ring
  have hratio_le : bloomThresholdRatio c δ α epsOpt ≤ 1 :=
    bloomThresholdRatio_at_optimal_le_one_always hc hδ hα0 hα1
  have hbound_le : δ * (f v₀ : ℝ) * (bloomThresholdRatio c δ α epsOpt - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hδ) (le_of_lt hf0_posR)) (by linarith)
  refine ⟨hε_pos, hvalid_fpr, hbits_nonneg, by linarith⟩

/-- **Theorem 2 — Exact Finite-`N` Full-Cost Form (`\label{thm:when_does_bloom_help}`,
`main.tex:487-490, 731-770`)**:
Including the canonical Huffman dictionary headers `D_e` and `D_{e'}`, if `epsOpt ≤ 1` and the exact
finite-`N` header slack condition
`bloomThresholdRatio c δ α epsOpt + (E[D_{e'}] - D_e) / (δ * f₀) ≤ 1`
holds, then `E[bloomTotalCost] ≤ csfTotalCost`. -/
theorem when_does_bloom_help_fullCost [DecidableEq Val] {Ω : Type*} [Fintype Ω]
    {s : Finset Val} (hs2 : 2 ≤ s.card) {v₀ : Val} (hv₀ : v₀ ∈ s)
    {f : Val → ℕ} {N : ℕ}
    (hf0_pos : 0 < f v₀) (hf0_lt : f v₀ < N)
    {δ c D_V : ℝ} (hδ : 0 < δ)
    {T : CodeTree Val} (hperm : T.leaves.Perm s.toList)
    (hvalid_fpr : optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ)) ≤ 1)
    (p : PMF Ω) (fp : Ω → ℕ)
    (hmean : pmfExpect p (fun ω => (fp ω : ℝ)) =
      optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ)) * (f v₀ : ℝ))
    (T' : Ω → CodeTree Val)
    (hbuild' : ∀ ω, IsHuffmanBuild (filteredFreq f v₀ (fp ω)) (s.toList.map .leaf) (T' ω))
    (hheader :
      bloomThresholdRatio c δ ((f v₀ : ℝ) / (N : ℝ))
          (optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ))) +
        (pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) -
          (huffmanDictHeaderBits s.card T.maxDepth : ℝ)) / (δ * (f v₀ : ℝ)) ≤ 1) :
    let α : ℝ := (f v₀ : ℝ) / (N : ℝ)
    let epsOpt : ℝ := optimalBloomFPR c δ α
    pmfExpect p (fun ω =>
      bloomTotalCost δ c epsOpt (T' ω) (filteredFreq f v₀ (fp ω)) D_V s.card (N - f v₀)) ≤
      csfTotalCost δ T f D_V s.card := by
  intro α epsOpt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans hf0_pos hf0_lt)
  have hf0_posR : (0 : ℝ) < f v₀ := Nat.cast_pos.mpr hf0_pos
  have hstep := expected_bloomCodeCost_sub_csfCodeCost_le (c := c) (D_V := D_V) hv₀ hperm
    (le_of_lt hδ) (N - f v₀) p fp hmean T' hbuild'
  have hT_len : 2 ≤ T.leaves.length := by
    rw [hperm.length_eq, Finset.length_toList]; exact hs2
  have hT_nodup : T.leaves.Nodup := hperm.nodup_iff.mpr s.nodup_toList
  have hv0_mem : v₀ ∈ T.leaves := hperm.symm.subset (Finset.mem_toList.mpr hv₀)
  have hl0_ge1 : (1 : ℝ) ≤ (codeTreeLength T v₀ : ℝ) := by
    exact_mod_cast one_le_codeTreeLength_of_two_le hT_nodup hT_len hv0_mem
  have hsub_nonpos : δ * (epsOpt - 1) * (f v₀ : ℝ) * (codeTreeLength T v₀ : ℝ) ≤
      δ * (epsOpt - 1) * (f v₀ : ℝ) := by
    have hcoeff : δ * (epsOpt - 1) * (f v₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδ) (sub_nonpos.mpr hvalid_fpr))
        (le_of_lt hf0_posR)
    nlinarith
  have hnonDom : ((N - f v₀ : ℕ) : ℝ) = (N : ℝ) * (1 - α) := by
    have hle : f v₀ ≤ N := le_of_lt hf0_lt
    rw [Nat.cast_sub hle]
    dsimp only [α]
    field_simp [ne_of_gt hN_pos]
  have hratio_rel :
      δ * (epsOpt - 1) * (f v₀ : ℝ) + bloomFilterBits c epsOpt (N - f v₀) =
        δ * (f v₀ : ℝ) * (bloomThresholdRatio c δ α epsOpt - 1) := by
    rw [bloomFilterBits_eq_mul_logb, bloomThresholdRatio_eq_add, hnonDom]
    dsimp only [α]
    field_simp [ne_of_gt hδ, ne_of_gt hf0_posR, ne_of_gt hN_pos]
    ring
  have hmul_hdr :
      δ * (f v₀ : ℝ) * (bloomThresholdRatio c δ α epsOpt - 1) +
        (pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) -
          (huffmanDictHeaderBits s.card T.maxDepth : ℝ)) ≤ 0 := by
    have hpos : 0 < δ * (f v₀ : ℝ) := mul_pos hδ hf0_posR
    have h1 := mul_le_mul_of_nonneg_left hheader (le_of_lt hpos)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpos), mul_one] at h1
    linarith
  have hexp_split :
      pmfExpect p (fun ω =>
        bloomTotalCost δ c epsOpt (T' ω) (filteredFreq f v₀ (fp ω)) D_V s.card (N - f v₀)) =
      pmfExpect p (fun ω =>
        bloomCodeCost δ c epsOpt (T' ω) (filteredFreq f v₀ (fp ω)) D_V (N - f v₀)) +
      pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) := by
    unfold bloomTotalCost
    exact pmfExpect_add p _ _
  rw [hexp_split, csfTotalCost]
  linarith

/-- Corollary matching `main.tex:760-765`: whenever `T'.maxDepth ≤ T.maxDepth + 1` pointwise,
the finite-`N` condition simplifies to
`bloomThresholdRatio c δ α epsOpt + z / (δ * f₀) ≤ 1`. -/
theorem when_does_bloom_help_fullCost_of_depth_le_succ [DecidableEq Val] {Ω : Type*} [Fintype Ω]
    {s : Finset Val} (hs2 : 2 ≤ s.card) {v₀ : Val} (hv₀ : v₀ ∈ s)
    {f : Val → ℕ} {N : ℕ}
    (hf0_pos : 0 < f v₀) (hf0_lt : f v₀ < N)
    {δ c D_V : ℝ} (hδ : 0 < δ)
    {T : CodeTree Val} (hperm : T.leaves.Perm s.toList)
    (hvalid_fpr : optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ)) ≤ 1)
    (p : PMF Ω) (fp : Ω → ℕ)
    (hmean : pmfExpect p (fun ω => (fp ω : ℝ)) =
      optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ)) * (f v₀ : ℝ))
    (T' : Ω → CodeTree Val)
    (hbuild' : ∀ ω, IsHuffmanBuild (filteredFreq f v₀ (fp ω)) (s.toList.map .leaf) (T' ω))
    (hdepth : ∀ ω, (T' ω).maxDepth ≤ T.maxDepth + 1)
    (hslack :
      bloomThresholdRatio c δ ((f v₀ : ℝ) / (N : ℝ))
          (optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ))) +
        (s.card : ℝ) / (δ * (f v₀ : ℝ)) ≤ 1) :
    let α : ℝ := (f v₀ : ℝ) / (N : ℝ)
    let epsOpt : ℝ := optimalBloomFPR c δ α
    pmfExpect p (fun ω =>
      bloomTotalCost δ c epsOpt (T' ω) (filteredFreq f v₀ (fp ω)) D_V s.card (N - f v₀)) ≤
      csfTotalCost δ T f D_V s.card := by
  have hT_len : 2 ≤ T.leaves.length := by
    rw [hperm.length_eq, Finset.length_toList]; exact hs2
  have hlmax_ge1 : 1 ≤ T.maxDepth := by
    cases hT : T with
    | leaf _ => simp [hT] at hT_len
    | branch l r => simp [CodeTree.maxDepth]
  have hpt : ∀ ω, (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ) ≤
      (huffmanDictHeaderBits s.card T.maxDepth : ℝ) + (s.card : ℝ) := fun ω => by
    have := huffmanDictHeaderBits_sub_le_of_maxDepth_le_succ (z := s.card) hlmax_ge1 (hdepth ω)
    linarith
  have hexp_le : pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) ≤
      (huffmanDictHeaderBits s.card T.maxDepth : ℝ) + (s.card : ℝ) := by
    have := pmfExpect_mono p hpt
    rwa [pmfExpect_const] at this
  have hpos : 0 < δ * (f v₀ : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hf0_pos)
  have hdiv : (pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) -
      (huffmanDictHeaderBits s.card T.maxDepth : ℝ)) / (δ * (f v₀ : ℝ)) ≤
      (s.card : ℝ) / (δ * (f v₀ : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  exact when_does_bloom_help_fullCost hs2 hv₀ hf0_pos hf0_lt hδ hperm hvalid_fpr p fp hmean
    T' hbuild' (by linarith)

/-- **Theorem 2 — Asymptotic Form (`main.tex:766-770`, `"Provided that |V| = o(N)"`)**:
For any fixed vocabulary size `z ≥ 2`, `δ > 0`, `c > 0`, and any dominant frequency
`α ∈ (c / (c + δ ln 2), 1)`, there exists an explicit threshold `N₀ : ℕ` such that for EVERY
dataset of size `N ≥ N₀` with `|s| = z` distinct values and dominant frequency `f v₀ / N = α`,
`E[bloomTotalCost] ≤ csfTotalCost` holds unconditionally for ALL valid Huffman trees `T, T'`
(without assuming any depth-increase hypothesis). -/
theorem when_does_bloom_help_asymptotic (z : ℕ) (hz : 2 ≤ z) {δ c α : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hα_lo : c / (c + δ * Real.log 2) < α) (hα_hi : α < 1) :
    ∃ N₀ : ℕ, ∀ {Val Ω : Type*} [DecidableEq Val] [Fintype Ω]
      (s : Finset Val) (_hs : s.card = z) (v₀ : Val) (_hv₀ : v₀ ∈ s)
      (f : Val → ℕ) (N : ℕ) (_hN_ge : N₀ ≤ N)
      (_hα_eq : (f v₀ : ℝ) / (N : ℝ) = α) (D_V : ℝ)
      (T : CodeTree Val) (_hperm : T.leaves.Perm s.toList)
      (p : PMF Ω) (fp : Ω → ℕ)
      (_hmean : pmfExpect p (fun ω => (fp ω : ℝ)) = optimalBloomFPR c δ α * (f v₀ : ℝ))
      (T' : Ω → CodeTree Val)
      (_hbuild' : ∀ ω, IsHuffmanBuild (filteredFreq f v₀ (fp ω)) (s.toList.map .leaf) (T' ω)),
      pmfExpect p (fun ω =>
        bloomTotalCost δ c (optimalBloomFPR c δ α) (T' ω) (filteredFreq f v₀ (fp ω)) D_V z
          (N - f v₀)) ≤
        csfTotalCost δ T f D_V z := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα0 : 0 < α := lt_trans (div_pos hc (by positivity)) hα_lo
  have hε_lt1 : optimalBloomFPR c δ α < 1 := (optimalBloomFPR_lt_one_iff hc hδ hα0).mpr hα_lo
  have hgap : 0 < 1 - bloomThresholdRatio c δ α (optimalBloomFPR c δ α) := by
    have := bloomThresholdRatio_at_optimal_lt_one_of_ne_one hc hδ hα0 hα_hi (ne_of_lt hε_lt1)
    linarith
  have hden_pos : 0 < δ * α * (1 - bloomThresholdRatio c δ α (optimalBloomFPR c δ α)) := by
    positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (max 1 (((z * Nat.clog 2 (z - 1) : ℕ) : ℝ) /
      (δ * α * (1 - bloomThresholdRatio c δ α (optimalBloomFPR c δ α)))))
  refine ⟨N₀, ?_⟩
  intro Val Ω _ _ s hs v₀ hv₀ f N hN_ge hα_eq D_V T hperm p fp hmean T' hbuild'
  have hN0_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  have hf0_eq : (f v₀ : ℝ) = α * (N : ℝ) := (div_eq_iff (ne_of_gt hN_pos)).mp hα_eq
  have hf0_pos : 0 < f v₀ := by
    have : (0 : ℝ) < (f v₀ : ℝ) := by rw [hf0_eq]; exact mul_pos hα0 hN_pos
    exact_mod_cast this
  have hf0_lt : f v₀ < N := by
    have : (f v₀ : ℝ) < (N : ℝ) := by rw [hf0_eq]; nlinarith
    exact_mod_cast this
  have hN_bound : ((z * Nat.clog 2 (z - 1) : ℕ) : ℝ) /
      (δ * α * (1 - bloomThresholdRatio c δ α (optimalBloomFPR c δ α))) ≤ (N : ℝ) := by
    have h1 := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN₀)
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  have hhdr_pt : ∀ ω, (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ) ≤
      ((z * Nat.clog 2 (z - 1) : ℕ) : ℝ) := fun ω => by
    have hlen : (T' ω).leaves.length = z := by
      rw [(hbuild' ω).leaves_perm.length_eq, Finset.length_toList, hs]
    rw [hs]
    exact_mod_cast huffmanDictHeaderBits_le_of_leaves_length hlen
  have hhdr_exp : pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) ≤
      ((z * Nat.clog 2 (z - 1) : ℕ) : ℝ) := by
    have := pmfExpect_mono p hhdr_pt
    rwa [pmfExpect_const] at this
  have hpos_df0 : 0 < δ * (f v₀ : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hf0_pos)
  have hslack :
      bloomThresholdRatio c δ ((f v₀ : ℝ) / (N : ℝ))
          (optimalBloomFPR c δ ((f v₀ : ℝ) / (N : ℝ))) +
        (pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) -
          (huffmanDictHeaderBits s.card T.maxDepth : ℝ)) / (δ * (f v₀ : ℝ)) ≤ 1 := by
    rw [hα_eq]
    have h1 : ((z * Nat.clog 2 (z - 1) : ℕ) : ℝ) ≤
        (δ * α * (N : ℝ)) * (1 - bloomThresholdRatio c δ α (optimalBloomFPR c δ α)) := by
      have hmul := mul_le_mul_of_nonneg_left hN_bound (le_of_lt hden_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at hmul
      linarith
    have h2 : pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) -
        (huffmanDictHeaderBits s.card T.maxDepth : ℝ) ≤ ((z * Nat.clog 2 (z - 1) : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (huffmanDictHeaderBits s.card T.maxDepth : ℝ) := Nat.cast_nonneg _
      linarith
    have h3 : (pmfExpect p (fun ω => (huffmanDictHeaderBits s.card (T' ω).maxDepth : ℝ)) -
        (huffmanDictHeaderBits s.card T.maxDepth : ℝ)) / (δ * (f v₀ : ℝ)) ≤
        1 - bloomThresholdRatio c δ α (optimalBloomFPR c δ α) := by
      rw [div_le_iff₀ hpos_df0, hf0_eq]
      linarith
    linarith
  have hres := when_does_bloom_help_fullCost (D_V := D_V) (hs ▸ hz) hv₀ hf0_pos hf0_lt hδ hperm
    (hα_eq.symm ▸ le_of_lt hε_lt1) p fp (hα_eq.symm ▸ hmean) T' hbuild' hslack
  simpa only [hα_eq, hs] using hres

/-- Concrete non-degenerate positive joint-hypothesis witness for Theorem 2
(`when_does_bloom_help_codeCost` and `when_does_bloom_help_fullCost`):
a 3-symbol dataset `f = (80, 10, 10)` (`N = 100`, `α = 4/5 > 0.656`, `δ = 1.089`, `c = 1.44`)
under the concrete `Binomial(80, ε_opt)` false-positive distribution satisfies every hypothesis
simultaneously and achieves `E[bloomTotalCost] ≤ csfTotalCost`. -/
theorem when_does_bloom_help_witness (D_V : ℝ) :
    let f : Fin 3 → ℕ := fun i => if i = 0 then 80 else 10
    let δ : ℝ := 1089 / 1000
    let α : ℝ := (80 : ℝ) / (100 : ℝ)
    let epsOpt : ℝ := optimalBloomFPR bloomConst δ α
    ∃ (h0 : 0 < epsOpt) (h1 : epsOpt < 1) (T : CodeTree (Fin 3))
      (T' : Fin 81 → CodeTree (Fin 3)),
      IsHuffmanBuild f ((Finset.univ : Finset (Fin 3)).toList.map .leaf) T ∧
      (∀ k : Fin 81, IsHuffmanBuild (filteredFreq f 0 k.1)
        ((Finset.univ : Finset (Fin 3)).toList.map .leaf) (T' k)) ∧
      pmfExpect (binomialPMF 80 (le_of_lt h0) (le_of_lt h1)) (fun k =>
        bloomTotalCost δ bloomConst epsOpt (T' k) (filteredFreq f 0 k.1) D_V 3 20) ≤
        csfTotalCost δ T f D_V 3 := by
  intro f δ α epsOpt
  have hδ : 0 < δ := by norm_num [δ]
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h0 : 0 < epsOpt := optimalBloomFPR_pos bloomConst_pos hδ hα0 hα1
  have h1 : epsOpt < 1 := by
    dsimp only [epsOpt, δ, α]
    rw [optimalBloomFPR_eq_div_log, bloomConst_eq_rat, div_mul_div_comm, div_lt_one (by positivity)]
    linarith
  have hne : (Finset.univ : Finset (Fin 3)).toList ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  obtain ⟨T, _, hT_build, hT_perm⟩ :=
    huffman_spec (w := f) (syms := (Finset.univ : Finset (Fin 3)).toList) hne
      (fun _ _ => Nat.zero_le _)
  have hT'_ex : ∀ k : Fin 81, ∃ U : CodeTree (Fin 3),
      IsHuffmanBuild (filteredFreq f 0 k.1)
        ((Finset.univ : Finset (Fin 3)).toList.map .leaf) U ∧
      U.leaves.Perm (Finset.univ : Finset (Fin 3)).toList := fun k => by
    obtain ⟨U, _, hUb, hUp⟩ := huffman_spec (w := filteredFreq f 0 k.1)
      (syms := (Finset.univ : Finset (Fin 3)).toList) hne (fun _ _ => Nat.zero_le _)
    exact ⟨U, hUb, hUp⟩
  choose T' hT'_build hT'_perm using hT'_ex
  -- Every full binary tree on 3 leaves has `maxDepth = 2`!
  have hthree_depth : ∀ U : CodeTree (Fin 3), U.leaves.length = 3 → U.maxDepth = 2 := by
    intro U hU
    cases U with
    | leaf _ => simp at hU
    | branch l r =>
      have hl := l.one_le_length_leaves
      have hr := r.one_le_length_leaves
      simp only [CodeTree.leaves_branch, List.length_append] at hU
      cases l with
      | leaf _ =>
        cases r with
        | leaf _ => simp at hU
        | branch rl rr =>
          have hrl := rl.one_le_length_leaves
          have hrr := rr.one_le_length_leaves
          simp only [CodeTree.leaves_leaf, CodeTree.leaves_branch, List.length_singleton,
            List.length_append] at hU
          cases rl with
          | leaf _ =>
            cases rr with
            | leaf _ => rfl
            | branch rrl rrr =>
              have h2 := CodeTree.two_le_length_leaves_of_branch rrl rrr
              simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
                List.length_singleton] at hU h2
              omega
          | branch rll rlr =>
            have h2 := CodeTree.two_le_length_leaves_of_branch rll rlr
            simp only [CodeTree.leaves_branch, List.length_append] at hU h2
            omega
      | branch ll lr =>
        cases r with
        | leaf _ =>
          have hll := ll.one_le_length_leaves
          have hlr := lr.one_le_length_leaves
          simp only [CodeTree.leaves_leaf, CodeTree.leaves_branch, List.length_singleton,
            List.length_append] at hU
          cases ll with
          | leaf _ =>
            cases lr with
            | leaf _ => rfl
            | branch lrl lrr =>
              have h2 := CodeTree.two_le_length_leaves_of_branch lrl lrr
              simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
                List.length_singleton] at hU h2
              omega
          | branch lll llr =>
            have h2 := CodeTree.two_le_length_leaves_of_branch lll llr
            simp only [CodeTree.leaves_branch, List.length_append] at hU h2
            omega
        | branch rl rr =>
          have h2l := CodeTree.two_le_length_leaves_of_branch ll lr
          have h2r := CodeTree.two_le_length_leaves_of_branch rl rr
          omega
  have hT_d : T.maxDepth = 2 := hthree_depth T (by simpa using hT_perm.length_eq)
  have hT'_d : ∀ k : Fin 81, (T' k).maxDepth = 2 := fun k =>
    hthree_depth (T' k) (by simpa using (hT'_perm k).length_eq)
  have hhdr_diff :
      pmfExpect (binomialPMF 80 (le_of_lt h0) (le_of_lt h1))
          (fun k =>
            (huffmanDictHeaderBits (Finset.univ : Finset (Fin 3)).card (T' k).maxDepth : ℝ)) -
        (huffmanDictHeaderBits (Finset.univ : Finset (Fin 3)).card T.maxDepth : ℝ) = 0 := by
    simp only [hT'_d, hT_d, pmfExpect_const, sub_self]
  have hheader :
      bloomThresholdRatio bloomConst δ ((f 0 : ℝ) / (100 : ℝ))
          (optimalBloomFPR bloomConst δ ((f 0 : ℝ) / (100 : ℝ))) +
        (pmfExpect (binomialPMF 80 (le_of_lt h0) (le_of_lt h1))
          (fun k =>
            (huffmanDictHeaderBits (Finset.univ : Finset (Fin 3)).card (T' k).maxDepth : ℝ)) -
          (huffmanDictHeaderBits (Finset.univ : Finset (Fin 3)).card T.maxDepth : ℝ)) /
          (δ * (f 0 : ℝ)) ≤ 1 := by
    rw [hhdr_diff, zero_div, add_zero]
    exact bloomThresholdRatio_at_optimal_le_one_always bloomConst_pos hδ
      (by norm_num [f]) (by norm_num [f])
  have hmain := when_does_bloom_help_fullCost (s := (Finset.univ : Finset (Fin 3)))
    (by decide) (Finset.mem_univ 0) (f := f) (N := 100) (by simp [f]) (by simp [f])
    (D_V := D_V) hδ hT_perm (by simpa [f, α] using le_of_lt h1)
    (binomialPMF 80 (le_of_lt h0) (le_of_lt h1)) (fun k => k.1)
    (by simpa [f, α] using pmfExpect_binomialPMF 80 (le_of_lt h0) (le_of_lt h1))
    T' hT'_build hheader
  refine ⟨h0, h1, T, T', hT_build, hT'_build, ?_⟩
  simpa [f, α, epsOpt] using hmain

end MainBloomThresholdTheorem

section FormalizationNoteCounterexamples

/-- Exact cost evaluation for any two-symbol dataset `(f₀, f₁)` under `binomialPMF f₀ ε`:
every full binary tree on 2 symbols has lengths `(1, 1)` and `D_e = D_{e'} = 0`, so
`E[C_B(ε)] - C_C = δ * f₀ * (bloomThresholdRatio c δ α ε - 1)` identically! -/
private theorem two_symbol_expected_cost_diff {f₀ f₁ : ℕ} (hf0 : 0 < f₀)
    {δ c ε D_V : ℝ} (hδ : 0 < δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (T : CodeTree (Fin 2)) (hT_perm : T.leaves.Perm (List.finRange 2))
    (T' : Fin (f₀ + 1) → CodeTree (Fin 2))
    (hT'_perm : ∀ k, (T' k).leaves.Perm (List.finRange 2)) :
    let f : Fin 2 → ℕ := fun i => if i = 0 then f₀ else f₁
    let N : ℕ := f₀ + f₁
    let α : ℝ := (f₀ : ℝ) / (N : ℝ)
    pmfExpect (binomialPMF f₀ hε0 hε1) (fun k =>
        bloomTotalCost δ c ε (T' k) (filteredFreq f 0 k.1) D_V 2 (N - f₀)) -
        csfTotalCost δ T f D_V 2 =
      δ * (f₀ : ℝ) * (bloomThresholdRatio c δ α ε - 1) := by
  intro f N α
  have htwo_shape : ∀ U : CodeTree (Fin 2), U.leaves.Perm (List.finRange 2) →
      (U = .branch (.leaf 0) (.leaf 1) ∨ U = .branch (.leaf 1) (.leaf 0)) := by
    intro U hU
    cases U with
    | leaf a =>
      have := hU.length_eq
      simp at this
    | branch l r =>
      cases l with
      | leaf a =>
        cases r with
        | leaf b =>
          fin_cases a <;> fin_cases b
          · have hmem : (1 : Fin 2) ∈ [0, 0] := hU.symm.subset (by decide)
            simp at hmem
          · exact Or.inl rfl
          · exact Or.inr rfl
          · have hmem : (0 : Fin 2) ∈ [1, 1] := hU.symm.subset (by decide)
            simp at hmem
        | branch l2 r2 =>
          have hlen := hU.length_eq
          have h2 := CodeTree.two_le_length_leaves_of_branch l2 r2
          simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
            List.length_cons, List.length_nil, List.length_finRange] at hlen h2
          omega
      | branch l1 r1 =>
        have hlen := hU.length_eq
        have h1 := CodeTree.two_le_length_leaves_of_branch l1 r1
        have h2 := r.one_le_length_leaves
        simp only [CodeTree.leaves_branch, List.length_append, List.length_finRange] at hlen h1
        omega
  have htwo_eval : ∀ (U : CodeTree (Fin 2)) (g : Fin 2 → ℕ),
      U.leaves.Perm (List.finRange 2) →
      U.weightedPathLength g = g 0 + g 1 ∧ U.maxDepth = 1 := by
    intro U g hU
    rcases htwo_shape U hU with rfl | rfl
    · simp [CodeTree.weightedPathLength, CodeTree.weight, CodeTree.maxDepth]
    · simp [CodeTree.weightedPathLength, CodeTree.weight, CodeTree.maxDepth, add_comm]
  have hT_ev := htwo_eval T f hT_perm
  have hT'_ev : ∀ k : Fin (f₀ + 1),
      (T' k).weightedPathLength (filteredFreq f 0 k.1) = k.1 + f₁ ∧ (T' k).maxDepth = 1 :=
    fun k => by
      have h := htwo_eval (T' k) (filteredFreq f 0 k.1) (hT'_perm k)
      simpa [filteredFreq, f] using h
  have hhdr1 : huffmanDictHeaderBits 2 1 = 0 := by decide
  have hCC : csfTotalCost δ T f D_V 2 = δ * ((f₀ : ℝ) + (f₁ : ℝ)) + D_V := by
    unfold csfTotalCost csfCodeCost
    rw [hT_ev.1, hT_ev.2, hhdr1]
    simp [f]
  have hCB : ∀ k : Fin (f₀ + 1),
      bloomTotalCost δ c ε (T' k) (filteredFreq f 0 k.1) D_V 2 (N - f₀) =
        (δ * (f₁ : ℝ) + D_V + bloomFilterBits c ε f₁) + δ * (k.1 : ℝ) := by
    intro k
    unfold bloomTotalCost bloomCodeCost
    rw [(hT'_ev k).1, (hT'_ev k).2, hhdr1]
    have hsub : N - f₀ = f₁ := Nat.add_sub_cancel_left f₀ f₁
    rw [hsub]
    push_cast
    ring
  simp_rw [hCB]
  rw [pmfExpect_add, pmfExpect_const, pmfExpect_mul_left, pmfExpect_binomialPMF, hCC]
  have hf0_posR : (0 : ℝ) < f₀ := Nat.cast_pos.mpr hf0
  have hN_posR : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by dsimp [N]; omega
    exact Nat.cast_pos.mpr this
  rw [bloomFilterBits_eq_mul_logb, bloomThresholdRatio_eq_add]
  dsimp only [α, N]
  push_cast
  field_simp [ne_of_gt hδ, ne_of_gt hf0_posR, ne_of_gt hN_posR]
  ring

/-- **Formalization Note Counterexample 1 (Theorem 2, `main.tex:488, 733`)**:
On a concrete two-symbol dataset with `N = 10`, `f₀ = 6`, `f₁ = 4` (`α = 3/5`), `δ = 1`, and
`c = 1.44`, the literal inequality `bloomThresholdRatio 1.44 1 (3/5) ε⋆ ≤ 1` HOLDS, yet:
1. `ε⋆ > 1` is NOT a valid false-positive probability;
2. the claimed filter length `1.44 * 10 * (2/5) * log₂(1 / ε⋆)` is strictly negative;
3. for EVERY valid false-positive probability `ε ∈ (0, 1)`, `E[C_B(ε)] > C_C` strictly! -/
theorem literal_thm2_vacuous_invalid_fpr_counterexample :
    let α : ℝ := (6 : ℝ) / (10 : ℝ)
    let epsOpt : ℝ := optimalBloomFPR bloomConst 1 α
    bloomThresholdRatio bloomConst 1 α epsOpt ≤ 1 ∧
      1 < epsOpt ∧
      bloomFilterBits bloomConst epsOpt 4 < 0 ∧
      ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (D_V : ℝ),
        let f : Fin 2 → ℕ := fun i => if i = 0 then 6 else 4
        let T : CodeTree (Fin 2) := .branch (.leaf 0) (.leaf 1)
        csfTotalCost 1 T f D_V 2 <
          pmfExpect (binomialPMF 6 (le_of_lt h0) (le_of_lt h1)) (fun k =>
            bloomTotalCost 1 bloomConst ε T (filteredFreq f 0 k.1) D_V 2 4) := by
  intro α epsOpt
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hε_gt1 : 1 < epsOpt := by
    dsimp only [epsOpt, α]
    rw [optimalBloomFPR_eq_div_log, bloomConst_eq_rat, one_mul, div_mul_div_comm,
      one_lt_div (by positivity)]
    linarith
  have hbits_neg : bloomFilterBits bloomConst epsOpt 4 < 0 := by
    rw [bloomFilterBits_eq_mul_logb]
    have hinv_lt1 : 1 / epsOpt < 1 := (div_lt_one (by linarith)).mpr hε_gt1
    have hinv_pos : 0 < 1 / epsOpt := div_pos zero_lt_one (by linarith)
    have hlog_neg : Real.logb 2 (1 / epsOpt) < 0 :=
      Real.logb_neg (by norm_num) hinv_pos hinv_lt1
    have hc : 0 < bloomConst := bloomConst_pos
    nlinarith
  refine ⟨bloomThresholdRatio_at_optimal_le_one_always bloomConst_pos zero_lt_one hα0 hα1,
    hε_gt1, hbits_neg, ?_⟩
  intro ε h0 h1 D_V f T
  have hT_perm : T.leaves.Perm (List.finRange 2) := by decide
  have hdiff := two_symbol_expected_cost_diff (f₀ := 6) (f₁ := 4) (by norm_num)
    (δ := 1) (c := bloomConst) (D_V := D_V) zero_lt_one (le_of_lt h0) (le_of_lt h1)
    T hT_perm (fun _ => T) (fun _ => hT_perm)
  have hgt : 1 < bloomThresholdRatio bloomConst 1 α ε :=
    one_lt_bloomThresholdRatio_of_one_le_optimal zero_lt_one hα0 (le_of_lt hε_gt1) h0 h1
  have hdiff' :
      pmfExpect (binomialPMF 6 (le_of_lt h0) (le_of_lt h1)) (fun k =>
        bloomTotalCost 1 bloomConst ε T (filteredFreq f 0 k.1) D_V 2 4) -
        csfTotalCost 1 T f D_V 2 =
      1 * (6 : ℝ) * (bloomThresholdRatio bloomConst 1 α ε - 1) := by
    simpa [α, f, T] using hdiff
  linarith

/-- **Formalization Note Counterexample 2** (Section 4.1 `main.tex:488` vs. Appendix
`main.tex:733`): when `δ = 1.089 ≠ 1` on a two-symbol dataset with `N = 10`, `f₀ = 8`, `f₁ = 2`
(`α = 4/5`), both Section 4.1's `δ`-less `ε_sec4` and Appendix A's `ε_app` lie in `(0, 1)`, yet
`ε_app` achieves a strictly lower expected cost `E[C_B(ε_app)] < E[C_B(ε_sec4)]`, showing
Section 4.1's omitted-`δ` filter length is strictly suboptimal for `δ ≠ 1`. -/
theorem sec4_missing_delta_suboptimal_counterexample (D_V : ℝ) :
    let δ : ℝ := 1089 / 1000
    let α : ℝ := (8 : ℝ) / (10 : ℝ)
    let ε_app : ℝ := optimalBloomFPR bloomConst δ α
    let ε_sec4 : ℝ := sec4OptimalBloomFPR bloomConst α
    let f : Fin 2 → ℕ := fun i => if i = 0 then 8 else 2
    let T : CodeTree (Fin 2) := .branch (.leaf 0) (.leaf 1)
    ∃ (h0a : 0 < ε_app) (h1a : ε_app < 1) (h0s : 0 < ε_sec4) (h1s : ε_sec4 < 1),
      pmfExpect (binomialPMF 8 (le_of_lt h0a) (le_of_lt h1a)) (fun k =>
          bloomTotalCost δ bloomConst ε_app T (filteredFreq f 0 k.1) D_V 2 2) <
        pmfExpect (binomialPMF 8 (le_of_lt h0s) (le_of_lt h1s)) (fun k =>
          bloomTotalCost δ bloomConst ε_sec4 T (filteredFreq f 0 k.1) D_V 2 2) := by
  intro δ α ε_app ε_sec4 f T
  have hδ : 0 < δ := by norm_num [δ]
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h0a : 0 < ε_app := optimalBloomFPR_pos bloomConst_pos hδ hα0 hα1
  have h0s : 0 < ε_sec4 := by
    dsimp only [ε_sec4]
    rw [sec4OptimalBloomFPR_eq_optimal]
    exact optimalBloomFPR_pos bloomConst_pos zero_lt_one hα0 hα1
  have h1a : ε_app < 1 := by
    dsimp only [ε_app, δ, α]
    rw [optimalBloomFPR_eq_div_log, bloomConst_eq_rat, div_mul_div_comm, div_lt_one (by positivity)]
    linarith
  have h1s : ε_sec4 < 1 := by
    dsimp only [ε_sec4, α]
    rw [sec4OptimalBloomFPR_eq_optimal, optimalBloomFPR_eq_div_log, bloomConst_eq_rat, one_mul,
      div_mul_div_comm, div_lt_one (by positivity)]
    linarith
  have hne : ε_sec4 ≠ ε_app := by
    dsimp only [ε_sec4, ε_app, δ, α]
    rw [sec4OptimalBloomFPR_eq_optimal, optimalBloomFPR_eq_div_log, optimalBloomFPR_eq_div_log,
      bloomConst_eq_rat]
    intro heq
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog2_ne] at heq
    linarith
  refine ⟨h0a, h1a, h0s, h1s, ?_⟩
  have hT_perm : T.leaves.Perm (List.finRange 2) := by decide
  have ha := two_symbol_expected_cost_diff (f₀ := 8) (f₁ := 2) (by norm_num)
    (δ := δ) (c := bloomConst) (D_V := D_V) hδ (le_of_lt h0a) (le_of_lt h1a)
    T hT_perm (fun _ => T) (fun _ => hT_perm)
  have hs := two_symbol_expected_cost_diff (f₀ := 8) (f₁ := 2) (by norm_num)
    (δ := δ) (c := bloomConst) (D_V := D_V) hδ (le_of_lt h0s) (le_of_lt h1s)
    T hT_perm (fun _ => T) (fun _ => hT_perm)
  have hlt := bloomThresholdRatio_lt_of_ne_optimal bloomConst_pos hδ hα0 hα1 h0s hne
  have ha' :
      pmfExpect (binomialPMF 8 (le_of_lt h0a) (le_of_lt h1a)) (fun k =>
        bloomTotalCost δ bloomConst ε_app T (filteredFreq f 0 k.1) D_V 2 2) -
        csfTotalCost δ T f D_V 2 =
      δ * (8 : ℝ) * (bloomThresholdRatio bloomConst δ α ε_app - 1) := by
    simpa [α, f, T] using ha
  have hs' :
      pmfExpect (binomialPMF 8 (le_of_lt h0s) (le_of_lt h1s)) (fun k =>
        bloomTotalCost δ bloomConst ε_sec4 T (filteredFreq f 0 k.1) D_V 2 2) -
        csfTotalCost δ T f D_V 2 =
      δ * (8 : ℝ) * (bloomThresholdRatio bloomConst δ α ε_sec4 - 1) := by
    simpa [α, f, T] using hs
  nlinarith

/-- Helper: balanced depth-3 Huffman build on the 6 non-dominant weights `[2, 4, 6, 6, 13, 18]`
(sum `49`), extended with dominant weight `k ≥ 49` at depth 1 (total `maxDepth = 4`). -/
private def tieBreakFreq (k : ℕ) : Fin 7 → ℕ
  | 0 => k
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 6
  | 5 => 13
  | 6 => 18

private def tieBreakTreeLow : CodeTree (Fin 7) :=
  .branch (.leaf 0)
    (.branch
      (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 3) (.leaf 4)))
      (.branch (.leaf 5) (.leaf 6)))

private def tieBreakTreeHigh : CodeTree (Fin 7) :=
  .branch (.leaf 0)
    (.branch (.leaf 6)
      (.branch (.leaf 5)
        (.branch (.leaf 4)
          (.branch (.leaf 3) (.branch (.leaf 1) (.leaf 2))))))

private theorem perm_pull2 {α : Type*} (a b c : α) (xs : List α) :
    (a :: b :: c :: xs).Perm (b :: c :: a :: xs) :=
  (List.Perm.swap b a (c :: xs)).trans ((List.Perm.swap c a xs).cons b)

private theorem perm_pull2_of_four {α : Type*} (a b c d : α) (xs : List α) :
    (a :: b :: c :: d :: xs).Perm (c :: d :: a :: b :: xs) := by
  have h1 : (a :: b :: c :: d :: xs).Perm (c :: a :: b :: d :: xs) :=
    ((List.Perm.swap c b (d :: xs)).cons a).trans (List.Perm.swap c a (b :: d :: xs))
  have h2 : (c :: a :: b :: d :: xs).Perm (c :: d :: a :: b :: xs) :=
    (((List.Perm.swap d b xs).cons a).trans (List.Perm.swap d a (b :: xs))).cons c
  exact h1.trans h2

private theorem perm_pull1_2 {α : Type*} (a b c : α) (xs : List α) :
    (a :: b :: c :: xs).Perm (c :: a :: b :: xs) :=
  ((List.Perm.swap c b xs).cons a).trans (List.Perm.swap c a (b :: xs))

private theorem isHuffmanBuild_tieBreakTreeLow {k : ℕ} (hk : 49 ≤ k) :
    IsHuffmanBuild (tieBreakFreq k) ((List.finRange 7).map .leaf) tieBreakTreeLow := by
  let l0 : CodeTree (Fin 7) := .leaf 0
  let l1 : CodeTree (Fin 7) := .leaf 1
  let l2 : CodeTree (Fin 7) := .leaf 2
  let l3 : CodeTree (Fin 7) := .leaf 3
  let l4 : CodeTree (Fin 7) := .leaf 4
  let l5 : CodeTree (Fin 7) := .leaf 5
  let l6 : CodeTree (Fin 7) := .leaf 6
  let t12 : CodeTree (Fin 7) := .branch l1 l2
  let t34 : CodeTree (Fin 7) := .branch l3 l4
  let t1234 : CodeTree (Fin 7) := .branch t12 t34
  let t56 : CodeTree (Fin 7) := .branch l5 l6
  let tall : CodeTree (Fin 7) := .branch t1234 t56
  have hinit : (List.finRange 7).map CodeTree.leaf = [l0, l1, l2, l3, l4, l5, l6] := rfl
  rw [hinit]
  -- Step 1: merge l1 (2) and l2 (4) -> t12 (6)
  refine IsHuffmanBuild.step (t₁ := l1) (t₂ := l2) (F_rest := [l0, l3, l4, l5, l6])
    ⟨perm_pull2 l0 l1 l2 [l3, l4, l5, l6], fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, tieBreakFreq]; omega⟩ ?_
  -- Step 2: merge l3 (6) and l4 (6) -> t34 (12)
  refine IsHuffmanBuild.step (t₁ := l3) (t₂ := l4) (F_rest := [l0, t12, l5, l6])
    ⟨(perm_pull2_of_four t12 l0 l3 l4 [l5, l6]).trans
      (((List.Perm.swap l0 t12 [l5, l6]).cons l4).cons l3), fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, t12, tieBreakFreq]; omega⟩ ?_
  -- Step 3: merge t12 (6) and t34 (12) -> t1234 (18)
  refine IsHuffmanBuild.step (t₁ := t12) (t₂ := t34) (F_rest := [l0, l5, l6])
    ⟨(perm_pull1_2 t34 l0 t12 [l5, l6]), fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, t12, t34, tieBreakFreq]; omega⟩ ?_
  -- Step 4: merge l5 (13) and l6 (18) -> t56 (31)
  refine IsHuffmanBuild.step (t₁ := l5) (t₂ := l6) (F_rest := [l0, t1234])
    ⟨(perm_pull2_of_four t1234 l0 l5 l6 []).trans
      (((List.Perm.swap l0 t1234 []).cons l6).cons l5), fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, t12, t34, t1234, tieBreakFreq]; omega⟩ ?_
  -- Step 5: merge t1234 (18) and t56 (31) -> tall (49)
  refine IsHuffmanBuild.step (t₁ := t1234) (t₂ := t56) (F_rest := [l0])
    ⟨perm_pull1_2 t56 l0 t1234 [], fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      simp [l0, l1, l2, l3, l4, l5, l6, t12, t34, t1234, t56, tieBreakFreq]
      omega⟩ ?_
  -- Step 6: merge l0 (k) and tall (49) -> tieBreakTreeLow
  refine IsHuffmanBuild.step (t₁ := l0) (t₂ := tall) (F_rest := [])
    ⟨List.Perm.swap l0 tall [], fun _ ht => nomatch ht⟩ ?_
  exact IsHuffmanBuild.single _

private theorem isHuffmanBuild_tieBreakTreeHigh {k : ℕ} (hk : 49 ≤ k) :
    IsHuffmanBuild (tieBreakFreq k) ((List.finRange 7).map .leaf) tieBreakTreeHigh := by
  let l0 : CodeTree (Fin 7) := .leaf 0
  let l1 : CodeTree (Fin 7) := .leaf 1
  let l2 : CodeTree (Fin 7) := .leaf 2
  let l3 : CodeTree (Fin 7) := .leaf 3
  let l4 : CodeTree (Fin 7) := .leaf 4
  let l5 : CodeTree (Fin 7) := .leaf 5
  let l6 : CodeTree (Fin 7) := .leaf 6
  let s1 : CodeTree (Fin 7) := .branch l1 l2
  let s2 : CodeTree (Fin 7) := .branch l3 s1
  let s3 : CodeTree (Fin 7) := .branch l4 s2
  let s4 : CodeTree (Fin 7) := .branch l5 s3
  let s5 : CodeTree (Fin 7) := .branch l6 s4
  have hinit : (List.finRange 7).map CodeTree.leaf = [l0, l1, l2, l3, l4, l5, l6] := rfl
  rw [hinit]
  -- Step 1: merge l1 (2) and l2 (4) -> s1 (6)
  refine IsHuffmanBuild.step (t₁ := l1) (t₂ := l2) (F_rest := [l0, l3, l4, l5, l6])
    ⟨perm_pull2 l0 l1 l2 [l3, l4, l5, l6], fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, tieBreakFreq]; omega⟩ ?_
  -- Step 2: merge l3 (6) and s1 (6) -> s2 (12)
  refine IsHuffmanBuild.step (t₁ := l3) (t₂ := s1) (F_rest := [l0, l4, l5, l6])
    ⟨perm_pull1_2 s1 l0 l3 [l4, l5, l6], fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, s1, tieBreakFreq]; omega⟩ ?_
  -- Step 3: merge l4 (6) and s2 (12) -> s3 (18)
  refine IsHuffmanBuild.step (t₁ := l4) (t₂ := s2) (F_rest := [l0, l5, l6])
    ⟨perm_pull1_2 s2 l0 l4 [l5, l6], fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, s1, s2, tieBreakFreq]; omega⟩ ?_
  -- Step 4: merge l5 (13) and s3 (18) -> s4 (31)
  refine IsHuffmanBuild.step (t₁ := l5) (t₂ := s3) (F_rest := [l0, l6])
    ⟨perm_pull1_2 s3 l0 l5 [l6], fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        simp [l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, tieBreakFreq]; omega⟩ ?_
  -- Step 5: merge l6 (18) and s4 (31) -> s5 (49)
  refine IsHuffmanBuild.step (t₁ := l6) (t₂ := s4) (F_rest := [l0])
    ⟨perm_pull1_2 s4 l0 l6 [], fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      simp [l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, s4, tieBreakFreq]
      omega⟩ ?_
  -- Step 6: merge l0 (k) and s5 (49) -> tieBreakTreeHigh
  refine IsHuffmanBuild.step (t₁ := l0) (t₂ := s5) (F_rest := [])
    ⟨List.Perm.swap l0 s5 [], fun _ ht => nomatch ht⟩ ?_
  exact IsHuffmanBuild.single _

/-- **Formalization Note Counterexample 3 (Appendix A, `main.tex:760, 770`)**:
On the 7-symbol frequency vector `F = (103, 2, 4, 6, 6, 13, 18)` (`N = 152`, `α = 103 / 152`,
`δ = 1`, `c = 1.44`), we have `0 < epsOpt < 1` (valid false-positive rate!) and
`bloomThresholdRatio 1.44 1 α epsOpt < 1`, YET:
1. Under arbitrary Huffman tie-breaking, `F` admits a valid Huffman build `T` with `maxDepth = 4`
   (`D_e = 14`), while `filteredFreq F 0 k` for every `k ≥ 49` admits a valid Huffman build `T'`
   with `maxDepth = 6 = 4 + 2 > T.maxDepth + 1` (`D_{e'} = 21`), refuting the literal
   `l'_max ≤ l_max + 1` step (`main.tex:760`) without a tie-breaking specification;
2. With `D_{e'} - D_e = 7` exceeding the coding+filter savings (`< 1` bit at `epsOpt ≈ 0.988`), a
   valid distribution `p` with `E[fp] = epsOpt * 103` gives `csfTotalCost < E[bloomTotalCost]`
   strictly, showing that neglecting the `o(1)` header term in `main.tex:770` can fail at finite
   `N`. -/
theorem arbitrary_huffman_tiebreak_depth_jump_counterexample (D_V : ℝ) :
    let f : Fin 7 → ℕ := fun i =>
      match i.1 with | 0 => 103 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 6 | 5 => 13 | _ => 18
    let α : ℝ := (103 : ℝ) / (152 : ℝ)
    let epsOpt : ℝ := optimalBloomFPR bloomConst 1 α
    0 < epsOpt ∧ epsOpt < 1 ∧
      bloomThresholdRatio bloomConst 1 α epsOpt < 1 ∧
      ∃ (T T' : CodeTree (Fin 7)) (p : PMF (Fin 2)) (fp : Fin 2 → ℕ),
        IsHuffmanBuild f ((List.finRange 7).map .leaf) T ∧
        (∀ ω, IsHuffmanBuild (filteredFreq f 0 (fp ω)) ((List.finRange 7).map .leaf) T') ∧
        pmfExpect p (fun ω => (fp ω : ℝ)) = epsOpt * (103 : ℝ) ∧
        T.maxDepth + 1 < T'.maxDepth ∧
        csfTotalCost 1 T f D_V 7 <
          pmfExpect p (fun ω =>
            bloomTotalCost 1 bloomConst epsOpt T' (filteredFreq f 0 (fp ω)) D_V 7 49) := by
  intro f α epsOpt
  have hf_eq : f = tieBreakFreq 103 := by
    funext i; fin_cases i <;> rfl
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hε_pos : 0 < epsOpt := optimalBloomFPR_pos bloomConst_pos zero_lt_one hα0 hα1
  have hε_bounds : (98 / 100 : ℝ) < epsOpt ∧ epsOpt < (99 / 100 : ℝ) := by
    dsimp only [epsOpt, α]
    rw [optimalBloomFPR_eq_div_log, bloomConst_eq_rat, one_mul, div_mul_div_comm]
    have hden : 0 < Real.log 2 * ((103 : ℝ) / 152) := by positivity
    constructor
    · rw [lt_div_iff₀ hden]; linarith
    · rw [div_lt_iff₀ hden]; linarith
  have hε_lt1 : epsOpt < 1 := by linarith
  have hratio_lt1 : bloomThresholdRatio bloomConst 1 α epsOpt < 1 :=
    bloomThresholdRatio_at_optimal_lt_one_of_ne_one bloomConst_pos zero_lt_one hα0 hα1
      (ne_of_lt hε_lt1)
  -- `epsOpt * 103 ∈ (100.94, 101.97)`, so a two-point PMF on `{100, 102}` has mean `epsOpt * 103`.
  let q : ℝ := (102 - epsOpt * 103) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  let p : PMF (Fin 2) :=
    PMF.ofFintype
      (fun ω : Fin 2 => if ω = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) <| by
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]
  let fp : Fin 2 → ℕ := fun ω => if ω = 0 then 100 else 102
  have hmean : pmfExpect p (fun ω => (fp ω : ℝ)) = epsOpt * (103 : ℝ) := by
    unfold pmfExpect
    rw [Fin.sum_univ_two]
    simp only [p, PMF.ofFintype_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, fp,
      ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
    dsimp only [q]
    push_cast
    ring
  have hfreq_eq : ∀ k : ℕ, filteredFreq f 0 k = tieBreakFreq k := by
    intro k
    funext i
    fin_cases i <;> rfl
  refine ⟨hε_pos, hε_lt1, hratio_lt1, tieBreakTreeLow, tieBreakTreeHigh, p, fp,
    hf_eq ▸ isHuffmanBuild_tieBreakTreeLow (by decide), ?_, hmean, by decide, ?_⟩
  · intro ω
    rw [hfreq_eq (fp ω)]
    fin_cases ω
    · exact isHuffmanBuild_tieBreakTreeHigh (by decide)
    · exact isHuffmanBuild_tieBreakTreeHigh (by decide)
  · have hwpl_lo : tieBreakTreeLow.weightedPathLength f = 268 := by decide
    have hwpl_hi0 : tieBreakTreeHigh.weightedPathLength (filteredFreq f 0 (fp 0)) = 265 := by decide
    have hwpl_hi1 : tieBreakTreeHigh.weightedPathLength (filteredFreq f 0 (fp 1)) = 267 := by decide
    have hhdr_lo : huffmanDictHeaderBits 7 tieBreakTreeLow.maxDepth = 14 := by decide
    have hhdr_hi : huffmanDictHeaderBits 7 tieBreakTreeHigh.maxDepth = 21 := by decide
    have hCC : csfTotalCost 1 tieBreakTreeLow f D_V 7 = 282 + D_V := by
      unfold csfTotalCost csfCodeCost
      rw [hwpl_lo, hhdr_lo]
      push_cast; ring
    have hbf_nonneg : 0 ≤ bloomFilterBits bloomConst epsOpt 49 := by
      rw [bloomFilterBits_eq_mul_logb]
      have hinv : 1 ≤ 1 / epsOpt := (one_le_div hε_pos).mpr (le_of_lt hε_lt1)
      have hlog : 0 ≤ Real.logb 2 (1 / epsOpt) := Real.logb_nonneg (by norm_num) hinv
      have hc := bloomConst_pos
      positivity
    have hCB_exp :
        pmfExpect p (fun ω =>
          bloomTotalCost 1 bloomConst epsOpt tieBreakTreeHigh (filteredFreq f 0 (fp ω)) D_V 7 49) =
          (288 - 2 * q) + D_V + bloomFilterBits bloomConst epsOpt 49 := by
      unfold pmfExpect bloomTotalCost bloomCodeCost
      rw [Fin.sum_univ_two]
      simp only [p, PMF.ofFintype_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1),
        hwpl_hi0, hwpl_hi1, hhdr_hi]
      push_cast
      ring
    rw [hCC, hCB_exp]
    linarith

/-- **Formalization Note Counterexample 4 (`main.tex:762`)**:
The remark `l'_max = l_max + 1 ↔ f'₀ ≤ min_{i ≥ 1} f_i` fails on the 5-symbol frequency vector
`F = (10, 2, 2, 2, 2)` with `f'₀ = 1 ≤ 2 = min_{i ≥ 1} f_i`: there exist valid Huffman builds `T`
for `F` and `T'` for `filteredFreq F 0 1` (in fact every Huffman build on each has `maxDepth = 3`)
with `T.maxDepth = 3`, `T'.maxDepth = 3 ≠ 4`. -/
theorem maxdepth_iff_min_freq_counterexample :
    let f : Fin 5 → ℕ := fun i => if i = 0 then 10 else 2
    ∃ (T T' : CodeTree (Fin 5)),
      IsHuffmanBuild f ((List.finRange 5).map .leaf) T ∧
      IsHuffmanBuild (filteredFreq f 0 1) ((List.finRange 5).map .leaf) T' ∧
      (∀ i : Fin 5, i ≠ 0 → 1 ≤ f i) ∧
      T.maxDepth = 3 ∧ T'.maxDepth = 3 ∧ T'.maxDepth ≠ T.maxDepth + 1 := by
  intro f
  let l0 : CodeTree (Fin 5) := .leaf 0
  let l1 : CodeTree (Fin 5) := .leaf 1
  let l2 : CodeTree (Fin 5) := .leaf 2
  let l3 : CodeTree (Fin 5) := .leaf 3
  let l4 : CodeTree (Fin 5) := .leaf 4
  let T : CodeTree (Fin 5) := .branch l0 (.branch (.branch l1 l2) (.branch l3 l4))
  let T' : CodeTree (Fin 5) := .branch (.branch l3 l4) (.branch l2 (.branch l0 l1))
  have hinit : (List.finRange 5).map CodeTree.leaf = [l0, l1, l2, l3, l4] := rfl
  have hT_build : IsHuffmanBuild f ((List.finRange 5).map .leaf) T := by
    rw [hinit]
    refine IsHuffmanBuild.step (t₁ := l1) (t₂ := l2) (F_rest := [l0, l3, l4])
      ⟨perm_pull2 l0 l1 l2 [l3, l4], fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> simp [l0, l1, l2, l3, l4, f]⟩ ?_
    refine IsHuffmanBuild.step (t₁ := l3) (t₂ := l4) (F_rest := [l0, .branch l1 l2])
      ⟨(perm_pull2_of_four (.branch l1 l2) l0 l3 l4 []).trans
        (((List.Perm.swap l0 (.branch l1 l2) []).cons l4).cons l3), fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [l0, l1, l2, l3, l4, f]⟩ ?_
    refine IsHuffmanBuild.step (t₁ := .branch l1 l2) (t₂ := .branch l3 l4) (F_rest := [l0])
      ⟨perm_pull1_2 (.branch l3 l4) l0 (.branch l1 l2) [], fun t ht => by
        simp only [List.mem_singleton] at ht; subst ht
        simp [l0, l1, l2, l3, l4, f]⟩ ?_
    refine IsHuffmanBuild.step (t₁ := l0) (t₂ := .branch (.branch l1 l2) (.branch l3 l4))
      (F_rest := []) ⟨List.Perm.swap l0 _ [], fun _ ht => nomatch ht⟩ ?_
    exact IsHuffmanBuild.single _
  have hT'_build : IsHuffmanBuild (filteredFreq f 0 1) ((List.finRange 5).map .leaf) T' := by
    rw [hinit]
    refine IsHuffmanBuild.step (t₁ := l0) (t₂ := l1) (F_rest := [l2, l3, l4])
      ⟨List.Perm.refl _, fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> simp [l0, l1, l2, l3, l4, filteredFreq, f]⟩ ?_
    refine IsHuffmanBuild.step (t₁ := l3) (t₂ := l4) (F_rest := [l2, .branch l0 l1])
      ⟨(perm_pull2_of_four (.branch l0 l1) l2 l3 l4 []).trans
        (((List.Perm.swap l2 (.branch l0 l1) []).cons l4).cons l3), fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [l0, l1, l2, l3, l4, filteredFreq, f]⟩ ?_
    refine IsHuffmanBuild.step (t₁ := l2) (t₂ := .branch l0 l1) (F_rest := [.branch l3 l4])
      ⟨perm_pull2 (.branch l3 l4) l2 (.branch l0 l1) [], fun t ht => by
        simp only [List.mem_singleton] at ht; subst ht
        simp [l0, l1, l2, l3, l4, filteredFreq, f]⟩ ?_
    refine IsHuffmanBuild.step (t₁ := .branch l3 l4) (t₂ := .branch l2 (.branch l0 l1))
      (F_rest := []) ⟨List.Perm.swap _ _ [], fun _ ht => nomatch ht⟩ ?_
    exact IsHuffmanBuild.single _
  refine ⟨T, T', hT_build, hT'_build, fun i hi => by fin_cases i <;> simp [f] at hi ⊢,
    rfl, rfl, by decide⟩

end FormalizationNoteCounterexamples

end Papers.arxiv_2305_16545
