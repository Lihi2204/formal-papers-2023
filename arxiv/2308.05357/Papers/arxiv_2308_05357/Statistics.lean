module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Xueming Tang, Songfeng Lu, Hao
   Yang, "Quantum-inspired Hash Function Based on Parity-dependent Quantum Walks with Memory",
   arXiv:2308.05357, https://arxiv.org/abs/2308.05357. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2308_05357.Defs

import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_05357.Dynamics
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Statistical Performance & Stability Indicators (`arXiv:2308.05357`, Sections 4–5)

This module formalizes the exact mathematical definitions, algebraic identities, theoretical
distributions, and information-theoretic divergences used in Sections 4 and 5
(`main.tex:139–285`):

## Main definitions

- `changedBitCount`, `meanChangedBits`, `meanChangedProb`, `stdChangedBits`, `stdChangedProb`,
  `compositeDC`: diffusion and confusion indicators (`B_i`, `B̄`, `P`, `ΔB`, `ΔP`, `I_DC`;
  Section 4.2, `main.tex:140–149`) built on `Mathlib.InformationTheory.Hamming.hammingDist`.
- `flippedExpCount`, `meanFlippedExps`, `stdFlippedExps`: uniform distribution indicators
  (`T_j`, `T̄`, `ΔT`; Section 4.3, `main.tex:178–183`).
- `byteCount`, `hitBinomialPMF`, `theoreticalHitCount`: theoretical byte-collision binomial
  distribution `P^t(ω)` and rounded counts `W_N^t(ω)` (Eq. (7), `main.tex:220–229`) connected to
  `ProbabilityTheory.binomial`.
- `klDivBits`, `midpointPMF`, `jsDivBits`: base-2 Kullback–Leibler divergence `D_{KL}` (Eq. (8),
  `main.tex:233`) and Jensen–Shannon divergence `D_{JS}` (Eq. (10), `main.tex:278`) built on
  `InformationTheory.klDiv` and `TauCeti.klDiv_eq_ofReal_sum_log_singleton`.
- `meanAbsByteDiff`: mean absolute difference per byte `d̄_{byte}^e` (Eq. (9), `main.tex:239`).

## Main results

- `meanFlippedExps_eq_mul_meanChangedProb`: double-counting identity `T̄ = N · P`
  (`main.tex:184, 282`).
- `stdChangedProb_eq_div`: exact scaling `ΔP = ΔB / L` (`main.tex:144–148`).
- `theoreticalHitCount_296_le_three`, `theoreticalHitCount_296_ge_four`,
  `theoreticalHitCount_264_le_three`, `theoreticalHitCount_264_ge_four`: exact verification of
  the theoretical byte-collision count tables `{8652, 1255, 89, 4, 0, ...}` (296-bit) and
  `{8788, 1137, 71, 3, 0, ...}` (264-bit) (`main.tex:229`).
- `klDivBits_eq_ofReal_sum_logb`, `klDivBits_eq_top_of_zero_right`: finite log-base-2 sum form
  (Eq. (8)) and proof that `P^e(ω) = 0 < P^t(ω)` forces `D_{KL}(P^t ‖ P^e) = ∞` (`main.tex:235`).
- `expected_abs_diff_uniform_fin`, `expected_abs_diff_uniform_byte`: exact theoretical value
  `E[|U - V|] = (K² - 1) / (3K)`, giving `21845 / 256 = 85.33203125 ≈ 85.33` at `K = 256`
  (`main.tex:241`).
- `jsDivBits_comm`, `jsDivBits_self`, `jsDivBits_eq_zero_iff`, `jsDivBits_le_one`,
  `jsDivBits_ne_top`: fundamental properties of Jensen–Shannon divergence (Eq. (10)).
-/

public section

namespace Papers.arxiv_2308_05357

open Finset InformationTheory MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 4.2 & 4.3: Diffusion, Confusion, and Uniform Distribution Indicators -/

/-- Hamming distance `B_i` between the `i`-th pair of `L`-bit hash values (`main.tex:140`),
defined via Mathlib's `hammingDist`. -/
public def changedBitCount {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) (i : Fin N) : ℕ :=
  hammingDist (h₀ i) (h₁ i)

/-- Mean changed bit number `B̄ = (∑_{i=1}^N B_i) / N` (Section 4.2, item 1, `main.tex:142`). -/
public noncomputable def meanChangedBits {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  (∑ i : Fin N, (changedBitCount h₀ h₁ i : ℝ)) / (N : ℝ)

/-- Mean changed probability `P = B̄ / L` as a fraction in `[0, 1]` (Section 4.2, item 2,
`main.tex:143`, where `100% = 1`). -/
public noncomputable def meanChangedProb {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  meanChangedBits h₀ h₁ / (L : ℝ)

/-- Sample standard deviation `ΔB = √(∑ (B_i - B̄)² / (N - 1))` (Section 4.2, item 3,
`main.tex:144–145`). -/
public noncomputable def stdChangedBits {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  Real.sqrt ((∑ i : Fin N, ((changedBitCount h₀ h₁ i : ℝ) - meanChangedBits h₀ h₁) ^ 2) /
    ((N : ℝ) - 1))

/-- Sample standard deviation `ΔP = √(∑ (B_i / L - P)² / (N - 1))` (Section 4.2, item 4,
`main.tex:146–147`, as a fraction). -/
public noncomputable def stdChangedProb {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  Real.sqrt ((∑ i : Fin N, ((changedBitCount h₀ h₁ i : ℝ) / (L : ℝ) - meanChangedProb h₀ h₁) ^ 2) /
    ((N : ℝ) - 1))

/-- Composite diffusion-and-confusion indicator `I_{DC} = (ΔP + |P - 1/2|) / 2` (`main.tex:149`). -/
public noncomputable def compositeDC {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  (stdChangedProb h₀ h₁ + |meanChangedProb h₀ h₁ - 1 / 2|) / 2

/-- Number `T_j` of experiments in which bit `j` differs between `H(msg₀)` and `H(msg₁)`
(Section 4.3, `main.tex:178`). -/
public def flippedExpCount {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) (j : Fin L) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ h₀ i j ≠ h₁ i j).card

/-- Mean flipped experiment count `T̄ = (∑_{j=1}^L T_j) / L` (Section 4.3, item 1,
`main.tex:180`). -/
public noncomputable def meanFlippedExps {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  (∑ j : Fin L, (flippedExpCount h₀ h₁ j : ℝ)) / (L : ℝ)

/-- Standard deviation `ΔT = √(∑ (T_j - T̄)² / (L - 1))` (Section 4.3, item 2,
`main.tex:181–182`). -/
public noncomputable def stdFlippedExps {N L : ℕ} (h₀ h₁ : Fin N → Fin L → Bool) : ℝ :=
  Real.sqrt ((∑ j : Fin L, ((flippedExpCount h₀ h₁ j : ℝ) - meanFlippedExps h₀ h₁) ^ 2) /
    ((L : ℝ) - 1))

/-- Double-counting identity: summing Hamming distances across experiments equals summing flipped
experiment counts across bit positions (`∑_{i=1}^N B_i = ∑_{j=1}^L T_j`). -/
public theorem sum_changedBitCount_eq_sum_flippedExpCount {N L : ℕ}
    (h₀ h₁ : Fin N → Fin L → Bool) :
    ∑ i : Fin N, changedBitCount h₀ h₁ i = ∑ j : Fin L, flippedExpCount h₀ h₁ j := by
  have hB (i : Fin N) :
      changedBitCount h₀ h₁ i = ∑ j : Fin L, if h₀ i j ≠ h₁ i j then 1 else 0 := by
    rw [changedBitCount, hammingDist, Finset.card_filter]
  have hT (j : Fin L) :
      flippedExpCount h₀ h₁ j = ∑ i : Fin N, if h₀ i j ≠ h₁ i j then 1 else 0 := by
    rw [flippedExpCount, Finset.card_filter]
  simp_rw [hB, hT]
  exact Finset.sum_comm

/-- **Theoretical equivalence `T̄ = N · P` (`main.tex:184, 282`)**: when the same `N > 0` pairs of
`L`-bit hash values (`L > 0`) are analyzed in both tests, `T̄ = N · P`. -/
public theorem meanFlippedExps_eq_mul_meanChangedProb {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (h₀ h₁ : Fin N → Fin L → Bool) :
    meanFlippedExps h₀ h₁ = (N : ℝ) * meanChangedProb h₀ h₁ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hsum : (∑ j : Fin L, (flippedExpCount h₀ h₁ j : ℝ)) =
      ∑ i : Fin N, (changedBitCount h₀ h₁ i : ℝ) := by
    exact_mod_cast (sum_changedBitCount_eq_sum_flippedExpCount h₀ h₁).symm
  unfold meanFlippedExps meanChangedProb meanChangedBits
  rw [hsum]
  field_simp

/-- Exact scaling relation `ΔP = ΔB / L` for `L > 0` (`main.tex:144–148`). -/
public theorem stdChangedProb_eq_div {N L : ℕ} (hL : 0 < L) (h₀ h₁ : Fin N → Fin L → Bool) :
    stdChangedProb h₀ h₁ = stdChangedBits h₀ h₁ / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  unfold stdChangedProb stdChangedBits meanChangedProb
  set v : ℝ := (∑ i : Fin N, ((changedBitCount h₀ h₁ i : ℝ) - meanChangedBits h₀ h₁) ^ 2) /
    ((N : ℝ) - 1)
  have hsum :
      (∑ i : Fin N, ((changedBitCount h₀ h₁ i : ℝ) / (L : ℝ) -
          meanChangedBits h₀ h₁ / (L : ℝ)) ^ 2) / ((N : ℝ) - 1) = v / (L : ℝ) ^ 2 := by
    have h1 :
        (∑ i : Fin N, ((changedBitCount h₀ h₁ i : ℝ) / (L : ℝ) -
            meanChangedBits h₀ h₁ / (L : ℝ)) ^ 2) =
        (∑ i : Fin N, ((changedBitCount h₀ h₁ i : ℝ) - meanChangedBits h₀ h₁) ^ 2) /
          (L : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_div, div_pow]
    rw [h1, div_right_comm]
  rw [hsum]
  by_cases hv : 0 ≤ v
  · rw [Real.sqrt_div hv, Real.sqrt_sq (le_of_lt hLpos)]
  · push Not at hv
    have hv' : v / (L : ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hv) (sq_nonneg _)
    rw [Real.sqrt_eq_zero_of_nonpos hv', Real.sqrt_eq_zero_of_nonpos (le_of_lt hv), zero_div]

/-- Mean changed probability lies in `[0, 1]` whenever `N > 0` and `L > 0`. -/
public theorem meanChangedProb_mem_Icc {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (h₀ h₁ : Fin N → Fin L → Bool) :
    0 ≤ meanChangedProb h₀ h₁ ∧ meanChangedProb h₀ h₁ ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  unfold meanChangedProb meanChangedBits
  constructor
  · positivity
  · rw [div_le_one hLpos, div_le_iff₀ hNpos]
    have hle : ∀ i : Fin N, (changedBitCount h₀ h₁ i : ℝ) ≤ (L : ℝ) := by
      intro i
      have hcard : changedBitCount h₀ h₁ i ≤ L := by
        rw [changedBitCount, hammingDist]
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      exact_mod_cast hcard
    calc ∑ i : Fin N, (changedBitCount h₀ h₁ i : ℝ)
        ≤ ∑ _ : Fin N, (L : ℝ) := Finset.sum_le_sum fun i _ ↦ hle i
      _ = (N : ℝ) * (L : ℝ) := by simp [Finset.sum_const]
      _ = (L : ℝ) * (N : ℝ) := mul_comm _ _

/-! ### Section 4.4: Collision Resistance Binomial Model & Exact Tables (Eq. (7)) -/

/-- Number of bytes `g = ⌈(n × m) / 8⌉` representing an `n × m`-bit hash (`main.tex:220`). -/
public def byteCount (n m : ℕ) : ℕ :=
  (n * m + 7) / 8

/-- `g = 37` for `QHFM-P-296` (`n = 37, m = 8`, `main.tex:229`). -/
public theorem byteCount_296 : byteCount 37 8 = 37 := by decide

/-- `g = 33` for `QHFM-P-264` (`n = 33, m = 8`, `main.tex:229`). -/
public theorem byteCount_264 : byteCount 33 8 = 33 := by decide

/-- Single-byte collision probability `p = 1 / 256 ∈ [0, 1]`. -/
public noncomputable def byteHitProb : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 256, by norm_num, by norm_num⟩

/-- Theoretical byte-hit probability distribution `P^t(ω) = C(g, ω) (1/2^8)^ω (1 - 1/2^8)^{g - ω}`
(Eq. (7), `main.tex:226`), constructed as a `PMF (Fin (g + 1))` agreeing with Mathlib's
`ProbabilityTheory.binomial g byteHitProb`. -/
public noncomputable def hitBinomialPMF (g : ℕ) : PMF (Fin (g + 1)) :=
  PMF.ofFintype
    (fun ω : Fin (g + 1) ↦
      ENNReal.ofReal ((ProbabilityTheory.binomial g byteHitProb).real {ω.val})) <| by
    have hterm (ω : Fin (g + 1)) :
        (ProbabilityTheory.binomial g byteHitProb).real {ω.val} =
          (g.choose ω.val : ℝ) * (1 / 256 : ℝ) ^ ω.val * (255 / 256 : ℝ) ^ (g - ω.val) := by
      rw [ProbabilityTheory.binomial_real_singleton]
      simp only [byteHitProb]
      norm_num
    have hnn (ω : Fin (g + 1)) :
        0 ≤ (ProbabilityTheory.binomial g byteHitProb).real {ω.val} := by
      rw [hterm]
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnn ω)]
    have hsum :
        (∑ ω : Fin (g + 1), (ProbabilityTheory.binomial g byteHitProb).real {ω.val}) = 1 := by
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ (g.choose k : ℝ) * (1 / 256 : ℝ) ^ k * (255 / 256 : ℝ) ^ (g - k))]
      have hbin := add_pow (1 / 256 : ℝ) (255 / 256 : ℝ) g
      have h1 : (1 / 256 : ℝ) + 255 / 256 = 1 := by norm_num
      rw [h1, one_pow] at hbin
      exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans hbin.symm
    rw [hsum, ENNReal.ofReal_one]

/-- Connection to Mathlib's `ProbabilityTheory.binomial`: `hitBinomialPMF g ω` equals the
singleton mass of `ProbabilityTheory.binomial g byteHitProb` at `ω.val`. -/
public theorem hitBinomialPMF_toReal_eq_binomial (g : ℕ) (ω : Fin (g + 1)) :
    (hitBinomialPMF g ω).toReal =
      (ProbabilityTheory.binomial g byteHitProb).real {ω.val} := by
  change (ENNReal.ofReal ((ProbabilityTheory.binomial g byteHitProb).real {ω.val})).toReal = _
  exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg

/-- Explicit real-valued formula for `P^t(ω)` matching Eq. (7) (`main.tex:226`). -/
public theorem hitBinomialPMF_toReal (g : ℕ) (ω : Fin (g + 1)) :
    (hitBinomialPMF g ω).toReal =
      (g.choose ω.val : ℝ) * (1 / 256 : ℝ) ^ ω.val * (255 / 256 : ℝ) ^ (g - ω.val) := by
  rw [hitBinomialPMF_toReal_eq_binomial, ProbabilityTheory.binomial_real_singleton]
  simp only [byteHitProb]
  norm_num

/-- Every outcome `ω ∈ Fin (g + 1)` has strictly positive theoretical probability `P^t(ω) ≠ 0`
(`main.tex:235`). -/
public theorem hitBinomialPMF_ne_zero (g : ℕ) (ω : Fin (g + 1)) :
    hitBinomialPMF g ω ≠ 0 := by
  have hpos : 0 < (hitBinomialPMF g ω).toReal := by
    rw [hitBinomialPMF_toReal]
    have hch : 0 < g.choose ω.val := Nat.choose_pos (Nat.lt_succ_iff.mp ω.isLt)
    positivity
  intro h0
  rw [h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Theoretical rounded hit count `W_N^t(ω) = int[N × P^t(ω)]` (Eq. (7), `main.tex:225–227`). -/
public noncomputable def theoreticalHitCount (N g : ℕ) (ω : Fin (g + 1)) : ℕ :=
  Int.toNat (round ((N : ℝ) * (hitBinomialPMF g ω).toReal))

private theorem theoreticalHitCount_eq_of_bounds {N g k : ℕ} {ω : Fin (g + 1)}
    (hlo : (k : ℝ) - 1 / 2 ≤ (N : ℝ) * (hitBinomialPMF g ω).toReal)
    (hhi : (N : ℝ) * (hitBinomialPMF g ω).toReal < (k : ℝ) + 1 / 2) :
    theoreticalHitCount N g ω = k := by
  have hr : round ((N : ℝ) * (hitBinomialPMF g ω).toReal) = (k : ℤ) := by
    rw [round_eq_iff]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [theoreticalHitCount, hr, Int.toNat_natCast]

private theorem hitBinomialPMF_toReal_antitone_of_ge_four {g : ℕ} (hg : g ≤ 37)
    {k : ℕ} (hk4 : 4 ≤ k) (hkle : k + 1 ≤ g) :
    (hitBinomialPMF g ⟨k + 1, by omega⟩).toReal ≤ (hitBinomialPMF g ⟨k, by omega⟩).toReal := by
  rw [hitBinomialPMF_toReal, hitBinomialPMF_toReal]
  dsimp only
  have hchoose : (g.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (g.choose k : ℝ) * (g - k : ℝ) := by
    have hnat : g.choose (k + 1) * (k + 1) = g.choose k * (g - k) := by
      have h1 := Nat.choose_succ_right_eq g k
      linarith
    have hcast : ((g.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((g.choose k * (g - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : k ≤ g)] at hcast
    exact hcast
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hchoose_eq : (g.choose (k + 1) : ℝ) = (g.choose k : ℝ) * (g - k : ℝ) / (k + 1 : ℝ) := by
    field_simp
    linarith
  have hsub : g - k = (g - (k + 1)) + 1 := by omega
  rw [hchoose_eq, hsub, pow_succ, pow_succ]
  have hgk_le : (g - k : ℝ) ≤ 255 * (k + 1 : ℝ) := by
    have h1 : (g : ℝ) ≤ 37 := by exact_mod_cast hg
    have h2 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hfrac : (g - k : ℝ) / (k + 1 : ℝ) * (1 / 256 : ℝ) ≤ 255 / 256 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
    linarith
  have hmain :
      (g.choose k : ℝ) * (1 / 256 : ℝ) ^ k * (255 / 256 : ℝ) ^ (g - (k + 1)) *
        ((g - k : ℝ) / (k + 1 : ℝ) * (1 / 256 : ℝ)) ≤
      (g.choose k : ℝ) * (1 / 256 : ℝ) ^ k * (255 / 256 : ℝ) ^ (g - (k + 1)) * (255 / 256 : ℝ) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hlhs :
      (g.choose k : ℝ) * (g - k : ℝ) / (k + 1 : ℝ) * ((1 / 256 : ℝ) ^ k * (1 / 256 : ℝ)) *
        (255 / 256 : ℝ) ^ (g - (k + 1)) =
      (g.choose k : ℝ) * (1 / 256 : ℝ) ^ k * (255 / 256 : ℝ) ^ (g - (k + 1)) *
        ((g - k : ℝ) / (k + 1 : ℝ) * (1 / 256 : ℝ)) := by ring
  have hrhs :
      (g.choose k : ℝ) * (1 / 256 : ℝ) ^ k * ((255 / 256 : ℝ) ^ (g - (k + 1)) * (255 / 256 : ℝ)) =
      (g.choose k : ℝ) * (1 / 256 : ℝ) ^ k * (255 / 256 : ℝ) ^ (g - (k + 1)) * (255 / 256 : ℝ) := by
    ring
  rw [hlhs, hrhs]
  exact hmain

private theorem hitBinomialPMF_toReal_le_four {g : ℕ} (hg : g ≤ 37) (hg4 : 4 ≤ g)
    (ω : Fin (g + 1)) (hω : 4 ≤ ω.val) :
    (hitBinomialPMF g ω).toReal ≤ (hitBinomialPMF g ⟨4, by omega⟩).toReal := by
  obtain ⟨k, hk⟩ := ω
  dsimp only at hω
  have hrec : ∀ m : ℕ, 4 ≤ m → ∀ hm : m ≤ g,
      (hitBinomialPMF g ⟨m, by omega⟩).toReal ≤ (hitBinomialPMF g ⟨4, by omega⟩).toReal := by
    intro m hm4 hmg
    induction m with
    | zero => omega
    | succ d ih =>
      by_cases hd : d < 4
      · have hdeq : (⟨d + 1, by omega⟩ : Fin (g + 1)) = ⟨4, by omega⟩ :=
          Fin.ext (show d + 1 = 4 by omega)
        rw [hdeq]
      · have hd4 : 4 ≤ d := by omega
        exact le_trans (hitBinomialPMF_toReal_antitone_of_ge_four hg hd4 hmg)
          (ih hd4 (by omega))
  exact hrec k hω (by omega)

/-- **Section 4.4 (`main.tex:229`)**: for 296-bit hashes (`g = 37, N = 10000`), the theoretical
collision hit counts at `ω = 0, 1, 2, 3` are `{8652, 1255, 89, 4}`. -/
public theorem theoreticalHitCount_296_le_three :
    theoreticalHitCount 10000 37 ⟨0, by decide⟩ = 8652 ∧
    theoreticalHitCount 10000 37 ⟨1, by decide⟩ = 1255 ∧
    theoreticalHitCount 10000 37 ⟨2, by decide⟩ = 89 ∧
    theoreticalHitCount 10000 37 ⟨3, by decide⟩ = 4 := by
  have hc2 : Nat.choose 37 2 = 666 := by decide
  have hc3 : Nat.choose 37 3 = 7770 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;> norm_num
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;> norm_num
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;>
      simp only [hc2] <;> norm_num
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;>
      simp only [hc3] <;> norm_num

/-- **Section 4.4 (`main.tex:229`)**: for 296-bit hashes (`g = 37, N = 10000`), `W_N^t(ω) = 0` for
every `ω ≥ 4`. -/
public theorem theoreticalHitCount_296_ge_four (ω : Fin 38) (hω : 4 ≤ ω.val) :
    theoreticalHitCount 10000 37 ω = 0 := by
  have hc4 : Nat.choose 37 4 = 66045 := by decide
  apply theoreticalHitCount_eq_of_bounds
  · have hnn : 0 ≤ (10000 : ℝ) * (hitBinomialPMF 37 ω).toReal := by positivity
    linarith
  · have hle := hitBinomialPMF_toReal_le_four (g := 37) (by omega) (by omega) ω hω
    have h4 : (10000 : ℝ) * (hitBinomialPMF 37 ⟨4, by decide⟩).toReal < (0 : ℕ) + 1 / 2 := by
      rw [hitBinomialPMF_toReal]
      simp only [hc4]
      norm_num
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 10000)]

/-- **Section 4.4 (`main.tex:229`)**: for 264-bit hashes (`g = 33, N = 10000`), the theoretical
collision hit counts at `ω = 0, 1, 2, 3` are `{8788, 1137, 71, 3}`. -/
public theorem theoreticalHitCount_264_le_three :
    theoreticalHitCount 10000 33 ⟨0, by decide⟩ = 8788 ∧
    theoreticalHitCount 10000 33 ⟨1, by decide⟩ = 1137 ∧
    theoreticalHitCount 10000 33 ⟨2, by decide⟩ = 71 ∧
    theoreticalHitCount 10000 33 ⟨3, by decide⟩ = 3 := by
  have hc2 : Nat.choose 33 2 = 528 := by decide
  have hc3 : Nat.choose 33 3 = 5456 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;> norm_num
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;> norm_num
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;>
      simp only [hc2] <;> norm_num
  · apply theoreticalHitCount_eq_of_bounds <;> rw [hitBinomialPMF_toReal] <;>
      simp only [hc3] <;> norm_num

/-- **Section 4.4 (`main.tex:229`)**: for 264-bit hashes (`g = 33, N = 10000`), `W_N^t(ω) = 0` for
every `ω ≥ 4`. -/
public theorem theoreticalHitCount_264_ge_four (ω : Fin 34) (hω : 4 ≤ ω.val) :
    theoreticalHitCount 10000 33 ω = 0 := by
  have hc4 : Nat.choose 33 4 = 40920 := by decide
  apply theoreticalHitCount_eq_of_bounds
  · have hnn : 0 ≤ (10000 : ℝ) * (hitBinomialPMF 33 ω).toReal := by positivity
    linarith
  · have hle := hitBinomialPMF_toReal_le_four (g := 33) (by omega) (by omega) ω hω
    have h4 : (10000 : ℝ) * (hitBinomialPMF 33 ⟨4, by decide⟩).toReal < (0 : ℕ) + 1 / 2 := by
      rw [hitBinomialPMF_toReal]
      simp only [hc4]
      norm_num
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 10000)]

/-! ### Section 4.4 & 5: KL Divergence (Eq. (8)) and Jensen–Shannon Divergence (Eq. (10)) -/

/-- Base-2 Kullback–Leibler divergence `D_{KL}(p ‖ q)` on probability mass functions,
defined as Mathlib's `InformationTheory.klDiv` normalized by `log 2` (Eq. (8), `main.tex:233`). -/
public noncomputable def klDivBits {α : Type*} [MeasurableSpace α] (p q : PMF α) : ℝ≥0∞ :=
  klDiv p.toMeasure q.toMeasure / ENNReal.ofReal (Real.log 2)

/-- **Equation (8) (`main.tex:233`)**: when `q` has full support (`∀ x, q x ≠ 0`), `klDivBits p q`
equals the finite base-2 log-ratio sum `∑ x, p(x) · log₂(p(x) / q(x))`. -/
public theorem klDivBits_eq_ofReal_sum_logb {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hq : ∀ x : α, q x ≠ 0) :
    klDivBits p q =
      ENNReal.ofReal (∑ x : α, (p x).toReal * Real.logb 2 ((p x).toReal / (q x).toReal)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqmeas : ∀ x : α, q.toMeasure {x} ≠ 0 := by
    intro x
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    exact hq x
  rw [klDivBits, TauCeti.klDiv_eq_ofReal_sum_log_singleton hqmeas]
  have hp1 : p.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have hq1 : q.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [hp1, hq1, add_sub_cancel_right]
  have hsum : (∑ x : α, p.toMeasure.real {x} * Real.log (p.toMeasure.real {x} /
        q.toMeasure.real {x})) =
      ∑ x : α, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rw [hsum, ← ENNReal.ofReal_div_of_pos hlog2, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

/-- Whenever `q` has full support (in particular for `hitBinomialPMF g`), `D_{KL}(p ‖ q)` is
finite. -/
public theorem klDivBits_ne_top_of_pos {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hq : ∀ x : α, q x ≠ 0) :
    klDivBits p q ≠ ⊤ := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [klDivBits_eq_ofReal_sum_logb p q hq]
  exact ENNReal.ofReal_ne_top

/-- **Section 4.4 (`main.tex:235`)**: if there exists `ω` with `p ω ≠ 0` and `q ω = 0` (as occurs
for `D_{KL}(P^t ‖ P^e)` whenever an experimental hit count `W_N^e(ω) = 0`), then
`klDivBits p q = ∞`. -/
public theorem klDivBits_eq_top_of_zero_right {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (x : α) (hp : p x ≠ 0) (hq : q x = 0) :
    klDivBits p q = ⊤ := by
  have hnotac : ¬ p.toMeasure ≪ q.toMeasure := by
    intro hac
    have hq0 : q.toMeasure {x} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hq]
    have hp0 : p.toMeasure {x} = 0 := hac hq0
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at hp0
    exact hp hp0
  have hlog2_ne_top : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [klDivBits, klDiv_of_not_ac hnotac, ENNReal.top_div_of_ne_top hlog2_ne_top]

/-- `D_{KL}(p ‖ q) = 0` if and only if `p = q`. -/
public theorem klDivBits_eq_zero_iff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    klDivBits p q = 0 ↔ p = q := by
  have hnetop : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [klDivBits, ENNReal.div_eq_zero_iff]
  simp only [hnetop, or_false, klDiv_eq_zero_iff]
  constructor
  · intro h
    ext x
    have hx := congrArg (fun μ : Measure α ↦ μ {x}) h
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] using hx
  · rintro rfl
    rfl

private theorem pmf_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) : ∑ x : α, p x = 1 := by
  have h := p.tsum_coe
  rwa [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x)))] at h

private theorem ennreal_two_mul_div_two (a : ℝ≥0∞) : 2 * a / 2 = a := by
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul]

private theorem ennreal_mul_div_two (a : ℝ≥0∞) : 2 * (a / 2) = a := by
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]

/-- Midpoint probability distribution `M = (P₀ + P₁) / 2` (Section 5, `main.tex:280`). -/
public noncomputable def midpointPMF {α : Type*} [Fintype α] (p₀ p₁ : PMF α) : PMF α :=
  PMF.ofFintype (fun x ↦ (p₀ x + p₁ x) / 2) <| by
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, pmf_sum_eq_one p₀, pmf_sum_eq_one p₁,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

@[simp] public theorem midpointPMF_apply {α : Type*} [Fintype α] (p₀ p₁ : PMF α) (x : α) :
    midpointPMF p₀ p₁ x = (p₀ x + p₁ x) / 2 := by
  rfl

/-- Symmetry of the midpoint distribution: `M(P₀, P₁) = M(P₁, P₀)`. -/
public theorem midpointPMF_comm {α : Type*} [Fintype α] (p₀ p₁ : PMF α) :
    midpointPMF p₀ p₁ = midpointPMF p₁ p₀ := by
  ext x
  simp only [midpointPMF_apply, add_comm]

/-- Midpoint of a distribution with itself is itself. -/
public theorem midpointPMF_self {α : Type*} [Fintype α] (p : PMF α) :
    midpointPMF p p = p := by
  ext x
  rw [midpointPMF_apply, ← two_mul, ennreal_two_mul_div_two]

/-- Base-2 Jensen–Shannon divergence `D_{JS}(P₀, P₁) = (D_{KL}(P₀ ‖ M) + D_{KL}(P₁ ‖ M)) / 2`
(Eq. (10), `main.tex:278–280`). -/
public noncomputable def jsDivBits {α : Type*} [Fintype α] [MeasurableSpace α]
    (p₀ p₁ : PMF α) : ℝ≥0∞ :=
  (klDivBits p₀ (midpointPMF p₀ p₁) + klDivBits p₁ (midpointPMF p₀ p₁)) / 2

/-- Symmetry of Jensen–Shannon divergence: `D_{JS}(P₀, P₁) = D_{JS}(P₁, P₀)`. -/
public theorem jsDivBits_comm {α : Type*} [Fintype α] [MeasurableSpace α]
    (p₀ p₁ : PMF α) :
    jsDivBits p₀ p₁ = jsDivBits p₁ p₀ := by
  rw [jsDivBits, jsDivBits, midpointPMF_comm, add_comm]

/-- `D_{JS}(P, P) = 0`. -/
public theorem jsDivBits_self {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : PMF α) :
    jsDivBits p p = 0 := by
  rw [jsDivBits, midpointPMF_self, klDivBits, klDiv_self]
  simp

/-- `D_{JS}(P₀, P₁) = 0` if and only if `P₀ = P₁`. -/
public theorem jsDivBits_eq_zero_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p₀ p₁ : PMF α) :
    jsDivBits p₀ p₁ = 0 ↔ p₀ = p₁ := by
  constructor
  · intro h
    rw [jsDivBits, ENNReal.div_eq_zero_iff] at h
    have hsum : klDivBits p₀ (midpointPMF p₀ p₁) + klDivBits p₁ (midpointPMF p₀ p₁) = 0 :=
      h.resolve_right (by norm_num)
    rw [add_eq_zero] at hsum
    have h0 := (klDivBits_eq_zero_iff p₀ (midpointPMF p₀ p₁)).mp hsum.1
    have h1 := (klDivBits_eq_zero_iff p₁ (midpointPMF p₀ p₁)).mp hsum.2
    exact h0.trans h1.symm
  · rintro rfl
    exact jsDivBits_self p₀

private theorem klDiv_le_log_two_midpoint {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p₀ p₁ : PMF α) :
    klDiv p₀.toMeasure (midpointPMF p₀ p₁).toMeasure ≤ ENNReal.ofReal (Real.log 2) := by
  set m := midpointPMF p₀ p₁
  have hle_two : ∀ x : α, p₀ x ≤ 2 * m x := by
    intro x
    simp only [m, midpointPMF_apply]
    rw [ennreal_mul_div_two]
    exact le_self_add
  have hac : p₀.toMeasure ≪ m.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← MeasureTheory.sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hm0 : m.toMeasure {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at hm0 ⊢
    have hpx := hle_two x
    rw [hm0, mul_zero] at hpx
    exact le_antisymm hpx bot_le
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite]
  have hp1 : p₀.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have hm1 : m.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [hp1, hm1, add_sub_cancel_right]
  rw [integral_fintype (f := llr p₀.toMeasure m.toMeasure) (μ := p₀.toMeasure) Integrable.of_finite]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ x : α, p₀.toMeasure.real {x} • llr p₀.toMeasure m.toMeasure x
      ≤ ∑ x : α, p₀.toMeasure.real {x} * Real.log 2 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        simp only [smul_eq_mul]
        by_cases hpx : p₀ x = 0
        · have hpr : p₀.toMeasure.real {x} = 0 := by
            simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hpx]
          rw [hpr, zero_mul, zero_mul]
        · have hmx : m x ≠ 0 := by
            intro h0
            have hle := hle_two x
            rw [h0, mul_zero] at hle
            exact hpx (le_antisymm hle bot_le)
          have hmmeas : m.toMeasure {x} ≠ 0 := by
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
            exact hmx
          have hllr : llr p₀.toMeasure m.toMeasure x =
              Real.log (p₀.toMeasure.real {x} / m.toMeasure.real {x}) := by
            simp only [llr]
            rw [Measure.rnDeriv_eq_measure_singleton_div hmmeas (measure_ne_top _ _),
              ENNReal.toReal_div]
            rfl
          rw [hllr]
          have hpr_pos : 0 < p₀.toMeasure.real {x} := by
            rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
            exact ENNReal.toReal_pos hpx (PMF.apply_ne_top p₀ x)
          have hmr_pos : 0 < m.toMeasure.real {x} := by
            rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
            exact ENNReal.toReal_pos hmx (PMF.apply_ne_top m x)
          have hratio : p₀.toMeasure.real {x} / m.toMeasure.real {x} ≤ 2 := by
            rw [div_le_iff₀ hmr_pos]
            rw [Measure.real, Measure.real,
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
            have h2m : (p₀ x).toReal ≤ (2 * m x).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top m x))
                (hle_two x)
            simpa [ENNReal.toReal_mul] using h2m
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpr_pos)
          exact Real.log_le_log (div_pos hpr_pos hmr_pos) hratio
    _ = (∑ x : α, p₀.toMeasure.real {x}) * Real.log 2 := (Finset.sum_mul _ _ _).symm
    _ = Real.log 2 := by
        have hsum1 : ∑ x : α, p₀.toMeasure.real {x} = 1 := by
          have hcongr : ∑ x : α, p₀.toMeasure.real {x} = ∑ x : α, (p₀ x).toReal := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
          rw [hcongr, ← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p₀ x), pmf_sum_eq_one p₀,
            ENNReal.toReal_one]
        rw [hsum1, one_mul]

/-- Base-2 Jensen–Shannon divergence is bounded above by `1` bit (`0 ≤ D_{JS}(P₀, P₁) ≤ 1`) for
all probability distributions on a finite space (Eq. (10)). -/
public theorem jsDivBits_le_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p₀ p₁ : PMF α) :
    jsDivBits p₀ p₁ ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne0 : ENNReal.ofReal (Real.log 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hnetop : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h0 : klDivBits p₀ (midpointPMF p₀ p₁) ≤ 1 := by
    rw [klDivBits, ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop), one_mul]
    exact klDiv_le_log_two_midpoint p₀ p₁
  have h1 : klDivBits p₁ (midpointPMF p₀ p₁) ≤ 1 := by
    rw [midpointPMF_comm, klDivBits, ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop),
      one_mul]
    exact klDiv_le_log_two_midpoint p₁ p₀
  rw [jsDivBits]
  calc (klDivBits p₀ (midpointPMF p₀ p₁) + klDivBits p₁ (midpointPMF p₀ p₁)) / 2
      ≤ (1 + 1) / 2 := ENNReal.div_le_div_right (add_le_add h0 h1) 2
    _ = 1 := by
        rw [one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]

/-- Base-2 Jensen–Shannon divergence is always finite (`D_{JS}(P₀, P₁) ≠ ∞`), even when `P₀` and
`P₁` have disjoint supports. -/
public theorem jsDivBits_ne_top {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p₀ p₁ : PMF α) :
    jsDivBits p₀ p₁ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (jsDivBits_le_one p₀ p₁)

/-! ### Section 4.4: Mean Absolute Difference per Byte (Eq. (9), `main.tex:237–241`) -/

/-- Experimental mean absolute difference per byte `d̄_{byte}^e` across `N` experiments and `g`
bytes (Eq. (9), `main.tex:239`). -/
public noncomputable def meanAbsByteDiff {N g : ℕ} (e₀ e₁ : Fin N → Fin g → Fin 256) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin g, (1 / (g : ℝ)) *
    |((e₀ i j).val : ℝ) - ((e₁ i j).val : ℝ)|

private theorem two_mul_sum_sub_fin (k : ℕ) :
    2 * ∑ u : Fin k, (k - u.val) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    linarith

private theorem sum_abs_sub_fin_eq (K : ℕ) :
    3 * (∑ u : Fin K, ∑ v : Fin K, |(u.val : ℝ) - (v.val : ℝ)|) =
      (K : ℝ) * ((K : ℝ) ^ 2 - 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit :
        (∑ u : Fin (k + 1), ∑ v : Fin (k + 1), |(u.val : ℝ) - (v.val : ℝ)|) =
        (∑ u : Fin k, ∑ v : Fin k, |(u.val : ℝ) - (v.val : ℝ)|) +
          2 * ∑ u : Fin k, ((k : ℝ) - (u.val : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      have hinner (u : Fin k) :
          (∑ v : Fin (k + 1), |((u.castSucc).val : ℝ) - (v.val : ℝ)|) =
          (∑ v : Fin k, |(u.val : ℝ) - (v.val : ℝ)|) + ((k : ℝ) - (u.val : ℝ)) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        congr 1
        have hlt : (u.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt u.isLt
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt)]
      have hlast :
          (∑ v : Fin (k + 1), |((Fin.last k).val : ℝ) - (v.val : ℝ)|) =
          ∑ v : Fin k, ((k : ℝ) - (v.val : ℝ)) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc, sub_self, abs_zero, add_zero]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hlt : (v.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt v.isLt
        exact abs_of_nonneg (sub_nonneg.mpr hlt)
      simp_rw [hinner, Finset.sum_add_distrib, hlast]
      ring
    have hlin : 2 * ∑ u : Fin k, ((k : ℝ) - (u.val : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) := by
      have hcast : (2 : ℝ) * ∑ u : Fin k, ((k - u.val : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast two_mul_sum_sub_fin k
      have hsub : ∀ u : Fin k, ((k - u.val : ℕ) : ℝ) = (k : ℝ) - (u.val : ℝ) := fun u ↦
        Nat.cast_sub (le_of_lt u.isLt)
      simp_rw [hsub] at hcast
      push_cast at hcast
      exact hcast
    rw [hsplit, hlin]
    push_cast
    nlinarith [ih]

/-- **Exact theoretical expected absolute difference on `Fin K`**: for independent uniform draws
`U, V ~ uniformOfFintype (Fin K)` (`[NeZero K]`), `E[|U - V|] = (K² - 1) / (3K)`. -/
public theorem expected_abs_diff_uniform_fin (K : ℕ) [NeZero K] :
    ∑ u : Fin K, ∑ v : Fin K,
        (Cslib.Probability.PMF.uniformOfFintype (Fin K) u).toReal *
        (Cslib.Probability.PMF.uniformOfFintype (Fin K) v).toReal *
        |(u.val : ℝ) - (v.val : ℝ)| =
      ((K : ℝ) ^ 2 - 1) / (3 * (K : ℝ)) := by
  have hU (a : Fin K) : (Cslib.Probability.PMF.uniformOfFintype (Fin K) a).toReal = (K : ℝ)⁻¹ := by
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  simp_rw [hU, mul_assoc, ← Finset.mul_sum]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hsum := sum_abs_sub_fin_eq K
  have hsum' : (∑ u : Fin K, ∑ v : Fin K, |(u.val : ℝ) - (v.val : ℝ)|) =
      (K : ℝ) * ((K : ℝ) ^ 2 - 1) / 3 := by linarith
  rw [hsum']
  field_simp

/-- **Section 4.4 (`main.tex:241`)**: for independent uniform bytes (`K = 256`), the exact
theoretical expected absolute difference is `21845 / 256 = 85.33203125`, matching the paper's
reported value `d̄_{byte}^t = 85.33` to two decimal places. -/
public theorem expected_abs_diff_uniform_byte :
    (∑ u : Fin 256, ∑ v : Fin 256,
        (Cslib.Probability.PMF.uniformOfFintype (Fin 256) u).toReal *
        (Cslib.Probability.PMF.uniformOfFintype (Fin 256) v).toReal *
        |(u.val : ℝ) - (v.val : ℝ)|) = 21845 / 256 ∧
    |(21845 : ℝ) / 256 - 85.33| < 0.005 := by
  constructor
  · rw [expected_abs_diff_uniform_fin 256]
    norm_num
  · norm_num

/-! ### End-to-End Concrete Witnesses on `QHFM-P-296` -/

/-- **KL asymmetry witness (`main.tex:235`)**: on the 296-bit byte-hit space (`g = 37`), any
empirical distribution `P^e` that puts zero mass on `ω = 4` (e.g. `PMF.pure 0`) has finite
forward divergence `D_{KL}(P^e ‖ P^t) ≠ ∞` and infinite reverse divergence
`D_{KL}(P^t ‖ P^e) = ∞`. -/
public theorem hitBinomial_klDiv_asymmetry_296 (pE : PMF (Fin 38)) (h0 : pE ⟨4, by decide⟩ = 0) :
    klDivBits pE (hitBinomialPMF 37) ≠ ⊤ ∧ klDivBits (hitBinomialPMF 37) pE = ⊤ :=
  ⟨klDivBits_ne_top_of_pos pE (hitBinomialPMF 37) (hitBinomialPMF_ne_zero 37),
   klDivBits_eq_top_of_zero_right (hitBinomialPMF 37) pE ⟨4, by decide⟩
     (hitBinomialPMF_ne_zero 37 ⟨4, by decide⟩) h0⟩

/-- **End-to-end JS divergence witness on `QHFM-P-296` (`main.tex:114, 278`)**: the output
position distributions of `QHFM-P-296` on single-bit messages `[false]` and `[true]` have
strictly positive and bounded Jensen–Shannon divergence `0 < D_{JS}(P₀, P₁) ≤ 1`. -/
public theorem qhfmP296_oneStep_jsDiv_pos_le_one :
    0 < jsDivBits
        (posPMF qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁ qhfmP296Params.α [false])
        (posPMF qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁ qhfmP296Params.α [true]) ∧
    jsDivBits
        (posPMF qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁ qhfmP296Params.α [false])
        (posPMF qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁ qhfmP296Params.α [true])
      ≤ 1 := by
  set p₀ := posPMF qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁ qhfmP296Params.α [false]
  set p₁ := posPMF qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁ qhfmP296Params.α [true]
  refine ⟨?_, jsDivBits_le_one p₀ p₁⟩
  rw [pos_iff_ne_zero, ne_eq, jsDivBits_eq_zero_iff]
  intro heq
  have h1 := congrArg (fun p : PMF (ZMod qhfmP296Params.n) ↦ (p 1).toReal) heq
  dsimp only [p₀, p₁] at h1
  rw [posPMF_apply, posPMF_apply, ENNReal.toReal_ofReal (posProb_nonneg _ _),
    ENNReal.toReal_ofReal (posProb_nonneg _ _)] at h1
  exact qhfmP296_oneStep_sensitivity h1

end Papers.arxiv_2308_05357
