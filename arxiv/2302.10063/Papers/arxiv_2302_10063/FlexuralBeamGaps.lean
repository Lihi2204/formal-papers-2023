/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2302_10063.FlexuralBeam

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Low-Frequency Super Band Gaps and Erratum 6 in Flexural Beams

Formalization of the second half of Section 4.3 (`\label{lem:sigminus}`,
`\eqref{eq:diaggrowth}`, `L774–879`) of Bryn Davies and Lorenzo Morini, *Super band gaps and
periodic approximants of generalised Fibonacci tilings* (`arXiv:2302.10063v1`,
`main.tex`), under standard Lean axioms: Taylor bounds,
non-asymptotic and asymptotic low-frequency expansions of `beamElement`, checkerboard parity of
generalised Fibonacci beam transfer matrices, the repaired low-frequency super band gap theorem,
Erratum 6 counterexample, and the Figure 4 witness.

## Main declarations

* `Papers.arxiv_2302_10063.FlexuralBeam.abs_sin_sub_taylor_le`,
  `Papers.arxiv_2302_10063.FlexuralBeam.abs_cos_sub_taylor_le`,
  `Papers.arxiv_2302_10063.FlexuralBeam.sinh_sub_taylor_bounds`,
  `Papers.arxiv_2302_10063.FlexuralBeam.cosh_sub_taylor_bounds`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_le_one_bounds`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqThreshold`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqThreshold_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqThreshold_pos`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamWaveNum_mul_lt_one`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_smallFreq_isBigO_sq`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_smallFreq_isBigO`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_mem_isNegCheckerboard`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer_checkerboard_parity`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer_checkerboard_parity_of_lt`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beam_lowFreq_superBandGap`,
  `Papers.arxiv_2302_10063.FlexuralBeam.erratum_beam_diag_lt_two_pow`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beam_fig4_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10063v1`), Section 4.3
(`L774–879`):
* `\label{lem:sigminus}` (`L812–834`): `abs_sin_sub_taylor_le`, `abs_cos_sub_taylor_le`,
  `sinh_sub_taylor_bounds`, `cosh_sub_taylor_bounds`, `beamElement_le_one_bounds`,
  `beamFreqThreshold`, `beamWaveNum_mul_lt_one`, `beamElement_smallFreq_isBigO_sq`,
  `beamElement_smallFreq_isBigO`, `beamElement_mem_isNegCheckerboard`.
* `\label{lem:sigmaparity}` (`L837–847`): `beamTransfer_checkerboard_parity`,
  `beamTransfer_checkerboard_parity_of_lt`.
* Beam Theorem & Figure 4 (`L851–878`, `L774–800`): `beam_lowFreq_superBandGap`,
  `erratum_beam_diag_lt_two_pow`, `beam_fig4_witness`.

## Formalization Notes

* **Erratum 6 (`\eqref{eq:diaggrowth}`, `L856–859`, `main.tex`)**:
  The proof asserts `|(T_n)_{11}| \ge 2^{F_n}` and `|(T_n)_{22}| \ge 2^{F_n}` for small
  `\omega > 0`, citing `\label{lem:sigminus}` for `T_0 = T^B`, `T_1 = T^A` (`F_0 = F_1 = 1`).
  Actually `(T^X(\omega))_{00} = (T^X(\omega))_{11} = -2 + O(\omega^2) > -2` as `\omega \to 0^+`;
  for `0 < k_1 l_X \le 1`, `-2 < (T^X)_{00} < -3/2 < 0` so `|(T^X)_{00}| < 2 = 2^{F_0} = 2^{F_1}`
  (`beamElement_le_one_bounds`), and below every `\omega^* > 0` there exists `\omega \in (0,
  \omega^*)` refuting `\eqref{eq:diaggrowth}` at `n = 0, 1` (`erratum_beam_diag_lt_two_pow`).
  Replacing base `2` by `3 / 2` repairs the induction via
  `Matrix.pow_le_abs_diag_listProd_of_isNegCheckerboard`, proving
  `2 (3/2)^{F_n} \le |\mathrm{tr}(T_n)|` and `\omega \in \mathcal{S}_0`
  (`beam_lowFreq_superBandGap`).
* **Minor proof typos (`L821`, `L825`, `L846`)**: `L821` writes `\omega \to \infty` for
  `\omega \to 0`; `L825` writes `k_1 \csc(k_1 l_X) = 1/l_X - k_1^2 l_X / 6 + O(\omega^2)` where
  the sign is `+ k_1^2 l_X / 6`; `L846` writes `T_n \in \Sigma_-` for even `F_n` where `\Sigma_+`
  is meant (matching `L838`).
-/

@[expose] public section

namespace Papers.arxiv_2302_10063.FlexuralBeam

open PaperLib
open scoped Matrix MatrixGroups Topology

/-! ### 3. Taylor Bounds, `lem:sigminus`, and `lem:sigmaparity` -/

section SmallFreqAndParity

private lemma antitone_pow_div_factorial {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {g : ℕ → ℕ}
    (hg : Monotone g) : Antitone (fun i : ℕ ↦ θ ^ g i / (Nat.factorial (g i) : ℝ)) :=
  fun _ _ hij ↦ div_le_div₀ (pow_nonneg h0 _) (pow_le_pow_of_le_one h0 h1 (hg hij))
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr (Nat.factorial_le (hg hij)))

private lemma ten_pow_mul_factorial_le (m₀ : ℕ) (hm₀ : 8 ≤ m₀) (k : ℕ) :
    10 ^ k * Nat.factorial m₀ ≤ Nat.factorial (2 * k + m₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + m₀ = (2 * k + m₀ + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    have h90 : 10 ≤ (2 * k + m₀ + 1 + 1) * (2 * k + m₀ + 1) := by nlinarith
    calc 10 ^ (k + 1) * Nat.factorial m₀ = 10 * (10 ^ k * Nat.factorial m₀) := by ring
      _ ≤ 10 * Nat.factorial (2 * k + m₀) := Nat.mul_le_mul_left 10 ih
      _ ≤ (2 * k + m₀ + 1 + 1) * (2 * k + m₀ + 1) * Nat.factorial (2 * k + m₀) :=
          Nat.mul_le_mul_right _ h90
      _ = (2 * k + m₀ + 1 + 1) * ((2 * k + m₀ + 1) * Nat.factorial (2 * k + m₀)) := by ring

private lemma taylor_pos_tail_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {S : ℝ}
    {m₀ r : ℕ} (hm₀ : 8 ≤ m₀)
    (hf : HasSum (fun i ↦ θ ^ (2 * i + r) / (Nat.factorial (2 * i + r) : ℝ)) S)
    (hm₀_eq : 2 * 4 + r = m₀) :
    0 ≤ S - ∑ i ∈ Finset.range 4, θ ^ (2 * i + r) / (Nat.factorial (2 * i + r) : ℝ) ∧
      S - ∑ i ∈ Finset.range 4, θ ^ (2 * i + r) / (Nat.factorial (2 * i + r) : ℝ) ≤
        (θ ^ m₀ / (Nat.factorial m₀ : ℝ)) * (10 / 9) := by
  let f : ℕ → ℝ := fun i ↦ θ ^ (2 * i + r) / (Nat.factorial (2 * i + r) : ℝ)
  have htail : HasSum (fun k ↦ f (k + 4)) (S - ∑ i ∈ Finset.range 4, f i) :=
    (hasSum_nat_add_iff (f := f) 4).mpr (by simpa only [sub_add_cancel] using hf)
  have hle : ∀ k, f (k + 4) ≤ (θ ^ m₀ / (Nat.factorial m₀ : ℝ)) * (1 / 10 : ℝ) ^ k := fun k ↦ by
    have hexp : 2 * (k + 4) + r = 2 * k + m₀ := by omega
    have hpow := pow_le_pow_of_le_one h0 h1 (by omega : m₀ ≤ 2 * (k + 4) + r)
    have hfac : (10 : ℝ) ^ k * (Nat.factorial m₀ : ℝ) ≤
        (Nat.factorial (2 * (k + 4) + r) : ℝ) := by
      have hnat := ten_pow_mul_factorial_le m₀ hm₀ k; rw [← hexp] at hnat; exact_mod_cast hnat
    calc θ ^ (2 * (k + 4) + r) / (Nat.factorial (2 * (k + 4) + r) : ℝ)
        ≤ θ ^ m₀ / ((10 : ℝ) ^ k * (Nat.factorial m₀ : ℝ)) :=
          div_le_div₀ (pow_nonneg h0 _) hpow (by positivity) hfac
      _ = (θ ^ m₀ / (Nat.factorial m₀ : ℝ)) * (1 / 10 : ℝ) ^ k := by rw [one_div, inv_pow]; ring
  have hgeom : HasSum (fun k ↦ (θ ^ m₀ / (Nat.factorial m₀ : ℝ)) * (1 / 10 : ℝ) ^ k)
      ((θ ^ m₀ / (Nat.factorial m₀ : ℝ)) * (10 / 9)) := by
    convert (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 10 : ℝ) < 1)).mul_left
      (θ ^ m₀ / (Nat.factorial m₀ : ℝ)) using 2; norm_num
  exact ⟨htail.nonneg fun k ↦ div_nonneg (pow_nonneg h0 _) (Nat.cast_nonneg _),
    hasSum_le hle htail hgeom⟩

/-- Degree-7 Taylor remainder bound for `Real.sin` on `[0, 1]`. -/
theorem abs_sin_sub_taylor_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |Real.sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040)| ≤ θ ^ 9 / 362880 := by
  let f : ℕ → ℝ := fun i ↦ θ ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)
  have hfa : Antitone f :=
    antitone_pow_div_factorial h0 h1 (g := fun i ↦ 2 * i + 1) (fun _ _ h ↦ by dsimp only; omega)
  have htsum : Real.sin θ = ∑' i : ℕ, (-1) ^ i * f i := by
    rw [Real.sin_eq_tsum]; exact tsum_congr fun i ↦ by simp [f, mul_div_assoc]
  have hsum4 : ∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * f i =
      θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, f]
    norm_num [Nat.factorial]; ring
  simpa only [← htsum, hsum4, show f 4 = θ ^ 9 / 362880 by norm_num [f, Nat.factorial]] using
    alternating_series_error_bound f hfa (Real.hasSum_sinh θ).summable 4

/-- Degree-6 Taylor remainder bound for `Real.cos` on `[0, 1]`. -/
theorem abs_cos_sub_taylor_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)| ≤ θ ^ 8 / 40320 := by
  let f : ℕ → ℝ := fun i ↦ θ ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)
  have hfa : Antitone f :=
    antitone_pow_div_factorial h0 h1 (g := fun i ↦ 2 * i) (fun _ _ h ↦ by dsimp only; omega)
  have htsum : Real.cos θ = ∑' i : ℕ, (-1) ^ i * f i := by
    rw [Real.cos_eq_tsum]; exact tsum_congr fun i ↦ by simp [f, mul_div_assoc]
  have hsum4 : ∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * f i =
      1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, f]
    norm_num [Nat.factorial]; ring
  simpa only [← htsum, hsum4, show f 4 = θ ^ 8 / 40320 by norm_num [f, Nat.factorial]] using
    alternating_series_error_bound f hfa (Real.hasSum_cosh θ).summable 4

/-- Degree-7 Taylor remainder bounds for `Real.sinh` on `[0, 1]`. -/
theorem sinh_sub_taylor_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ Real.sinh θ - (θ + θ ^ 3 / 6 + θ ^ 5 / 120 + θ ^ 7 / 5040) ∧
      Real.sinh θ - (θ + θ ^ 3 / 6 + θ ^ 5 / 120 + θ ^ 7 / 5040) ≤ θ ^ 9 / 300000 := by
  have hb := taylor_pos_tail_bounds h0 h1 (m₀ := 9) (r := 1) (by norm_num) (Real.hasSum_sinh θ) rfl
  have hsum4 : ∑ i ∈ Finset.range 4, θ ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ) =
      θ + θ ^ 3 / 6 + θ ^ 5 / 120 + θ ^ 7 / 5040 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
  rw [hsum4] at hb; refine ⟨hb.1, hb.2.trans ?_⟩
  rw [show (Nat.factorial 9 : ℝ) = 362880 by norm_num]; linarith [pow_nonneg h0 9]

/-- Degree-6 Taylor remainder bounds for `Real.cosh` on `[0, 1]`. -/
theorem cosh_sub_taylor_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ Real.cosh θ - (1 + θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 6 / 720) ∧
      Real.cosh θ - (1 + θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 6 / 720) ≤ θ ^ 8 / 30000 := by
  have hb := taylor_pos_tail_bounds h0 h1 (m₀ := 8) (r := 0) (by norm_num)
    (by simpa using Real.hasSum_cosh θ) rfl
  have hsum4 : ∑ i ∈ Finset.range 4, θ ^ (2 * i + 0) / (Nat.factorial (2 * i + 0) : ℝ) =
      1 + θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 6 / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
  rw [hsum4] at hb; refine ⟨hb.1, hb.2.trans ?_⟩
  rw [show (Nat.factorial 8 : ℝ) = 40320 by norm_num]; linarith [pow_nonneg h0 8]

private noncomputable abbrev taylorSin (θ : ℝ) : ℝ := θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040
private noncomputable abbrev taylorCos (θ : ℝ) : ℝ := 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720
private noncomputable abbrev taylorSinh (θ : ℝ) : ℝ := θ + θ ^ 3 / 6 + θ ^ 5 / 120 + θ ^ 7 / 5040
private noncomputable abbrev taylorCosh (θ : ℝ) : ℝ := 1 + θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 6 / 720

private lemma abs_mul_sub_mul_le {a a₀ b b₀ ea eb A B : ℝ}
    (ha : |a - a₀| ≤ ea) (hb : |b - b₀| ≤ eb) (ha₀ : |a₀| ≤ A) (hbb : |b| ≤ B) :
    |a * b - a₀ * b₀| ≤ ea * B + A * eb := by
  rw [show a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul ha hbb (abs_nonneg _) ((abs_nonneg _).trans ha)
  · rw [abs_mul]; exact mul_le_mul ha₀ hb (abs_nonneg _) ((abs_nonneg _).trans ha₀)

private lemma sinh_abs_le_of_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : |Real.sinh θ| ≤ 6 / 5 * θ := by
  have hsh := sinh_sub_taylor_bounds h0 h1
  have hnonneg : 0 ≤ Real.sinh θ := by
    linarith [hsh.1, pow_nonneg h0 3, pow_nonneg h0 5, pow_nonneg h0 7]
  have h3 := pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 3)
  have h5 := pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 5)
  have h7 := pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 7)
  have h9 := pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 9)
  rw [abs_of_nonneg hnonneg]; simp only [pow_one] at h3 h5 h7 h9; linarith [hsh.2]

private lemma taylorCos_abs_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : |taylorCos θ| ≤ 1 := by
  have h24 := pow_le_pow_of_le_one h0 h1 (by norm_num : 2 ≤ 4)
  have h46 := pow_le_pow_of_le_one h0 h1 (by norm_num : 4 ≤ 6)
  have h2 : θ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  dsimp only [taylorCos]; rw [abs_le]; constructor <;> linarith [sq_nonneg θ, pow_nonneg h0 6]

private lemma taylorCosh_abs_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : |taylorCosh θ| ≤ 2 := by
  have h2 : θ ^ 2 ≤ 1 := pow_le_one₀ h0 h1; have h4 : θ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have h6 : θ ^ 6 ≤ 1 := pow_le_one₀ h0 h1
  dsimp only [taylorCosh]; rw [abs_le]
  constructor <;> linarith [sq_nonneg θ, pow_nonneg h0 4, pow_nonneg h0 6]

private lemma sinh_sub_sin_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ ^ 3 / 4 ≤ Real.sinh θ - Real.sin θ ∧ Real.sinh θ - Real.sin θ ≤ θ ^ 3 / 2 := by
  have hs := abs_le.mp (abs_sin_sub_taylor_le h0 h1); have hsh := sinh_sub_taylor_bounds h0 h1
  have h7 := pow_le_pow_of_le_one h0 h1 (by norm_num : 3 ≤ 7)
  have h9 := pow_le_pow_of_le_one h0 h1 (by norm_num : 3 ≤ 9)
  constructor <;> linarith [hs.1, hs.2, hsh.1, hsh.2, pow_nonneg h0 7]

private lemma beam_diag_num_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ ^ 7 / 300 ≤ (2 + Real.cos θ) * Real.sinh θ - (2 + Real.cosh θ) * Real.sin θ ∧
      (2 + Real.cos θ) * Real.sinh θ - (2 + Real.cosh θ) * Real.sin θ ≤ θ ^ 7 / 200 := by
  have hes := abs_sin_sub_taylor_le h0 h1; have hec := abs_cos_sub_taylor_le h0 h1
  have hesh := sinh_sub_taylor_bounds h0 h1; have hech := cosh_sub_taylor_bounds h0 h1
  have h2c : |(2 + Real.cos θ) - (2 + taylorCos θ)| ≤ θ ^ 8 / 40320 := by
    simpa only [add_sub_add_left_eq_sub] using hec
  have h2sh : |Real.sinh θ - taylorSinh θ| ≤ θ ^ 9 / 300000 := by
    rw [abs_of_nonneg hesh.1]; exact hesh.2
  have h2ch : |(2 + Real.cosh θ) - (2 + taylorCosh θ)| ≤ θ ^ 8 / 30000 := by
    simpa only [add_sub_add_left_eq_sub] using
      (by rw [abs_of_nonneg hech.1]; exact hech.2 : |Real.cosh θ - taylorCosh θ| ≤ θ ^ 8 / 30000)
  have hpc : |2 + taylorCos θ| ≤ 3 :=
    (abs_add_le 2 _).trans (by linarith [taylorCos_abs_le h0 h1, show |(2 : ℝ)| = 2 by norm_num])
  have hpch : |2 + taylorCosh θ| ≤ 4 :=
    (abs_add_le 2 _).trans (by linarith [taylorCosh_abs_le h0 h1, show |(2 : ℝ)| = 2 by norm_num])
  have hm1 := abs_mul_sub_mul_le h2c h2sh hpc (sinh_abs_le_of_Icc h0 h1)
  have hm2 := abs_mul_sub_mul_le h2ch hes hpch
    (by simpa [abs_of_nonneg h0] using Real.abs_sin_le_abs (x := θ))
  have hpoly : (2 + taylorCos θ) * taylorSinh θ - (2 + taylorCosh θ) * taylorSin θ =
      θ ^ 7 / 252 - θ ^ 11 / 151200 := by ring
  have herr_abs : |((2 + Real.cos θ) * Real.sinh θ - (2 + Real.cosh θ) * Real.sin θ) -
      (θ ^ 7 / 252 - θ ^ 11 / 151200)| ≤ θ ^ 9 / 9000 := by
    rw [← hpoly, show ((2 + Real.cos θ) * Real.sinh θ - (2 + Real.cosh θ) * Real.sin θ) -
        ((2 + taylorCos θ) * taylorSinh θ - (2 + taylorCosh θ) * taylorSin θ) =
      ((2 + Real.cos θ) * Real.sinh θ - (2 + taylorCos θ) * taylorSinh θ) -
        ((2 + Real.cosh θ) * Real.sin θ - (2 + taylorCosh θ) * taylorSin θ) by ring]
    have hsub := (abs_sub _ _).trans (add_le_add hm1 hm2)
    have heq : (θ ^ 8 / 40320) * (6 / 5 * θ) = θ ^ 9 * (6 / 201600) := by ring
    linarith [hsub, heq, pow_nonneg h0 9]
  have herr := abs_le.mp herr_abs
  have h9 := pow_le_pow_of_le_one h0 h1 (by norm_num : 7 ≤ 9)
  have h11 := pow_le_pow_of_le_one h0 h1 (by norm_num : 7 ≤ 11)
  constructor <;> linarith [herr.1, herr.2, pow_nonneg h0 9, pow_nonneg h0 11]

private lemma beam_offdiag01_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ ^ 4 / 7 ≤ 1 - Real.cos θ * Real.cosh θ ∧
      |2 * (1 - Real.cos θ * Real.cosh θ) - θ * (Real.sinh θ - Real.sin θ)| ≤ θ ^ 8 / 500 := by
  have hes := abs_sin_sub_taylor_le h0 h1; have hec := abs_cos_sub_taylor_le h0 h1
  have hesh := sinh_sub_taylor_bounds h0 h1; have hech := cosh_sub_taylor_bounds h0 h1
  have hch_bnd : |Real.cosh θ| ≤ 8 / 5 := by
    have h2 : θ ^ 2 ≤ 1 := pow_le_one₀ h0 h1; have h4 : θ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
    have h6 : θ ^ 6 ≤ 1 := pow_le_one₀ h0 h1; have h8 : θ ^ 8 ≤ 1 := pow_le_one₀ h0 h1
    rw [abs_of_nonneg (Real.cosh_pos θ).le]; linarith [hech.2]
  have hch_err : |Real.cosh θ - taylorCosh θ| ≤ θ ^ 8 / 30000 := by
    rw [abs_of_nonneg hech.1]; exact hech.2
  have hcc_err : |Real.cos θ * Real.cosh θ - taylorCos θ * taylorCosh θ| ≤ θ ^ 8 / 10000 := by
    linarith [abs_mul_sub_mul_le hec hch_err (taylorCos_abs_le h0 h1) hch_bnd, pow_nonneg h0 8]
  have hpoly_cc : 1 - taylorCos θ * taylorCosh θ = θ ^ 4 / 6 - θ ^ 8 / 2880 + θ ^ 12 / 518400 := by
    ring
  have hcc_bnd := abs_le.mp hcc_err; have h8 := pow_le_pow_of_le_one h0 h1 (by norm_num : 4 ≤ 8)
  have hpoly_01 : 2 * (1 - taylorCos θ * taylorCosh θ) - θ * (taylorSinh θ - taylorSin θ) =
      -(11 / 10080) * θ ^ 8 + θ ^ 12 / 259200 := by ring
  have hss_err : |θ * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ))| ≤
      θ * (θ ^ 9 / 300000 + θ ^ 9 / 362880) := by
    rw [abs_mul, abs_of_nonneg h0]; refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) h0
    rw [abs_of_nonneg hesh.1]; exact add_le_add hesh.2 hes
  have h10 := pow_le_pow_of_le_one h0 h1 (by norm_num : 8 ≤ 10)
  have h12 := pow_le_pow_of_le_one h0 h1 (by norm_num : 8 ≤ 12)
  refine ⟨by linarith [hpoly_cc, hcc_bnd.2, pow_nonneg h0 12, pow_nonneg h0 8], ?_⟩
  rw [show 2 * (1 - Real.cos θ * Real.cosh θ) - θ * (Real.sinh θ - Real.sin θ) =
      (-2 * (Real.cos θ * Real.cosh θ - taylorCos θ * taylorCosh θ) -
        θ * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ))) +
        (-(11 / 10080) * θ ^ 8 + θ ^ 12 / 259200) by rw [← hpoly_01]; ring]
  have htri := abs_add_le (-2 * (Real.cos θ * Real.cosh θ - taylorCos θ * taylorCosh θ) -
      θ * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ)))
    (-(11 / 10080) * θ ^ 8 + θ ^ 12 / 259200)
  have hsub := abs_sub (-2 * (Real.cos θ * Real.cosh θ - taylorCos θ * taylorCosh θ))
    (θ * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ)))
  have hp1 : |-2 * (Real.cos θ * Real.cosh θ - taylorCos θ * taylorCosh θ)| ≤
      2 * (θ ^ 8 / 10000) := by rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]; linarith
  have hp2 : |-(11 / 10080) * θ ^ 8 + θ ^ 12 / 259200| ≤
      11 / 10080 * θ ^ 8 + θ ^ 12 / 259200 :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg (pow_nonneg h0 8)]; norm_num)
      (by rw [abs_of_nonneg (div_nonneg (pow_nonneg h0 12) (by norm_num))]))
  have h10_eq : θ * (θ ^ 9 / 300000 + θ ^ 9 / 362880) =
      θ ^ 10 * (1 / 300000 + 1 / 362880) := by ring
  linarith [pow_nonneg h0 8, pow_nonneg h0 12]

private lemma beam_offdiag10_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |θ * (Real.sin θ * Real.sinh θ) - 3 * (Real.sinh θ - Real.sin θ)| ≤ θ ^ 7 / 50 := by
  have hes := abs_sin_sub_taylor_le h0 h1; have hesh := sinh_sub_taylor_bounds h0 h1
  have hsh_err : |Real.sinh θ - taylorSinh θ| ≤ θ ^ 9 / 300000 := by
    rw [abs_of_nonneg hesh.1]; exact hesh.2
  have hps_abs : |taylorSin θ| ≤ θ := by
    have h3 := pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 3)
    have h5 := pow_le_pow_of_le_one h0 h1 (by norm_num : 3 ≤ 5)
    have h7 := pow_le_pow_of_le_one h0 h1 (by norm_num : 5 ≤ 7)
    dsimp only [taylorSin]; simp only [pow_one] at h3; rw [abs_le]
    constructor <;> linarith [pow_nonneg h0 7]
  have hss_err := abs_mul_sub_mul_le hes hsh_err hps_abs (sinh_abs_le_of_Icc h0 h1)
  have hpoly : θ * (taylorSin θ * taylorSinh θ) - 3 * (taylorSinh θ - taylorSin θ) =
      -(31 / 2520) * θ ^ 7 + θ ^ 11 / 302400 - θ ^ 15 / 25401600 := by ring
  have h9 := pow_le_pow_of_le_one h0 h1 (by norm_num : 7 ≤ 9)
  have h11 := pow_le_pow_of_le_one h0 h1 (by norm_num : 7 ≤ 11)
  have h15 := pow_le_pow_of_le_one h0 h1 (by norm_num : 7 ≤ 15)
  have hpoly_bnd : |-(31 / 2520) * θ ^ 7 + θ ^ 11 / 302400 - θ ^ 15 / 25401600| ≤
      31 / 2520 * θ ^ 7 + θ ^ 11 / 302400 + θ ^ 15 / 25401600 :=
    calc |-(31 / 2520) * θ ^ 7 + θ ^ 11 / 302400 - θ ^ 15 / 25401600|
        ≤ |-(31 / 2520) * θ ^ 7 + θ ^ 11 / 302400| + |θ ^ 15 / 25401600| := abs_sub _ _
      _ ≤ (|-(31 / 2520) * θ ^ 7| + |θ ^ 11 / 302400|) + |θ ^ 15 / 25401600| := by
          gcongr; exact abs_add_le _ _
      _ = 31 / 2520 * θ ^ 7 + θ ^ 11 / 302400 + θ ^ 15 / 25401600 := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg (pow_nonneg h0 7),
            abs_of_nonneg (div_nonneg (pow_nonneg h0 11) (by norm_num)),
            abs_of_nonneg (div_nonneg (pow_nonneg h0 15) (by norm_num))]
  have hpart1 :
      |θ * (Real.sin θ * Real.sinh θ - taylorSin θ * taylorSinh θ) -
          3 * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ))| ≤
        θ * |Real.sin θ * Real.sinh θ - taylorSin θ * taylorSinh θ| +
          3 * (|Real.sinh θ - taylorSinh θ| + |Real.sin θ - taylorSin θ|) := by
    have h1 := abs_sub (θ * (Real.sin θ * Real.sinh θ - taylorSin θ * taylorSinh θ))
      (3 * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ)))
    have h2 := abs_sub (Real.sinh θ - taylorSinh θ) (Real.sin θ - taylorSin θ)
    rw [abs_mul, abs_of_nonneg h0, abs_mul, show |(3 : ℝ)| = 3 by norm_num] at h1; linarith
  have hm1 := mul_le_mul_of_nonneg_left hss_err h0
  have heq11 : θ * ((θ ^ 9 / 362880) * (6 / 5 * θ) + θ * (θ ^ 9 / 300000)) =
      θ ^ 11 * (6 / 1814400 + 1 / 300000) := by ring
  rw [show θ * (Real.sin θ * Real.sinh θ) - 3 * (Real.sinh θ - Real.sin θ) =
      (θ * (Real.sin θ * Real.sinh θ - taylorSin θ * taylorSinh θ) -
        3 * ((Real.sinh θ - taylorSinh θ) - (Real.sin θ - taylorSin θ))) +
        (-(31 / 2520) * θ ^ 7 + θ ^ 11 / 302400 - θ ^ 15 / 25401600) by rw [← hpoly]; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg hesh.1] at hpart1
  linarith [hpart1, hm1, heq11, hpoly_bnd, hesh.2, hes,
    pow_nonneg h0 7, pow_nonneg h0 11, pow_nonneg h0 15]

private lemma abs_div_le_of_le {N d C lb : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hlb : lb ≤ d)
    (hN : |N| ≤ C * lb) : |N / d| ≤ C := by
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; exact hN.trans (mul_le_mul_of_nonneg_left hlb hC)

/-- Explicit non-asymptotic bounds and `IsNegCheckerboard` membership for `beamElement` on
`0 < k₁ * l ≤ 1`, including `-2 < (T) 0 0 < -(3 / 2)` (hence `3 / 2 < |(T) 0 0| < 2`). -/
theorem beamElement_le_one_bounds {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l ≤ 1) :
    let hψ : 0 < beamPsiAB k₁ l :=
      beamPsiAB_pos hk₁ hl (hkl.trans_lt (by linarith [Real.two_le_pi]))
    let T : Matrix (Fin 2) (Fin 2) ℝ := (beamElement k₁ l hψ.ne' : Matrix (Fin 2) (Fin 2) ℝ)
    let θ : ℝ := k₁ * l
    T.IsNegCheckerboard ∧
      -2 < T 0 0 ∧ T 0 0 < -(3 / 2) ∧ |T 0 0 + 2| ≤ θ ^ 4 / 50 ∧
      0 < T 0 1 ∧ |T 0 1 - l / 2| ≤ l * θ ^ 4 / 250 ∧
      0 < T 1 0 ∧ |T 1 0 - 6 / l| ≤ θ ^ 4 / l ∧
      3 / 2 ≤ |T 0 0| ∧ 3 / 2 ≤ |T 1 1| ∧ |T 0 0| < 2 ∧ |T 1 1| < 2 := by
  have hpi : k₁ * l < Real.pi := hkl.trans_lt (by linarith [Real.two_le_pi])
  have hθ := mul_pos hk₁ hl; have hψ := beamPsiAB_pos hk₁ hl hpi
  let T : Matrix (Fin 2) (Fin 2) ℝ := (beamElement k₁ l hψ.ne' : Matrix (Fin 2) (Fin 2) ℝ)
  have hT00 := beamElement_zero_zero_eq hk₁ hl hpi hψ.ne'
  have hT01 := beamElement_zero_one_eq hk₁ hl hpi hψ.ne'
  have hT10 := beamElement_one_zero_eq hk₁ hl hpi hψ.ne'
  have hT11_eq := beamElement_one_one_eq_zero_zero k₁ l hψ.ne'
  have hdiff_bnd := sinh_sub_sin_bounds hθ.le hkl
  have hdiff_pos : 0 < Real.sinh (k₁ * l) - Real.sin (k₁ * l) :=
    lt_of_lt_of_le (by positivity) hdiff_bnd.1
  have hnum_bnd := beam_diag_num_bounds hθ.le hkl
  have h00_add : T 0 0 + 2 = ((2 + Real.cos (k₁ * l)) * Real.sinh (k₁ * l) -
        (2 + Real.cosh (k₁ * l)) * Real.sin (k₁ * l)) /
      (Real.sinh (k₁ * l) - Real.sin (k₁ * l)) := by
    dsimp only [T]; rw [hT00]; field_simp [hdiff_pos.ne']; ring
  have h00_pos : 0 < T 0 0 + 2 := by
    rw [h00_add]; exact div_pos (lt_of_lt_of_le (by positivity) hnum_bnd.1) hdiff_pos
  have h00_err : |T 0 0 + 2| ≤ (k₁ * l) ^ 4 / 50 := by
    rw [h00_add]; refine abs_div_le_of_le hdiff_pos (by positivity) hdiff_bnd.1 ?_
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hnum_bnd.1)]
    linarith [hnum_bnd.2, show (k₁ * l) ^ 7 / 200 = (k₁ * l) ^ 4 / 50 * ((k₁ * l) ^ 3 / 4) by ring]
  have h00_le := (abs_le.mp h00_err).2; have hθ4 : (k₁ * l) ^ 4 ≤ 1 := pow_le_one₀ hθ.le hkl
  have h00_neg2 : -2 < T 0 0 := by linarith
  have h00_lt_32 : T 0 0 < -(3 / 2) := by linarith
  have h00_neg : T 0 0 < 0 := by linarith
  have h11_neg : T 1 1 < 0 := by linarith [hT11_eq]
  have h01_bnd := beam_offdiag01_bounds hθ.le hkl
  have h01_pos : 0 < T 0 1 := by
    dsimp only [T]; rw [hT01]
    exact div_pos (lt_of_lt_of_le (by positivity) h01_bnd.1) (mul_pos hk₁ hdiff_pos)
  have h01_err : |T 0 1 - l / 2| ≤ l * (k₁ * l) ^ 4 / 250 := by
    rw [show T 0 1 - l / 2 = l * (2 * (1 - Real.cos (k₁ * l) * Real.cosh (k₁ * l)) -
          (k₁ * l) * (Real.sinh (k₁ * l) - Real.sin (k₁ * l))) /
        (2 * (k₁ * l) * (Real.sinh (k₁ * l) - Real.sin (k₁ * l))) by
      dsimp only [T]; rw [hT01]; field_simp [hk₁.ne', hdiff_pos.ne']]
    refine abs_div_le_of_le (mul_pos (by positivity) hdiff_pos) (by positivity)
      (mul_le_mul_of_nonneg_left hdiff_bnd.1 (by positivity)) ?_
    rw [abs_mul, abs_of_pos hl]
    linarith [mul_le_mul_of_nonneg_left h01_bnd.2 hl.le, show l * ((k₁ * l) ^ 8 / 500) =
      (l * (k₁ * l) ^ 4 / 250) * (2 * (k₁ * l) * ((k₁ * l) ^ 3 / 4)) by ring]
  have h10_bnd := beam_offdiag10_bounds hθ.le hkl
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ hpi
  have hsinh_pos : 0 < Real.sinh (k₁ * l) := by
    linarith [(sinh_sub_taylor_bounds hθ.le hkl).1, pow_pos hθ 3, pow_pos hθ 5, pow_pos hθ 7]
  have h10_pos : 0 < T 1 0 := by dsimp only [T]; rw [hT10]; exact div_pos (by positivity) hdiff_pos
  have h10_err : |T 1 0 - 6 / l| ≤ (k₁ * l) ^ 4 / l := by
    rw [show T 1 0 - 6 / l = 2 * ((k₁ * l) * (Real.sin (k₁ * l) * Real.sinh (k₁ * l)) -
          3 * (Real.sinh (k₁ * l) - Real.sin (k₁ * l))) /
        (l * (Real.sinh (k₁ * l) - Real.sin (k₁ * l))) by
      dsimp only [T]; rw [hT10]; field_simp [hl.ne', hdiff_pos.ne']; ring]
    refine abs_div_le_of_le (mul_pos hl hdiff_pos) (by positivity)
      (mul_le_mul_of_nonneg_left hdiff_bnd.1 hl.le) ?_
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h1 : ((k₁ * l) ^ 4 / l) * (l * ((k₁ * l) ^ 3 / 4)) = (k₁ * l) ^ 7 / 4 := by
      field_simp [hl.ne']
    linarith [mul_le_mul_of_nonneg_left h10_bnd (by norm_num : (0 : ℝ) ≤ 2), pow_nonneg hθ.le 7]
  have hneg_chk : T.IsNegCheckerboard := by
    rw [Matrix.IsNegCheckerboard, Matrix.isNegCheckerboard_iff]
    exact ⟨(beamElement k₁ l hψ.ne').det_coe, h00_neg, h11_neg, h01_pos, h10_pos⟩
  have habs00 : |T 0 0| = -T 0 0 := abs_of_neg h00_neg
  have habs11 : |T 1 1| = -T 1 1 := abs_of_neg h11_neg
  refine ⟨hneg_chk, h00_neg2, h00_lt_32, h00_err, h01_pos, h01_err, h10_pos, h10_err,
    ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit low-frequency threshold `ω*(ρ, r, EI, l) = r² / (l² √P)` below which
`k₁(ω) * l < 1`. -/
noncomputable def beamFreqThreshold (ρ r EI l : ℝ) : ℝ :=
  r ^ 2 / (l ^ 2 * Real.sqrt (beamP ρ r EI))

/-- Definitional expansion of `beamFreqThreshold`. -/
theorem beamFreqThreshold_def (ρ r EI l : ℝ) :
    beamFreqThreshold ρ r EI l = r ^ 2 / (l ^ 2 * Real.sqrt (beamP ρ r EI)) := rfl

/-- Positivity of `beamFreqThreshold` for positive `ρ, r, EI, l`. -/
theorem beamFreqThreshold_pos {ρ r EI l : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI)
    (hl : 0 < l) : 0 < beamFreqThreshold ρ r EI l := by
  rw [beamFreqThreshold_def]; have hP := beamP_pos hρ hr hEI; positivity

/-- Below `beamFreqThreshold ρ r EI l`, the dimensionless phase satisfies `k₁(ω) * l < 1`. -/
theorem beamWaveNum_mul_lt_one {ρ r EI l ω : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI)
    (hl : 0 < l) (hω_lt : ω < beamFreqThreshold ρ r EI l) : beamWaveNum ρ r EI ω * l < 1 := by
  have hsP : 0 < Real.sqrt (beamP ρ r EI) := Real.sqrt_pos.mpr (beamP_pos hρ hr hEI)
  rw [beamFreqThreshold_def] at hω_lt
  have hmul : ω * Real.sqrt (beamP ρ r EI) < (r / l) ^ 2 := by
    have h1 := (lt_div_iff₀ (mul_pos (sq_pos_of_pos hl) hsP)).mp hω_lt
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hl)]; linarith
  have hsqrt := (Real.sqrt_lt' (div_pos hr hl)).mpr hmul
  rw [beamWaveNum_def, one_div]
  calc r⁻¹ * Real.sqrt (ω * Real.sqrt (beamP ρ r EI)) * l < r⁻¹ * (r / l) * l := by gcongr
    _ = 1 := by field_simp [hr.ne', hl.ne']

open scoped Matrix.Norms.Elementwise in
/-- **Quadratic small-frequency asymptotic**: as `ω → 0⁺`,
`beamFreqElement ρ r EI l ω - Matrix.of ![![-2, l / 2], ![6 / l, -2]] = O(ω²)`. -/
theorem beamElement_smallFreq_isBigO_sq {ρ r EI l : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hEI : 0 < EI) (hl : 0 < l) :
    (fun ω : ℝ ↦
        (beamFreqElement ρ r EI l ω : Matrix (Fin 2) (Fin 2) ℝ) -
          Matrix.of ![![-2, l / 2], ![6 / l, -2]]) =O[𝓝[>] 0]
      (fun ω : ℝ ↦ ω ^ 2) := by
  let K := (ρ * l ^ 4 / EI) * max (1 / 50) (max (l / 250) (1 / l))
  have hK : 0 ≤ K := by positivity
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Ioo_mem_nhdsGT (beamFreqThreshold_pos hρ hr hEI hl)] with ω hω
  have hk₁ := beamWaveNum_pos hρ hr hEI hω.1
  have hkl_lt := beamWaveNum_mul_lt_one hρ hr hEI hl hω.2
  have hkl_pi : beamWaveNum ρ r EI ω * l < Real.pi := hkl_lt.trans (by linarith [Real.two_le_pi])
  have hb := beamElement_le_one_bounds hk₁ hl hkl_lt.le
  have hθ4 : (beamWaveNum ρ r EI ω * l) ^ 4 = (ρ * l ^ 4 / EI) * ω ^ 2 := by
    have hpow := beamWaveNum_pow_four hρ.le hEI.le hr hω.1.le; rw [beamP_def] at hpow
    calc (beamWaveNum ρ r EI ω * l) ^ 4 = (beamWaveNum ρ r EI ω * r) ^ 4 * (l / r) ^ 4 := by
          field_simp [hr.ne']
      _ = (ρ * l ^ 4 / EI) * ω ^ 2 := by rw [hpow]; field_simp [hr.ne', hEI.ne']
  have hω2_nonneg : 0 ≤ ω ^ 2 := sq_nonneg ω
  rw [beamFreqElement_eq_of_lt hρ hr hEI hl hω.1 hkl_pi, Real.norm_of_nonneg hω2_nonneg]
  refine (Matrix.norm_le_iff (mul_nonneg hK hω2_nonneg)).mpr ?_
  rw [Fin.forall_fin_two]; simp only [Fin.forall_fin_two, Matrix.sub_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
  have hstep : ∀ c ≤ max (1 / 50) (max (l / 250) (1 / l)),
      c * ((ρ * l ^ 4 / EI) * ω ^ 2) ≤ K * ω ^ 2 := fun c hc ↦ by
    rw [show c * ((ρ * l ^ 4 / EI) * ω ^ 2) = (ρ * l ^ 4 / EI * c) * ω ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hω2_nonneg
  have hc00 : |(beamElement (beamWaveNum ρ r EI ω) l
        (beamPsiAB_pos hk₁ hl hkl_pi).ne' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - -2| ≤ K * ω ^ 2 := by
    rw [sub_neg_eq_add]; refine hb.2.2.2.1.trans ?_
    rw [hθ4, show (ρ * l ^ 4 / EI) * ω ^ 2 / 50 = (1 / 50) * ((ρ * l ^ 4 / EI) * ω ^ 2) by ring]
    exact hstep (1 / 50) (le_max_left _ _)
  have hc01 : |(beamElement (beamWaveNum ρ r EI ω) l
        (beamPsiAB_pos hk₁ hl hkl_pi).ne' : Matrix (Fin 2) (Fin 2) ℝ) 0 1 - l / 2| ≤ K * ω ^ 2 := by
    refine hb.2.2.2.2.2.1.trans ?_
    rw [hθ4, show l * ((ρ * l ^ 4 / EI) * ω ^ 2) / 250 =
      (l / 250) * ((ρ * l ^ 4 / EI) * ω ^ 2) by ring]
    exact hstep (l / 250) ((le_max_left _ _).trans (le_max_right _ _))
  have hc10 : |(beamElement (beamWaveNum ρ r EI ω) l
        (beamPsiAB_pos hk₁ hl hkl_pi).ne' : Matrix (Fin 2) (Fin 2) ℝ) 1 0 - 6 / l| ≤ K * ω ^ 2 := by
    refine hb.2.2.2.2.2.2.2.1.trans ?_
    rw [hθ4, show (ρ * l ^ 4 / EI) * ω ^ 2 / l = (1 / l) * ((ρ * l ^ 4 / EI) * ω ^ 2) by ring]
    exact hstep (1 / l) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨⟨hc00, hc01⟩, ⟨hc10, ?_⟩⟩; rw [beamElement_one_one_eq_zero_zero]; exact hc00

open scoped Matrix.Norms.Elementwise in
/-- **Linear small-frequency asymptotic**: as `ω → 0⁺`,
`beamFreqElement ρ r EI l ω = !![-2, l / 2; 6 / l, -2] + O(ω)`. -/
theorem beamElement_smallFreq_isBigO {ρ r EI l : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hEI : 0 < EI) (hl : 0 < l) :
    (fun ω : ℝ ↦ (beamFreqElement ρ r EI l ω : Matrix (Fin 2) (Fin 2) ℝ) -
        Matrix.of ![![-2, l / 2], ![6 / l, -2]]) =O[𝓝[>] 0] (fun ω : ℝ ↦ ω) := by
  have hω : (fun ω : ℝ ↦ ω ^ 2) =O[𝓝[>] 0] (fun ω : ℝ ↦ ω) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ω hω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hω.1,
      abs_of_pos (sq_pos_of_pos hω.1)]
    nlinarith [hω.1, hω.2]
  exact (beamElement_smallFreq_isBigO_sq hρ hr hEI hl).trans hω

/-- **Low-frequency `IsNegCheckerboard` lemma**: there exists `ω_star > 0` such
that for every `ω ∈ (0, ω_star)`, `beamFreqElement ρ r EI l ω` lies in `IsNegCheckerboard` with
diagonal entries of magnitude at least `3 / 2`. -/
theorem beamElement_mem_isNegCheckerboard {ρ r EI l : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hEI : 0 < EI) (hl : 0 < l) :
    ∃ ω_star > 0, ∀ ω ∈ Set.Ioo 0 ω_star,
      (beamFreqElement ρ r EI l ω : Matrix (Fin 2) (Fin 2) ℝ).IsNegCheckerboard ∧
        3 / 2 ≤ |(beamFreqElement ρ r EI l ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ∧
        3 / 2 ≤ |(beamFreqElement ρ r EI l ω : Matrix (Fin 2) (Fin 2) ℝ) 1 1| := by
  refine ⟨beamFreqThreshold ρ r EI l, beamFreqThreshold_pos hρ hr hEI hl, fun ω hω ↦ ?_⟩
  have hk₁ := beamWaveNum_pos hρ hr hEI hω.1; have hkl := beamWaveNum_mul_lt_one hρ hr hEI hl hω.2
  rw [beamFreqElement_eq_of_lt hρ hr hEI hl hω.1 (hkl.trans (by linarith [Real.two_le_pi]))]
  have hb := beamElement_le_one_bounds hk₁ hl hkl.le
  exact ⟨hb.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩

private lemma coe_list_prod_sl2 (L : List SL(2, ℝ)) :
    ((L.prod : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (L.map fun T : SL(2, ℝ) ↦ (T : Matrix (Fin 2) (Fin 2) ℝ)).prod := by
  induction L with
  | nil => simp
  | cons T t ih => simp [Matrix.SpecialLinearGroup.coe_mul, ih]

private lemma beamTransfer_list_spec {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    (ρ r EI l_A l_B : ℝ) (n : ℕ) (ω : ℝ) :
    let L : List (Matrix (Fin 2) (Fin 2) ℝ) :=
      (List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        if b then (beamFreqElement ρ r EI l_A ω : Matrix (Fin 2) (Fin 2) ℝ)
        else (beamFreqElement ρ r EI l_B ω : Matrix (Fin 2) (Fin 2) ℝ)
    L ≠ [] ∧ L.length = Nat.genFib m_fib l_fib n ∧
      (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) = L.prod := by
  refine ⟨?_, by simp [List.length_genFibWord], ?_⟩
  · simp only [ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact List.genFibWord_ne_nil hml n
  · rw [beamTransfer_def, transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_def,
      Matrix.SpecialLinearGroup.evalTransferWord_def, coe_list_prod_sl2, List.map_map]
    congr 1; refine List.map_congr_left fun b _ ↦ ?_; cases b <;> rfl

/-- **Checkerboard parity lemma**: for `0 < ω < min ω_star_A ω_star_B`,
`beamTransfer ... n ω` lies in `IsNegCheckerboard` when `F_n` is odd and `IsPosCheckerboard` when
`F_n` is even. -/
theorem beamTransfer_checkerboard_parity {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    {ρ r EI l_A l_B ω_star_A ω_star_B : ℝ}
    (hA : ∀ ω ∈ Set.Ioo 0 ω_star_A,
      (beamFreqElement ρ r EI l_A ω : Matrix (Fin 2) (Fin 2) ℝ).IsNegCheckerboard)
    (hB : ∀ ω ∈ Set.Ioo 0 ω_star_B,
      (beamFreqElement ρ r EI l_B ω : Matrix (Fin 2) (Fin 2) ℝ).IsNegCheckerboard)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_lt : ω < min ω_star_A ω_star_B) (n : ℕ) :
    (Odd (Nat.genFib m_fib l_fib n) →
      (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω :
        Matrix (Fin 2) (Fin 2) ℝ).IsNegCheckerboard) ∧
    (Even (Nat.genFib m_fib l_fib n) →
      (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω :
        Matrix (Fin 2) (Fin 2) ℝ).IsPosCheckerboard) := by
  obtain ⟨hne, hlen, hprod⟩ := beamTransfer_list_spec hml ρ r EI l_A l_B n ω
  have hmem : ∀ M ∈ ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        if b then (beamFreqElement ρ r EI l_A ω : Matrix (Fin 2) (Fin 2) ℝ)
        else (beamFreqElement ρ r EI l_B ω : Matrix (Fin 2) (Fin 2) ℝ)), M.IsNegCheckerboard := by
    intro M hM; rcases List.mem_map.mp hM with ⟨b, _, rfl⟩
    cases b
    · exact hB ω ⟨hω_pos, lt_of_lt_of_le hω_lt (min_le_right _ _)⟩
    · exact hA ω ⟨hω_pos, lt_of_lt_of_le hω_lt (min_le_left _ _)⟩
  have hcls := Matrix.listProd_isPosOrNegCheckerboard hne hmem
  rw [hlen] at hcls; rw [hprod]; exact ⟨hcls.2, hcls.1⟩

/-- Unconditional checkerboard parity below the explicit threshold
`min (beamFreqThreshold ρ r EI l_A) (beamFreqThreshold ρ r EI l_B)`. -/
theorem beamTransfer_checkerboard_parity_of_lt {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    {ρ r EI l_A l_B : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI)
    (hl_A : 0 < l_A) (hl_B : 0 < l_B) {ω : ℝ} (hω_pos : 0 < ω)
    (hω_lt : ω < min (beamFreqThreshold ρ r EI l_A) (beamFreqThreshold ρ r EI l_B)) (n : ℕ) :
    (Odd (Nat.genFib m_fib l_fib n) →
      (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω :
        Matrix (Fin 2) (Fin 2) ℝ).IsNegCheckerboard) ∧
    (Even (Nat.genFib m_fib l_fib n) →
      (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω :
        Matrix (Fin 2) (Fin 2) ℝ).IsPosCheckerboard) := by
  have hneg : ∀ l, 0 < l → ∀ u ∈ Set.Ioo 0 (beamFreqThreshold ρ r EI l),
      (beamFreqElement ρ r EI l u : Matrix (Fin 2) (Fin 2) ℝ).IsNegCheckerboard := by
    intro l hl u hu
    have hk₁ := beamWaveNum_pos hρ hr hEI hu.1; have hkl := beamWaveNum_mul_lt_one hρ hr hEI hl hu.2
    rw [beamFreqElement_eq_of_lt hρ hr hEI hl hu.1 (hkl.trans (by linarith [Real.two_le_pi]))]
    exact (beamElement_le_one_bounds hk₁ hl hkl.le).1
  exact beamTransfer_checkerboard_parity hml (hneg l_A hl_A) (hneg l_B hl_B) hω_pos hω_lt n

end SmallFreqAndParity

/-! ### 4. Repaired Beam Theorem, Erratum 6, and Figure 4 Witness -/

section LowFreqTheoremAndErratum

private lemma beam_lowFreq_superBandGap_of_lt {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    {ρ r EI l_A l_B : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI)
    (hl_A : 0 < l_A) (hl_B : 0 < l_B) {ω : ℝ} (hω_pos : 0 < ω)
    (hω_lt : ω < min (beamFreqThreshold ρ r EI l_A) (beamFreqThreshold ρ r EI l_B)) :
    (∀ n : ℕ,
      (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
        |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ∧
      (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
        |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) 1 1| ∧
      2 * (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
        |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ).trace|) ∧
      ω ∈ superBandGap (beamTraceSeq m_fib l_fib ρ r EI l_A l_B) 0 := by
  have hk₁ := beamWaveNum_pos hρ hr hEI hω_pos
  have hklA := beamWaveNum_mul_lt_one hρ hr hEI hl_A (lt_of_lt_of_le hω_lt (min_le_left _ _))
  have hklB := beamWaveNum_mul_lt_one hρ hr hEI hl_B (lt_of_lt_of_le hω_lt (min_le_right _ _))
  have hA_bnd := beamElement_le_one_bounds hk₁ hl_A hklA.le
  have hB_bnd := beamElement_le_one_bounds hk₁ hl_B hklB.le
  have hA_eq := beamFreqElement_eq_of_lt hρ hr hEI hl_A hω_pos
    (hklA.trans (by linarith [Real.two_le_pi]))
  have hB_eq := beamFreqElement_eq_of_lt hρ hr hEI hl_B hω_pos
    (hklB.trans (by linarith [Real.two_le_pi]))
  have hbounds : ∀ n : ℕ,
      (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
        |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ∧
      (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
        |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) 1 1| ∧
      2 * (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
        |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    intro n; obtain ⟨hne, hlen, hprod⟩ := beamTransfer_list_spec hml ρ r EI l_A l_B n ω
    have hmem : ∀ M ∈ ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
          if b then (beamFreqElement ρ r EI l_A ω : Matrix (Fin 2) (Fin 2) ℝ)
          else (beamFreqElement ρ r EI l_B ω : Matrix (Fin 2) (Fin 2) ℝ)),
        M.IsNegCheckerboard ∧ (3 / 2 : ℝ) ≤ |M 0 0| ∧ (3 / 2 : ℝ) ≤ |M 1 1| := by
      intro M hM; rcases List.mem_map.mp hM with ⟨b, _, rfl⟩
      cases b
      · rw [hB_eq]; exact ⟨hB_bnd.1, hB_bnd.2.2.2.2.2.2.2.2.1, hB_bnd.2.2.2.2.2.2.2.2.2.1⟩
      · rw [hA_eq]; exact ⟨hA_bnd.1, hA_bnd.2.2.2.2.2.2.2.2.1, hA_bnd.2.2.2.2.2.2.2.2.2.1⟩
    have hpow := Matrix.pow_le_abs_diag_listProd_of_isNegCheckerboard (c := (3 / 2 : ℝ))
      (by norm_num) hne hmem
    rw [hlen, ← hprod] at hpow; exact hpow
  refine ⟨hbounds, (mem_superBandGap_iff _ 0 ω).mpr fun n _ ↦ ?_⟩
  rw [beamTraceSeq_eq_trace_beamTransfer]
  have hpow_ge : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n := by
    calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n :=
          pow_le_pow_right₀ (by norm_num) (Nat.genFib_pos hml n)
  linarith [(hbounds n).2.2]

/-- **Repaired low-frequency super band gap theorem for multi-supported beams**: for any
`1 ≤ m_fib ∨ 1 ≤ l_fib` and positive `ρ, r, EI, l_A, l_B`, there exists `ω_star > 0` such that
every `ω ∈ (0, ω_star)` yields uniform exponential growth with base `3 / 2` in every cell `n : ℕ`
and satisfies `ω ∈ superBandGap (beamTraceSeq ...) 0`. -/
theorem beam_lowFreq_superBandGap {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    {ρ r EI l_A l_B : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI)
    (hl_A : 0 < l_A) (hl_B : 0 < l_B) :
    ∃ ω_star > 0, ∀ ω ∈ Set.Ioo 0 ω_star,
      (∀ n : ℕ,
        (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
          |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ∧
        (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
          |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ) 1 1| ∧
        2 * (3 / 2 : ℝ) ^ Nat.genFib m_fib l_fib n ≤
          |(beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : Matrix (Fin 2) (Fin 2) ℝ).trace|) ∧
      ω ∈ superBandGap (beamTraceSeq m_fib l_fib ρ r EI l_A l_B) 0 :=
  ⟨min (beamFreqThreshold ρ r EI l_A) (beamFreqThreshold ρ r EI l_B),
    lt_min (beamFreqThreshold_pos hρ hr hEI hl_A) (beamFreqThreshold_pos hρ hr hEI hl_B),
    fun _ hω ↦ beam_lowFreq_superBandGap_of_lt hml hρ hr hEI hl_A hl_B hω.1 hω.2⟩

/-- Counterexample to base-`2` diagonal lower bounds at low frequency: for arbitrary
`m_fib, l_fib`, positive `ρ, r, EI, l_A, l_B`, and every `ω_star > 0`, there exists
`ω ∈ Set.Ioo 0 ω_star` such that both `|(T_0(ω)) 0 0| < 2 ^ F_0` and `|(T_1(ω)) 0 0| < 2 ^ F_1`. -/
theorem erratum_beam_diag_lt_two_pow (m_fib l_fib : ℕ) {ρ r EI l_A l_B : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI) (hl_A : 0 < l_A) (hl_B : 0 < l_B)
    {ω_star : ℝ} (hω_star : 0 < ω_star) :
    ∃ ω ∈ Set.Ioo 0 ω_star,
      |(beamTransfer m_fib l_fib ρ r EI l_A l_B 0 ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| <
        (2 : ℝ) ^ Nat.genFib m_fib l_fib 0 ∧
      |(beamTransfer m_fib l_fib ρ r EI l_A l_B 1 ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| <
        (2 : ℝ) ^ Nat.genFib m_fib l_fib 1 := by
  let cut := min (beamFreqThreshold ρ r EI l_A) (beamFreqThreshold ρ r EI l_B)
  have hcut := lt_min (beamFreqThreshold_pos hρ hr hEI hl_A) (beamFreqThreshold_pos hρ hr hEI hl_B)
  let ω := min ω_star cut / 2
  have hω_pos : 0 < ω := div_pos (lt_min hω_star hcut) two_pos
  have hω_lt_star : ω < ω_star := by dsimp only [ω]; linarith [min_le_left ω_star cut, hω_star]
  have hω_lt_cut : ω < cut := by dsimp only [ω]; linarith [min_le_right ω_star cut, hcut]
  have hk₁ := beamWaveNum_pos hρ hr hEI hω_pos
  have hklA := beamWaveNum_mul_lt_one hρ hr hEI hl_A (lt_of_lt_of_le hω_lt_cut (min_le_left _ _))
  have hklB := beamWaveNum_mul_lt_one hρ hr hEI hl_B (lt_of_lt_of_le hω_lt_cut (min_le_right _ _))
  refine ⟨ω, ⟨hω_pos, hω_lt_star⟩, ?_, ?_⟩
  · rw [beamTransfer_zero, Nat.genFib_zero, pow_one,
      beamFreqElement_eq_of_lt hρ hr hEI hl_B hω_pos (hklB.trans (by linarith [Real.two_le_pi]))]
    exact (beamElement_le_one_bounds hk₁ hl_B hklB.le).2.2.2.2.2.2.2.2.2.2.1
  · rw [beamTransfer_one, Nat.genFib_one, pow_one,
      beamFreqElement_eq_of_lt hρ hr hEI hl_A hω_pos (hklA.trans (by linarith [Real.two_le_pi]))]
    exact (beamElement_le_one_bounds hk₁ hl_A hklA.le).2.2.2.2.2.2.2.2.2.2.1

/-- Multi-supported beam benchmark witness at `4 * l_A = l_B = 0.1` and `r = 0.05`: for any
`1 ≤ m_fib ∨ 1 ≤ l_fib`, `ρ > 0`, `EI > 0`, the low-frequency super band gap `superBandGap ... 0`
holds (including at `√P * ω = 1 / 5`), while `|(T_0(ω)) 0 0| < 2 ^ F_0` and
`|(T_1(ω)) 0 0| < 2 ^ F_1` occur below every `ω_star > 0`. -/
theorem beam_fig4_witness {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    {ρ EI : ℝ} (hρ : 0 < ρ) (hEI : 0 < EI) :
    let l_A : ℝ := 0.025
    let l_B : ℝ := 0.1
    let r : ℝ := 0.05
    4 * l_A = l_B ∧
    (∃ ω_star > 0, ∀ ω ∈ Set.Ioo 0 ω_star,
      ω ∈ superBandGap (beamTraceSeq m_fib l_fib ρ r EI l_A l_B) 0) ∧
    (1 / (5 * Real.sqrt (beamP ρ r EI)) ∈
      superBandGap (beamTraceSeq m_fib l_fib ρ r EI l_A l_B) 0) ∧
    (∀ ω_star > 0, ∃ ω ∈ Set.Ioo 0 ω_star,
      |(beamTransfer m_fib l_fib ρ r EI l_A l_B 0 ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| <
        (2 : ℝ) ^ Nat.genFib m_fib l_fib 0 ∧
      |(beamTransfer m_fib l_fib ρ r EI l_A l_B 1 ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0| <
        (2 : ℝ) ^ Nat.genFib m_fib l_fib 1) := by
  have hr : (0 : ℝ) < 0.05 := by norm_num
  have hlA : (0 : ℝ) < 0.025 := by norm_num
  have hlB : (0 : ℝ) < 0.1 := by norm_num
  have hsP : 0 < Real.sqrt (beamP ρ 0.05 EI) := Real.sqrt_pos.mpr (beamP_pos hρ hr hEI)
  obtain ⟨ω_star, hω_star, hmain⟩ := beam_lowFreq_superBandGap hml hρ hr hEI hlA hlB
  refine ⟨by norm_num, ⟨ω_star, hω_star, fun ω hω ↦ (hmain ω hω).2⟩, ?_,
    fun _ hωs ↦ erratum_beam_diag_lt_two_pow m_fib l_fib hρ hr hEI hlA hlB hωs⟩
  have hω_pos : 0 < 1 / (5 * Real.sqrt (beamP ρ 0.05 EI)) := by positivity
  have hlt : ∀ l, 0 < l → (1 / 5 : ℝ) < (0.05 : ℝ) ^ 2 / l ^ 2 →
      1 / (5 * Real.sqrt (beamP ρ 0.05 EI)) < beamFreqThreshold ρ 0.05 EI l := by
    intro l _ hnum
    rw [beamFreqThreshold_def, show 1 / (5 * Real.sqrt (beamP ρ 0.05 EI)) =
      (1 / 5 : ℝ) / Real.sqrt (beamP ρ 0.05 EI) by ring,
      show (0.05 : ℝ) ^ 2 / (l ^ 2 * Real.sqrt (beamP ρ 0.05 EI)) =
        ((0.05 : ℝ) ^ 2 / l ^ 2) / Real.sqrt (beamP ρ 0.05 EI) by ring]
    exact div_lt_div_of_pos_right hnum hsP
  exact (beam_lowFreq_superBandGap_of_lt hml hρ hr hEI hlA hlB hω_pos
    (lt_min (hlt 0.025 hlA (by norm_num)) (hlt 0.1 hlB (by norm_num)))).2

end LowFreqTheoremAndErratum

end Papers.arxiv_2302_10063.FlexuralBeam
