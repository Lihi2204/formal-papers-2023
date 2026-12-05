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

public import Papers.arxiv_2304_06316.RankInequalities
public import Papers.arxiv_2304_06316.CircleMethodExplicitBounds
public import Papers.arxiv_2304_06316.CircleMethodTailBounds
public import Papers.arxiv_2304_06316.ParameterBounds
public import Papers.arxiv_2304_06316.BesselLaplace

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Repaired Lemma `\ref{b-main}` and Theorem `\ref{ineq-M3}` (Rank Unimodality)

This module proves the repaired secondary-term bounds replacing Lemma `\ref{b-main}` (`L861–879`,
`L1184`) and establishes Theorem `\ref{ineq-M3}` (`L253–259`, `L1181–1187`) of
`main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms:

1. **Secondary Bessel Exponent `deltaSec`**:
   `deltaSec`, `deltaSec_def`, `deltaSec_pos`, `deltaSec_lt_deltaZero`, proving that every
   non-leading Bessel argument in `kCrankModCount_sub_eq_decomp` is bounded by
   `\pi \sqrt{2 \cdot \mathrm{deltaSec}(c, k) \cdot (24n - k) / 3}` with
   `0 < deltaSec c k < deltaZero c k`.
2. **Repaired Lemma `\ref{b-main}` (`repaired_b_main`)**:
   Individual repaired bounds `repairedTildeT0`, `repairedTildeBranch`,
   `abs_diffSigmaOneBeta_le`, `abs_diffSigmaTwoBetaPlus_le`, `abs_diffSigmaTwoBetaMinus_le`,
   `abs_diffSigmaTwoBetaPlus_one_sub_diffMainT1_le`, combined with the explicit circle-method
   error bounds `norm_crankS2_le`–`norm_crankHatS2Err_le` into `secCoeff`, `errCoeff`, and
   `repaired_b_main`.
3. **Constructive Threshold `thresholdInequalityN` and Theorem `\ref{ineq-M3}`**:
   `thresholdInequalityN`, `thresholdInequalityN_def`, `kCrankModCount_gt_of_lt_general`, and
   `kCrankModCount_gt_of_lt` (`M_k(a, c; n) > M_k(b, c; n)` for `0 ≤ a < b ≤ (c - 1) / 2` and
   `n > thresholdInequalityN a b c k`).
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-! ### 1. Secondary Bessel Exponent `deltaSec` and Argument Bounds -/

private lemma hck_props {c k : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) :
    3 ≤ c ∧ 3 ≤ k ∧ k ≤ 12 ∧ ((2 ≤ c ∧ 4 ≤ k) ∨ (4 ≤ c ∧ 3 ≤ k)) := by
  obtain ⟨m, rfl⟩ := hc_odd
  rcases hck with ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
  · exact ⟨by omega, by omega, h3, Or.inl ⟨h1, by omega⟩⟩
  · exact ⟨by omega, le_rfl, by decide, Or.inr ⟨h1, le_rfl⟩⟩

private lemma neg_one_lt_half_nat (k : ℕ) : (-1 : ℝ) < (k : ℝ) / 2 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma twentyFour_mul_sub_pos {k n : ℕ} (hk12 : k ≤ 12) (hn : 1 ≤ n) :
    0 < 24 * (n : ℝ) - (k : ℝ) := by
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
  linarith

/-- Uniform secondary Bessel exponent strictly below `deltaZero c k` bounding every non-leading
Bessel argument in `kCrankModCount_sub_eq_decomp`. -/
noncomputable def deltaSec (c k : ℕ) : ℝ :=
  max (deltaZero c k / 4)
    (max ((k : ℝ) / 216)
      (if c = 3 then deltaZero c k - 1 / 3
       else deltaZero c k - ((c : ℝ) - 3) / (2 * (c : ℝ) ^ 2)))

/-- Definitional unfolding of `deltaSec`. -/
theorem deltaSec_def (c k : ℕ) :
    deltaSec c k =
      max (deltaZero c k / 4)
        (max ((k : ℝ) / 216)
          (if c = 3 then deltaZero c k - 1 / 3
           else deltaZero c k - ((c : ℝ) - 3) / (2 * (c : ℝ) ^ 2))) := by rfl

/-- Positivity of `deltaSec c k` whenever `deltaZero c k > 0`. -/
theorem deltaSec_pos {c k : ℕ} (hck : (2 ≤ c ∧ 4 ≤ k) ∨ (4 ≤ c ∧ 3 ≤ k)) :
    0 < deltaSec c k := by
  rw [deltaSec_def]
  have h0 : 0 < deltaZero c k := deltaZero_pos hck
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- Strict separation `deltaSec c k < deltaZero c k` in the Theorem `\ref{ineq-M3}` parameter
range (`Odd c` and either `2 ≤ c, 5 ≤ k ≤ 12` or `4 ≤ c, k = 3`). -/
theorem deltaSec_lt_deltaZero {c k : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) :
    deltaSec c k < deltaZero c k := by
  obtain ⟨hc3, _, _, hck0⟩ := hck_props hc_odd hck
  have hδ0 : 0 < deltaZero c k := deltaZero_pos hck0
  have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have h1 : deltaZero c k / 4 < deltaZero c k := by linarith
  have h2 : (k : ℝ) / 216 < deltaZero c k := by
    rw [deltaZero_def]
    have hpoly : 27 * ((c : ℝ) - 1) < 2 * (k : ℝ) * (c : ℝ) ^ 2 := by
      rcases hck with ⟨_, hk5, _⟩ | ⟨hc4, rfl⟩
      · have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        nlinarith
      · have hc5 : 5 ≤ c := by obtain ⟨m, rfl⟩ := hc_odd; omega
        have hc5R : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc5
        norm_num; nlinarith
    have hdiv : ((c : ℝ) - 1) / (2 * (c : ℝ) ^ 2) < (k : ℝ) / 27 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have heq : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24 - (k : ℝ) / 216 =
        (k : ℝ) / 27 - ((c : ℝ) - 1) / (2 * (c : ℝ) ^ 2) := by
      field_simp [hc_pos.ne']; ring
    linarith
  have h3 : (if c = 3 then deltaZero c k - 1 / 3
      else deltaZero c k - ((c : ℝ) - 3) / (2 * (c : ℝ) ^ 2)) < deltaZero c k := by
    split_ifs with h
    · linarith
    · have hc5 : 5 ≤ c := by obtain ⟨m, rfl⟩ := hc_odd; omega
      have hc5R : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc5
      have hgap : 0 < ((c : ℝ) - 3) / (2 * (c : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
      linarith
  rw [deltaSec_def]; exact max_lt h1 (max_lt h2 h3)

private lemma deltaZero_mono_c {c₁ c k : ℕ} (hc₁ : 3 ≤ c₁) (hle : c₁ ≤ c) :
    deltaZero c₁ k ≤ deltaZero c k := by
  have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hleR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
  rw [deltaZero_def, deltaZero_def]
  have hdiff : (1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24) -
      (1 / (2 * (c₁ : ℝ) ^ 2) - 1 / (2 * (c₁ : ℝ)) + (k : ℝ) / 24) =
      ((c : ℝ) - (c₁ : ℝ)) * ((c : ℝ) * (c₁ : ℝ) - (c : ℝ) - (c₁ : ℝ)) /
        (2 * (c : ℝ) ^ 2 * (c₁ : ℝ) ^ 2) := by
    field_simp [(by linarith : (c : ℝ) ≠ 0), (by linarith : (c₁ : ℝ) ≠ 0)]; ring
  have hnn : 0 ≤ ((c : ℝ) - (c₁ : ℝ)) * ((c : ℝ) * (c₁ : ℝ) - (c : ℝ) - (c₁ : ℝ)) /
      (2 * (c : ℝ) ^ 2 * (c₁ : ℝ) ^ 2) := by
    have : 0 ≤ (c : ℝ) - (c₁ : ℝ) := by linarith
    have : 0 ≤ (c : ℝ) * (c₁ : ℝ) - (c : ℝ) - (c₁ : ℝ) := by nlinarith
    positivity
  linarith

private lemma deltaZero_sub_inv_le_deltaSec {c k : ℕ} (hc_odd : Odd c) (hc3 : 3 ≤ c) :
    deltaZero c k - 1 / (c : ℝ) ≤ deltaSec c k := by
  rw [deltaSec_def]
  refine (le_trans ?_ (le_max_right _ _)).trans (le_max_right _ _)
  split_ifs with h
  · subst h; norm_num
  · have hc5 : 5 ≤ c := by obtain ⟨m, rfl⟩ := hc_odd; omega
    have hc5R : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc5
    have hgap : ((c : ℝ) - 3) / (2 * (c : ℝ) ^ 2) ≤ 1 / (c : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

private lemma deltaZero_le_deltaSec_of_proper_dvd {c₁ c k : ℕ} (hc_odd : Odd c)
    (hc₁ : 3 ≤ c₁) (hdvd : c₁ ∣ c) (hlt : c₁ < c) :
    deltaZero c₁ k ≤ deltaSec c k := by
  obtain ⟨g, rfl⟩ := hdvd
  have hg3 : 3 ≤ g := by
    obtain ⟨m, hm⟩ := (Nat.odd_mul.mp hc_odd).2
    have : 1 < g := by nlinarith
    omega
  have hc_ne3 : c₁ * g ≠ 3 := by nlinarith
  have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hgR : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg3
  rw [deltaSec_def]
  refine (le_trans ?_ (le_max_right _ _)).trans (le_max_right _ _)
  simp only [hc_ne3, ↓reduceIte, deltaZero_def, Nat.cast_mul]
  have hdiff : (1 / (2 * ((c₁ : ℝ) * (g : ℝ)) ^ 2) - 1 / (2 * ((c₁ : ℝ) * (g : ℝ))) +
        (k : ℝ) / 24 - (((c₁ : ℝ) * (g : ℝ)) - 3) / (2 * ((c₁ : ℝ) * (g : ℝ)) ^ 2)) -
      (1 / (2 * (c₁ : ℝ) ^ 2) - 1 / (2 * (c₁ : ℝ)) + (k : ℝ) / 24) =
      (((g : ℝ) ^ 2 - 2 * (g : ℝ)) * (c₁ : ℝ) - ((g : ℝ) ^ 2 - 4)) /
        (2 * (c₁ : ℝ) ^ 2 * (g : ℝ) ^ 2) := by
    field_simp [(by linarith : (c₁ : ℝ) ≠ 0), (by linarith : (g : ℝ) ≠ 0)]; ring
  have hnn : 0 ≤ (((g : ℝ) ^ 2 - 2 * (g : ℝ)) * (c₁ : ℝ) - ((g : ℝ) ^ 2 - 4)) /
      (2 * (c₁ : ℝ) ^ 2 * (g : ℝ) ^ 2) := by
    have h1 : 0 ≤ (g : ℝ) ^ 2 - 2 * (g : ℝ) := by nlinarith
    have h2 : 0 ≤ ((g : ℝ) ^ 2 - 2 * (g : ℝ)) * (c₁ : ℝ) - ((g : ℝ) ^ 2 - 4) := by
      nlinarith [mul_le_mul_of_nonneg_left hc₁R h1]
    positivity
  linarith

private lemma paramL_p1_eq {β₁ c₁ : ℕ} (hβ₁ : β₁ < c₁) :
    paramL (β₁ : ℤ) 1 c₁ = (β₁ : ℤ) := by
  have hred1 : reducedP1 1 c₁ = 1 := by rw [reducedP1_def, Nat.gcd_one_left, Nat.div_one]
  have hredc : reducedC1 1 c₁ = c₁ := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
  rw [paramL_def, hred1, hredc, Nat.cast_one, mul_one,
    Int.emod_eq_of_lt (Int.natCast_nonneg β₁) (by exact_mod_cast hβ₁)]

private lemma deltaPlus_p1_rge1_le_deltaSec {β c r k : ℕ} (hc_odd : Odd c)
    (hβ1 : 1 ≤ β) (hβc : β ≤ (c - 1) / 2) (hr : 1 ≤ r) :
    let β₁ := β / Nat.gcd β c
    let c₁ := c / Nat.gcd β c
    deltaPlus (β₁ : ℤ) c₁ 1 r k ≤ deltaSec c k := by
  intro β₁ c₁
  obtain ⟨_, hβ₁_pos, hβ₁_lt, _, _, _, hc₁_ge3, hc₁_le, _⟩ := reduced_beta_props hc_odd hβ1 hβc
  have hredc : reducedC1 1 c₁ = c₁ := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
  have hL : paramL (β₁ : ℤ) 1 c₁ = (β₁ : ℤ) := paramL_p1_eq hβ₁_lt
  have hδ0_le : deltaPlus (β₁ : ℤ) c₁ 1 0 k ≤ deltaZero c₁ k :=
    deltaPlus_le_deltaZero (by rw [hL]; exact_mod_cast hβ₁_pos)
      (by rw [hL, hredc]; exact_mod_cast hβ₁_lt) (by rw [hredc])
  have hβ₁R : (1 : ℝ) ≤ (β₁ : ℝ) := by exact_mod_cast hβ₁_pos
  have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_ge3
  have hc₁_leR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc₁_le
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hstep : deltaPlus (β₁ : ℤ) c₁ 1 r k ≤ deltaPlus (β₁ : ℤ) c₁ 1 0 k - 1 / (c₁ : ℝ) := by
    rw [deltaPlus_def, deltaPlus_def, hL, hredc]
    have h1 : 1 / (c₁ : ℝ) ≤ (r : ℝ) * ((β₁ : ℝ) / (c₁ : ℝ)) :=
      (by ring : 1 / (c₁ : ℝ) = 1 * (1 / (c₁ : ℝ))).trans_le (by gcongr)
    simp only [Int.cast_natCast, Nat.cast_zero, zero_add]; linarith
  linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (c₁ : ℝ)) hc₁_leR,
    deltaZero_mono_c (k := k) hc₁_ge3 hc₁_le,
    deltaZero_sub_inv_le_deltaSec (k := k) hc_odd (hc₁_ge3.trans hc₁_le)]

private lemma deltaMinus_p1_le_deltaSec {β c r k : ℕ} (hc_odd : Odd c)
    (hβ1 : 1 ≤ β) (hβc : β ≤ (c - 1) / 2) :
    let β₁ := β / Nat.gcd β c
    let c₁ := c / Nat.gcd β c
    deltaMinus (β₁ : ℤ) c₁ 1 r k ≤ deltaSec c k := by
  intro β₁ c₁
  obtain ⟨_, hβ₁_pos, hβ₁_lt, h2β₁, _, _, hc₁_ge3, hc₁_le, _⟩ := reduced_beta_props hc_odd hβ1 hβc
  have hredc : reducedC1 1 c₁ = c₁ := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
  have hL : paramL (β₁ : ℤ) 1 c₁ = (β₁ : ℤ) := paramL_p1_eq hβ₁_lt
  have hδ0_le : deltaPlus (β₁ : ℤ) c₁ 1 0 k ≤ deltaZero c₁ k :=
    deltaPlus_le_deltaZero (by rw [hL]; exact_mod_cast hβ₁_pos)
      (by rw [hL, hredc]; exact_mod_cast hβ₁_lt) (by rw [hredc])
  have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_ge3
  have hc₁_leR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc₁_le
  have hβ₁_half : 2 * (β₁ : ℝ) + 1 ≤ (c₁ : ℝ) := by exact_mod_cast (by omega : 2 * β₁ + 1 ≤ c₁)
  have hgap : 1 / (c₁ : ℝ) ≤ 1 - (β₁ : ℝ) / (c₁ : ℝ) := by
    rw [show 1 - (β₁ : ℝ) / (c₁ : ℝ) = ((c₁ : ℝ) - (β₁ : ℝ)) / (c₁ : ℝ) by
      field_simp [(by linarith : (c₁ : ℝ) ≠ 0)]]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hstep : deltaMinus (β₁ : ℤ) c₁ 1 r k ≤ deltaPlus (β₁ : ℤ) c₁ 1 0 k - 1 / (c₁ : ℝ) := by
    rw [deltaMinus_def, deltaPlus_def, hL, hredc]
    have hr_nn : 0 ≤ (r : ℝ) * (1 - (β₁ : ℝ) / (c₁ : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg r) (by linarith [show (0 : ℝ) < 1 / (c₁ : ℝ) by positivity])
    have hhalf : (1 / 2 : ℝ) * ((β₁ : ℝ) / (c₁ : ℝ)) = (β₁ : ℝ) / (2 * (c₁ : ℝ)) := by ring
    simp only [Int.cast_natCast, Nat.cast_zero, zero_add]; linarith
  linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (c₁ : ℝ)) hc₁_leR,
    deltaZero_mono_c (k := k) hc₁_ge3 hc₁_le,
    deltaZero_sub_inv_le_deltaSec (k := k) hc_odd (hc₁_ge3.trans hc₁_le)]

private lemma deltaPlus_p1_r0_ge2_le_deltaSec {β c k : ℕ} (hc_odd : Odd c)
    (hβ2 : 2 ≤ β) (hβc : β ≤ (c - 1) / 2) :
    let β₁ := β / Nat.gcd β c
    let c₁ := c / Nat.gcd β c
    deltaPlus (β₁ : ℤ) c₁ 1 0 k ≤ deltaSec c k := by
  intro β₁ c₁
  obtain ⟨_, hβ₁_pos, hβ₁_lt, _, _, _, hc₁_ge3, hc₁_le, _⟩ :=
    reduced_beta_props hc_odd (by omega) hβc
  have hc5 : 5 ≤ c := by obtain ⟨m, rfl⟩ := hc_odd; omega
  have hredc : reducedC1 1 c₁ = c₁ := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
  have hL : paramL (β₁ : ℤ) 1 c₁ = (β₁ : ℤ) := paramL_p1_eq hβ₁_lt
  by_cases hlt : c₁ < c
  · have hδ0_le : deltaPlus (β₁ : ℤ) c₁ 1 0 k ≤ deltaZero c₁ k :=
      deltaPlus_le_deltaZero (by rw [hL]; exact_mod_cast hβ₁_pos)
        (by rw [hL, hredc]; exact_mod_cast hβ₁_lt) (by rw [hredc])
    exact hδ0_le.trans (deltaZero_le_deltaSec_of_proper_dvd hc_odd hc₁_ge3
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right β c)) hlt)
  · have hc₁_eq : c₁ = c := le_antisymm hc₁_le (not_lt.mp hlt)
    have hg1 : Nat.gcd β c = 1 := by
      have hm : c₁ * Nat.gcd β c = c := Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
      rw [hc₁_eq] at hm; nlinarith
    have hβ₁_eq : β₁ = β := by change β / Nat.gcd β c = β; rw [hg1, Nat.div_one]
    have hc_ne3 : c ≠ 3 := by omega
    have hcR : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc5
    have hβR : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ2
    have h2βR : 2 * (β : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (by omega : 2 * β + 1 ≤ c)
    rw [deltaSec_def]
    refine (le_trans ?_ (le_max_right _ _)).trans (le_max_right _ _)
    rw [deltaPlus_def, deltaZero_def, hL, hredc, hc₁_eq, hβ₁_eq]
    simp only [hc_ne3, ↓reduceIte, Int.cast_natCast, Nat.cast_zero, zero_add]
    have hdiff : (1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24 -
          ((c : ℝ) - 3) / (2 * (c : ℝ) ^ 2)) -
        ((β : ℝ) ^ 2 / (2 * (c : ℝ) ^ 2) + (k : ℝ) / 24 - 1 / 2 * ((β : ℝ) / (c : ℝ))) =
        ((β : ℝ) - 2) * ((c : ℝ) - (β : ℝ) - 2) / (2 * (c : ℝ) ^ 2) := by
      field_simp [(by linarith : (c : ℝ) ≠ 0)]; ring
    have hnn : 0 ≤ ((β : ℝ) - 2) * ((c : ℝ) - (β : ℝ) - 2) / (2 * (c : ℝ) ^ 2) := by
      have : 0 ≤ ((β : ℝ) - 2) * ((c : ℝ) - (β : ℝ) - 2) := by nlinarith
      positivity
    linarith

private lemma sigmaOne_besselArg_le_sec {c₁ c p k n : ℕ} (hc₁ : 3 ≤ c₁) (hcp : c₁ ∣ p)
    (hp1 : 1 ≤ p) (hk12 : k ≤ 12) (hn : 1 ≤ n) :
    Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (p : ℝ)) ≤
      Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hc₁.trans (Nat.le_of_dvd hp1 hcp)
  have hX : 0 ≤ 24 * (n : ℝ) - (k : ℝ) := (twentyFour_mul_sub_pos hk12 hn).le
  have hk_sec : (k : ℝ) / 216 ≤ deltaSec c k :=
    deltaSec_def c k ▸ (le_max_left _ _).trans (le_max_right _ _)
  calc Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (p : ℝ))
      ≤ Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * 3) := by gcongr
    _ = Real.pi * Real.sqrt (2 * ((k : ℝ) / 216) * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
        have h18 : (1 : ℝ) / 18 = Real.sqrt (1 / 324) := by
          rw [show (1 / 324 : ℝ) = (1 / 18) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * 3)
            = Real.pi * (Real.sqrt (1 / 324) *
                Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ)))) := by rw [← h18]; ring
          _ = Real.pi * Real.sqrt (1 / 324 * ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ)))) := by
              rw [← Real.sqrt_mul (by norm_num)]
          _ = _ := by congr 2; ring
    _ ≤ Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3) := by gcongr

private lemma sigmaTwo_pge2_besselArg_le_sec {c p k n : ℕ} {δ : ℝ} (hp2 : 2 ≤ p)
    (hδ_le : δ ≤ deltaZero c k) (hk12 : k ≤ 12) (hn : 1 ≤ n) :
    Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
      Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hX : 0 ≤ 24 * (n : ℝ) - (k : ℝ) := (twentyFour_mul_sub_pos hk12 hn).le
  have hq_sec : deltaZero c k / 4 ≤ deltaSec c k := deltaSec_def c k ▸ le_max_left _ _
  calc Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3)
      ≤ (Real.pi / 2) * Real.sqrt (2 * deltaZero c k * (24 * (n : ℝ) - (k : ℝ)) / 3) := by gcongr
    _ = Real.pi * Real.sqrt (2 * (deltaZero c k / 4) * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
        have hhalf : Real.pi / 2 = Real.pi * Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
        rw [hhalf, mul_assoc, ← Real.sqrt_mul (by norm_num)]; congr 2; ring
    _ ≤ Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3) := by gcongr

/-! ### 2. Repaired Lemma `\ref{b-main}` Bounds -/

/-- Repaired `\tilde{T}_0` bound for `diffSigmaOneBeta` using `deltaSec c k`. -/
noncomputable def repairedTildeT0 (k c n : ℕ) : ℝ :=
  16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ (1 / 2 : ℝ) /
      ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) * (1 - Real.pi ^ 2 / 24)) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3))

/-- Definitional unfolding of `repairedTildeT0`. -/
theorem repairedTildeT0_def (k c n : ℕ) :
    repairedTildeT0 k c n =
      16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ (1 / 2 : ℝ) /
          ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) * (1 - Real.pi ^ 2 / 24)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by rfl

/-- Repaired branch bound for `diffSigmaTwoBetaPlus` (`β ≥ 2`), `diffSigmaTwoBetaMinus`, and
`diffSigmaTwoBetaPlus ... 1 - diffMainT1` using `deltaSec c k`. -/
noncomputable def repairedTildeBranch (k c n : ℕ) : ℝ :=
  16 * ((k * c + 1 : ℕ) : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
      deltaZero c k ^ ((k : ℝ) / 4) * (n : ℝ) ^ (1 / 2 : ℝ) /
      ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3))

/-- Definitional unfolding of `repairedTildeBranch`. -/
theorem repairedTildeBranch_def (k c n : ℕ) :
    repairedTildeBranch k c n =
      16 * ((k * c + 1 : ℕ) : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
          deltaZero c k ^ ((k : ℝ) / 4) * (n : ℝ) ^ (1 / 2 : ℝ) /
          ((c : ℝ) * (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by rfl

private lemma norm_sumB_le_aux {a c p : ℕ} (k : ℕ) (m₁ m₂ : ℤ) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hp1 : 1 ≤ p) (hcp : c ∣ p) :
    ‖sumB (a : ℤ) c p k m₁ m₂‖ ≤
      2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [sumB_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [Int.cast_natCast]
  have hsum : ‖∑ h ∈ coprimeResidues p,
        dedekindOmega (h : ℤ) p ^ k /
          (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
      ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    have he1 : ‖Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))‖ = 1 := by
      rw [show -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
            (modNegInv (h : ℤ) p : ℂ) / (c : ℂ) =
          (((-Real.pi * (a : ℝ) ^ 2 * (reducedP1 p c : ℝ) *
            (modNegInv (h : ℤ) p : ℝ) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I / (p : ℂ) *
            ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
          (((2 * Real.pi / (p : ℝ) * ((m₁ : ℝ) * (h : ℝ) +
            (m₂ : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_dedekindOmega, one_pow, Complex.norm_real,
      Real.norm_eq_abs, he1, he2, mul_one, mul_one, one_div]
  have h1 := mul_le_mul (Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ)))
    (hsum.trans (sum_inv_abs_sin_modNegInv_le hodd hc3 hp1 hcp hcop)) (norm_nonneg _) zero_le_one
  linarith

/-- Repaired Lemma `\ref{b-main}` bound on `|S_\beta(a, b, c; n)|` (`L864`) for all
`1 ≤ \beta ≤ (c - 1) / 2`, valid for both prime and composite odd moduli `c`. -/
theorem abs_diffSigmaOneBeta_le {a b : ℤ} {c k β n : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) (hβ1 : 1 ≤ β) (hβc : β ≤ (c - 1) / 2)
    (hn : 1 ≤ n) :
    |diffSigmaOneBeta k a b c β n| ≤ repairedTildeT0 k c n := by
  obtain ⟨hc3, hk3, hk12, hck0⟩ := hck_props hc_odd hck
  have hδsec_pos : 0 < deltaSec c k := deltaSec_pos hck0
  obtain ⟨_, hβ₁_pos, hβ₁_lt, _, hcop, hc₁_odd, hc₁_ge3, hc₁_le, _⟩ :=
    reduced_beta_props hc_odd hβ1 hβc
  set β₁ := β / Nat.gcd β c; set c₁ := c / Nat.gcd β c
  set X : ℝ := 24 * (n : ℝ) - (k : ℝ)
  have hX_pos : 0 < X := twentyFour_mul_sub_pos hk12 hn
  set xSec : ℝ := Real.pi * Real.sqrt (2 * deltaSec c k * X / 3)
  have hxSec_pos : 0 < xSec := by dsimp [xSec]; positivity
  have hI_mono := (strictMonoOn_besselI (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)).monotoneOn
  have hIsec_nn : 0 ≤ Real.besselI ((k : ℝ) / 2) xSec :=
    (Real.besselI_pos (neg_one_lt_half_nat k) hxSec_pos).le
  have hden_pos : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) :=
    mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hlog_le : 1 + Real.log (((c₁ : ℝ) - 1) / 2) ≤ 1 + Real.log (((c : ℝ) - 1) / 2) := by
    have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_ge3
    have hc₁_leR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc₁_le
    linarith [Real.log_le_log (by linarith : 0 < ((c₁ : ℝ) - 1) / 2)
      (by linarith : ((c₁ : ℝ) - 1) / 2 ≤ ((c : ℝ) - 1) / 2)]
  have hlog_nn := one_add_log_half_sub_nonneg hc3
  have hsum_bd : ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p),
        (sumB (β₁ : ℤ) c₁ p k (-n) 0 / (p : ℂ)) *
          (Real.besselI ((k : ℝ) / 2)
            (Real.pi * Real.sqrt ((k : ℝ) * X) / (6 * (p : ℝ))) : ℂ)‖ ≤
      (n : ℝ) ^ (1 / 2 : ℝ) *
        (2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
          Real.besselI ((k : ℝ) / 2) xSec) := by
    have hterm : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p),
        ‖(sumB (β₁ : ℤ) c₁ p k (-n) 0 / (p : ℂ)) *
          (Real.besselI ((k : ℝ) / 2)
            (Real.pi * Real.sqrt ((k : ℝ) * X) / (6 * (p : ℝ))) : ℂ)‖ ≤
          2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
            Real.besselI ((k : ℝ) / 2) xSec := fun p hp ↦ by
      have hp_mem := Finset.mem_filter.mp hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have harg_pos : 0 < Real.pi * Real.sqrt ((k : ℝ) * X) / (6 * (p : ℝ)) := by
        have : (0 : ℝ) < (k : ℝ) := by positivity
        positivity
      have hIb := hI_mono (Set.mem_Ioi.mpr harg_pos) (Set.mem_Ioi.mpr hxSec_pos)
        (sigmaOne_besselArg_le_sec hc₁_ge3 hp_mem.2 hp1 hk12 hn)
      have hIp_nn : 0 ≤ Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt ((k : ℝ) * X) / (6 * (p : ℝ))) :=
        (Real.besselI_pos (neg_one_lt_half_nat k) harg_pos).le
      have hB := norm_sumB_le_aux k (-n) 0 hc₁_odd hβ₁_pos hβ₁_lt hcop hp1 hp_mem.2
      have hBdiv : ‖sumB (β₁ : ℤ) c₁ p k (-n) 0 / (p : ℂ)‖ ≤
          2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp_pos]
        calc _ ≤ 2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
                (Real.pi * (1 - Real.pi ^ 2 / 24)) := hB.trans (by gcongr)
          _ = _ := by ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIp_nn]
      exact mul_le_mul hBdiv hIb hIp_nn (by positivity)
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p),
            (2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
              Real.besselI ((k : ℝ) / 2) xSec) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p)).card : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_filter_Icc_sqrt_le n _) (by positivity)
  have hroot_bd : ‖rootSigmaOneMain k β₁ c₁ n‖ ≤
      2 * Real.pi * ((k : ℝ) ^ ((k : ℝ) / 4) / X ^ ((k : ℝ) / 4)) *
        ((n : ℝ) ^ (1 / 2 : ℝ) *
          (2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
            Real.besselI ((k : ℝ) / 2) xSec)) := by
    rw [rootSigmaOneMain_eq_besselSum hk12 hn, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.div_rpow (Nat.cast_nonneg k) hX_pos.le]
    exact mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  rw [diffSigmaOneBeta_def, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (c : ℝ)),
    repairedTildeT0_def]
  have hρ := abs_rhoCoeff_le_two a b c β
  have h1 : (2 / (c : ℝ)) * |rhoCoeff a b c β| * |(rootSigmaOneMain k β₁ c₁ n).re| ≤
      (2 / (c : ℝ)) * 2 * (2 * Real.pi * ((k : ℝ) ^ ((k : ℝ) / 4) / X ^ ((k : ℝ) / 4)) *
        ((n : ℝ) ^ (1 / 2 : ℝ) *
          (2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
            Real.besselI ((k : ℝ) / 2) xSec))) := by
    gcongr; exact (Complex.abs_re_le_norm _).trans hroot_bd
  refine h1.trans_eq ?_
  dsimp [X, xSec]
  field_simp [(by positivity : (c : ℝ) ≠ 0), (by positivity : X ^ ((k : ℝ) / 4) ≠ 0),
    one_sub_pi_sq_div_24_pos.ne', Real.pi_ne_zero]
  ring

private lemma abs_besselBranchTerm_le {β₁ c₁ c p k n : ℕ} {δ : ℝ} {m : ℤ}
    (hδ0 : 0 < δ) (hδ_le : δ ≤ deltaZero c k) (hp1 : 1 ≤ p) (hk12 : k ≤ 12) (hn : 1 ≤ n)
    (hδsec : 0 < deltaSec c k)
    (harg_le : Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
      Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) :
    |δ ^ ((k : ℝ) / 4) * ((sumD (β₁ : ℤ) c₁ p k (-n) m).re / (p : ℝ)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3))| ≤
      deltaZero c k ^ ((k : ℝ) / 4) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by
  have hX_pos : 0 < 24 * (n : ℝ) - (k : ℝ) := twentyFour_mul_sub_pos hk12 hn
  have hδz_nn : 0 ≤ deltaZero c k := hδ0.le.trans hδ_le
  have harg_pos : 0 < Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
    positivity
  have hsec_pos : 0 < Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
    positivity
  have hI_mono := (strictMonoOn_besselI (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)).monotoneOn
  have hIb := hI_mono (Set.mem_Ioi.mpr harg_pos) (Set.mem_Ioi.mpr hsec_pos) harg_le
  have hIp_nn : 0 ≤ Real.besselI ((k : ℝ) / 2)
      (Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3)) :=
    (Real.besselI_pos (neg_one_lt_half_nat k) harg_pos).le
  have hD := norm_sumD_div_le (β₁ : ℤ) c₁ p k (-n) m hp1
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hδ0.le _), abs_of_nonneg hIp_nn]
  calc δ ^ ((k : ℝ) / 4) * |(sumD (β₁ : ℤ) c₁ p k (-n) m).re / (p : ℝ)| *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3))
      ≤ deltaZero c k ^ ((k : ℝ) / 4) * 1 *
          Real.besselI ((k : ℝ) / 2)
            (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by gcongr
    _ = _ := by rw [mul_one]

private lemma abs_sum_besselBranch_inner_le {β₁ c₁ c p k n : ℕ} {S : Finset ℕ}
    {δfn : ℤ → ℕ → ℕ → ℕ → ℕ → ℝ} {mfn : ℤ → ℕ → ℕ → ℕ → ℤ}
    (hp1 : 1 ≤ p) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hδ0 : 0 < deltaZero c k)
    (hδsec : 0 < deltaSec c k) (hcard : S.card ≤ k * c + 1)
    (hS : ∀ r ∈ S, 0 < δfn (β₁ : ℤ) c₁ p r k ∧ δfn (β₁ : ℤ) c₁ p r k ≤ deltaZero c k ∧
      Real.pi / (p : ℝ) *
          Real.sqrt (2 * δfn (β₁ : ℤ) c₁ p r k * (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
        Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) :
    |∑ r ∈ S, δfn (β₁ : ℤ) c₁ p r k ^ ((k : ℝ) / 4) *
        ((sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r)).re / (p : ℝ)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi / (p : ℝ) *
            Real.sqrt (2 * δfn (β₁ : ℤ) c₁ p r k * (24 * (n : ℝ) - (k : ℝ)) / 3))| ≤
      ((k * c + 1 : ℕ) : ℝ) * (deltaZero c k ^ ((k : ℝ) / 4) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3))) := by
  have hX_pos := twentyFour_mul_sub_pos hk12 hn
  have hI_nn := (Real.besselI_pos (neg_one_lt_half_nat k)
    (by positivity : 0 < Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3))).le
  calc _ ≤ ∑ r ∈ S, |δfn (β₁ : ℤ) c₁ p r k ^ ((k : ℝ) / 4) *
          ((sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r)).re / (p : ℝ)) *
          Real.besselI ((k : ℝ) / 2) (Real.pi / (p : ℝ) *
            Real.sqrt (2 * δfn (β₁ : ℤ) c₁ p r k * (24 * (n : ℝ) - (k : ℝ)) / 3))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, (deltaZero c k ^ ((k : ℝ) / 4) *
          Real.besselI ((k : ℝ) / 2)
            (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3))) :=
        Finset.sum_le_sum fun r hr ↦ by
          obtain ⟨hpos, hle, harg⟩ := hS r hr
          exact abs_besselBranchTerm_le hpos hle hp1 hk12 hn hδsec harg
    _ = (S.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private lemma abs_diffSigmaTwoBetaBranch_le_aux {a b : ℤ} {c k β n : ℕ}
    (hc_odd : Odd c) (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3))
    (hβ1 : 1 ≤ β) (hβc : β ≤ (c - 1) / 2) (hn : 1 ≤ n)
    (δfn : ℤ → ℕ → ℕ → ℕ → ℕ → ℝ) (mfn : ℤ → ℕ → ℕ → ℕ → ℤ)
    (hbound : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ (c / Nat.gcd β c) ∣ p),
      ∀ r ∈ (Finset.range (k * (c / Nat.gcd β c) + 1)).filter
          (fun r ↦ 0 < δfn ((β / Nat.gcd β c : ℕ) : ℤ) (c / Nat.gcd β c) p r k),
        δfn ((β / Nat.gcd β c : ℕ) : ℤ) (c / Nat.gcd β c) p r k ≤ deltaZero c k ∧
          Real.pi / (p : ℝ) * Real.sqrt (2 *
              δfn ((β / Nat.gcd β c : ℕ) : ℤ) (c / Nat.gcd β c) p r k *
              (24 * (n : ℝ) - (k : ℝ)) / 3) ≤
            Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) :
    |diffSigmaTwoBetaBranch k a b c β n δfn mfn| ≤ repairedTildeBranch k c n := by
  obtain ⟨hc3, _, hk12, hck0⟩ := hck_props hc_odd hck
  have hδ0_pos : 0 < deltaZero c k := deltaZero_pos hck0
  have hδsec_pos : 0 < deltaSec c k := deltaSec_pos hck0
  obtain ⟨_, _, _, _, _, _, _, hc₁_le, _⟩ := reduced_beta_props hc_odd hβ1 hβc
  set β₁ := β / Nat.gcd β c; set c₁ := c / Nat.gcd β c
  set X : ℝ := 24 * (n : ℝ) - (k : ℝ)
  have hX_pos : 0 < X := twentyFour_mul_sub_pos hk12 hn
  set B : ℝ := deltaZero c k ^ ((k : ℝ) / 4) *
    Real.besselI ((k : ℝ) / 2) (Real.pi * Real.sqrt (2 * deltaSec c k * X / 3))
  have hB_nn : 0 ≤ B := by
    have hI := Real.besselI_pos (neg_one_lt_half_nat k)
      (by positivity : 0 < Real.pi * Real.sqrt (2 * deltaSec c k * X / 3))
    dsimp [B]; positivity
  have hsum_bd : |∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
        ∑ r ∈ (Finset.range (k * c₁ + 1)).filter (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k),
          δfn (β₁ : ℤ) c₁ p r k ^ ((k : ℝ) / 4) *
            ((sumD (β₁ : ℤ) c₁ p k (-n) (mfn (β₁ : ℤ) c₁ p r)).re / (p : ℝ)) *
            Real.besselI ((k : ℝ) / 2)
              (Real.pi / (p : ℝ) * Real.sqrt (2 * δfn (β₁ : ℤ) c₁ p r k * X / 3))| ≤
      (n : ℝ) ^ (1 / 2 : ℝ) * (((k * c + 1 : ℕ) : ℝ) * B) := by
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
            (((k * c + 1 : ℕ) : ℝ) * B) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ by
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have hcard : ((Finset.range (k * c₁ + 1)).filter
                (fun r ↦ 0 < δfn (β₁ : ℤ) c₁ p r k)).card ≤ k * c + 1 :=
              ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)).trans
                (Nat.add_le_add_right (Nat.mul_le_mul_left k hc₁_le) 1)
            exact abs_sum_besselBranch_inner_le hp1 hk12 hn hδ0_pos hδsec_pos hcard
              fun r hr ↦ ⟨(Finset.mem_filter.mp hr).2, (hbound p hp r hr).1, (hbound p hp r hr).2⟩)
      _ = (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)).card : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_filter_Icc_sqrt_le n _) (by positivity)
  rw [diffSigmaTwoBetaBranch_eq_besselSum hk12 hn δfn mfn, repairedTildeBranch_def]
  have hρ := abs_rhoCoeff_le_two a b c β
  have hsin := Real.abs_sin_le_one (Real.pi * (β₁ : ℝ) / (c₁ : ℝ))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (c : ℝ)),
    abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi),
    abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
  calc _ ≤ (2 / (c : ℝ)) * 2 * (4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * 1 / X ^ ((k : ℝ) / 4)) *
        ((n : ℝ) ^ (1 / 2 : ℝ) * (((k * c + 1 : ℕ) : ℝ) * B)) := by gcongr
    _ = _ := by dsimp [B, X]; ring

/-- Repaired Lemma `\ref{b-main}` bound on `|T_\beta^+(a, b, c; n)|` (`L868`) for
`2 ≤ \beta ≤ (c - 1) / 2`. -/
theorem abs_diffSigmaTwoBetaPlus_le {a b : ℤ} {c k β n : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) (hβ2 : 2 ≤ β) (hβc : β ≤ (c - 1) / 2)
    (hn : 1 ≤ n) :
    |diffSigmaTwoBetaPlus k a b c β n| ≤ repairedTildeBranch k c n := by
  obtain ⟨_, _, hk12, _⟩ := hck_props hc_odd hck
  rw [diffSigmaTwoBetaPlus_def]
  refine abs_diffSigmaTwoBetaBranch_le_aux hc_odd hck (by omega) hβc hn deltaPlus mPlus ?_
  intro p hp r _
  obtain ⟨_, _, _, _, hcop, _, hc₁_ge3, hc₁_le, _⟩ := reduced_beta_props hc_odd (by omega) hβc
  set β₁ := β / Nat.gcd β c; set c₁ := c / Nat.gcd β c
  have hp_mem := Finset.mem_filter.mp hp
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
  obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt (by omega : 0 < c₁) hp_mem.2
    (by simpa using hcop.gcd_eq_one : Int.gcd (β₁ : ℤ) c₁ = 1)
  have hδ_le : deltaPlus (β₁ : ℤ) c₁ p r k ≤ deltaZero c k :=
    (deltaPlus_le_deltaZero hl_pos hl_lt (reducedC1_pos_and_le (by omega)).2).trans
      (deltaZero_mono_c hc₁_ge3 hc₁_le)
  refine ⟨hδ_le, ?_⟩
  by_cases hp_eq : p = 1
  · subst hp_eq
    have hX := (twentyFour_mul_sub_pos hk12 hn).le
    have hδ_sec : deltaPlus (β₁ : ℤ) c₁ 1 r k ≤ deltaSec c k := by
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · exact deltaPlus_p1_r0_ge2_le_deltaSec hc_odd hβ2 hβc
      · exact deltaPlus_p1_rge1_le_deltaSec hc_odd (by omega) hβc hr1
    rw [Nat.cast_one, div_one]; gcongr
  · exact sigmaTwo_pge2_besselArg_le_sec (by omega) hδ_le hk12 hn

/-- Repaired Lemma `\ref{b-main}` bound on `|T_\beta^-(a, b, c; n)|` (`L868`, `L875`) for all
`1 ≤ \beta ≤ (c - 1) / 2`. -/
theorem abs_diffSigmaTwoBetaMinus_le {a b : ℤ} {c k β n : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) (hβ1 : 1 ≤ β) (hβc : β ≤ (c - 1) / 2)
    (hn : 1 ≤ n) :
    |diffSigmaTwoBetaMinus k a b c β n| ≤ repairedTildeBranch k c n := by
  obtain ⟨_, _, hk12, _⟩ := hck_props hc_odd hck
  rw [diffSigmaTwoBetaMinus_def]
  refine abs_diffSigmaTwoBetaBranch_le_aux hc_odd hck hβ1 hβc hn deltaMinus mMinus ?_
  intro p hp r _
  obtain ⟨_, _, _, _, hcop, _, hc₁_ge3, hc₁_le, _⟩ := reduced_beta_props hc_odd hβ1 hβc
  set β₁ := β / Nat.gcd β c; set c₁ := c / Nat.gcd β c
  have hp_mem := Finset.mem_filter.mp hp
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
  obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt (by omega : 0 < c₁) hp_mem.2
    (by simpa using hcop.gcd_eq_one : Int.gcd (β₁ : ℤ) c₁ = 1)
  have hδ_le : deltaMinus (β₁ : ℤ) c₁ p r k ≤ deltaZero c k :=
    (deltaMinus_lt_deltaZero hl_pos hl_lt (reducedC1_pos_and_le (by omega)).2).le.trans
      (deltaZero_mono_c hc₁_ge3 hc₁_le)
  refine ⟨hδ_le, ?_⟩
  by_cases hp_eq : p = 1
  · subst hp_eq
    have hX := (twentyFour_mul_sub_pos hk12 hn).le
    have hδ_sec : deltaMinus (β₁ : ℤ) c₁ 1 r k ≤ deltaSec c k :=
      deltaMinus_p1_le_deltaSec hc_odd hβ1 hβc
    rw [Nat.cast_one, div_one]; gcongr
  · exact sigmaTwo_pge2_besselArg_le_sec (by omega) hδ_le hk12 hn

/-- Repaired Lemma `\ref{b-main}` bound on `|T_1^+(a, b, c; n) - T_1|` (`L871`). -/
theorem abs_diffSigmaTwoBetaPlus_one_sub_diffMainT1_le {a b : ℤ} {c k n : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) (hn : 1 ≤ n) :
    |diffSigmaTwoBetaPlus k a b c 1 n - diffMainT1 k a b c n| ≤ repairedTildeBranch k c n := by
  obtain ⟨hc3, _, hk12, hck0⟩ := hck_props hc_odd hck
  have hδ0_pos : 0 < deltaZero c k := deltaZero_pos hck0
  have hδsec_pos : 0 < deltaSec c k := deltaSec_pos hck0
  set X : ℝ := 24 * (n : ℝ) - (k : ℝ)
  have hX_pos : 0 < X := twentyFour_mul_sub_pos hk12 hn
  set B : ℝ := deltaZero c k ^ ((k : ℝ) / 4) *
    Real.besselI ((k : ℝ) / 2) (Real.pi * Real.sqrt (2 * deltaSec c k * X / 3))
  have hB_nn : 0 ≤ B := by
    have hI := Real.besselI_pos (neg_one_lt_half_nat k)
      (by positivity : 0 < Real.pi * Real.sqrt (2 * deltaSec c k * X / 3))
    dsimp [B]; positivity
  set P₀ : Finset ℕ := (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p)
  have hp1_mem : 1 ∈ P₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.sqrt_pos.mpr hn⟩, fun hdvd ↦ ?_⟩
    have := Nat.le_of_dvd zero_lt_one hdvd; omega
  have hsum1 := abs_sum_besselBranch_inner_le (β₁ := 1) (c₁ := c) (c := c) (p := 1) (k := k)
    (n := n) (S := ((Finset.range (k * c + 1)).filter
      (fun r ↦ 0 < deltaPlus (1 : ℤ) c 1 r k)).erase 0) (δfn := deltaPlus) (mfn := mPlus)
    le_rfl hk12 hn hδ0_pos hδsec_pos
    ((Finset.card_le_card (Finset.erase_subset _ _)).trans
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)))
    fun r hr ↦ by
      have hr_ne : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hδ_sec : deltaPlus (1 : ℤ) c 1 r k ≤ deltaSec c k := by
        simpa [Nat.gcd_one_left] using
          deltaPlus_p1_rge1_le_deltaSec (β := 1) (c := c) (r := r) (k := k)
            hc_odd le_rfl (by omega) (by omega)
      simp only [Nat.cast_one]
      refine ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2,
        hδ_sec.trans (deltaSec_lt_deltaZero hc_odd hck).le, ?_⟩
      rw [div_one]; gcongr
  have hsum2 : |∑ p ∈ P₀.erase 1,
        ∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (1 : ℤ) c p r k),
          deltaPlus (1 : ℤ) c p r k ^ ((k : ℝ) / 4) *
            ((sumD (1 : ℤ) c p k (-n) (mPlus (1 : ℤ) c p r)).re / (p : ℝ)) *
            Real.besselI ((k : ℝ) / 2)
              (Real.pi / (p : ℝ) * Real.sqrt (2 * deltaPlus (1 : ℤ) c p r k * X / 3))| ≤
      ((P₀.erase 1).card : ℝ) * (((k * c + 1 : ℕ) : ℝ) * B) := by
    calc _ ≤ ∑ _p ∈ P₀.erase 1, (((k * c + 1 : ℕ) : ℝ) * B) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ by
            have hp_ne : p ≠ 1 := (Finset.mem_erase.mp hp).1
            have hp_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
            obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt (by omega : 0 < c) hp_mem.2
              (by simp : Int.gcd (1 : ℤ) c = 1)
            exact abs_sum_besselBranch_inner_le hp1 hk12 hn hδ0_pos hδsec_pos
              ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)) fun r hr ↦ by
                have hδ_le : deltaPlus (1 : ℤ) c p r k ≤ deltaZero c k :=
                  deltaPlus_le_deltaZero hl_pos hl_lt (reducedC1_pos_and_le (by omega)).2
                exact ⟨(Finset.mem_filter.mp hr).2, hδ_le,
                  sigmaTwo_pge2_besselArg_le_sec (c := c) (by omega : 2 ≤ p) hδ_le hk12 hn⟩)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_tot : 1 + ((P₀.erase 1).card : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hR : 1 + ((P₀.erase 1).card : ℝ) = (P₀.card : ℝ) := by
      exact_mod_cast (by rw [add_comm, Finset.card_erase_add_one hp1_mem])
    rw [hR]; exact card_filter_Icc_sqrt_le n _
  have hcomb : |∑ r ∈ ((Finset.range (k * c + 1)).filter
        (fun r ↦ 0 < deltaPlus (1 : ℤ) c 1 r k)).erase 0,
      deltaPlus (1 : ℤ) c 1 r k ^ ((k : ℝ) / 4) *
        ((sumD (1 : ℤ) c 1 k (-n) (mPlus (1 : ℤ) c 1 r)).re / ((1 : ℕ) : ℝ)) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi / ((1 : ℕ) : ℝ) * Real.sqrt (2 * deltaPlus (1 : ℤ) c 1 r k * X / 3)) +
      ∑ p ∈ P₀.erase 1,
        ∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (1 : ℤ) c p r k),
          deltaPlus (1 : ℤ) c p r k ^ ((k : ℝ) / 4) *
            ((sumD (1 : ℤ) c p k (-n) (mPlus (1 : ℤ) c p r)).re / (p : ℝ)) *
            Real.besselI ((k : ℝ) / 2)
              (Real.pi / (p : ℝ) * Real.sqrt (2 * deltaPlus (1 : ℤ) c p r k * X / 3))| ≤
      (n : ℝ) ^ (1 / 2 : ℝ) * (((k * c + 1 : ℕ) : ℝ) * B) := by
    calc _ ≤ ((k * c + 1 : ℕ) : ℝ) * B + ((P₀.erase 1).card : ℝ) * (((k * c + 1 : ℕ) : ℝ) * B) :=
          (abs_add_le _ _).trans (add_le_add hsum1 hsum2)
      _ = (1 + ((P₀.erase 1).card : ℝ)) * (((k * c + 1 : ℕ) : ℝ) * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_tot (by positivity)
  rw [diffSigmaTwoBetaPlus_one_sub_diffMainT1 hc3 hk12 hn hδ0_pos, repairedTildeBranch_def]
  have hρ := abs_rhoCoeff_le_two a b c 1
  have hsin := Real.abs_sin_le_one (Real.pi * (1 : ℝ) / (c : ℝ))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (c : ℝ)),
    abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi),
    abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
  calc _ ≤ (2 / (c : ℝ)) * 2 * (4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * 1 / X ^ ((k : ℝ) / 4)) *
        ((n : ℝ) ^ (1 / 2 : ℝ) * (((k * c + 1 : ℕ) : ℝ) * B)) := by gcongr
    _ = _ := by dsimp [B, X]; ring

/-- Combined coefficient on the secondary `deltaSec` Bessel bound in `repaired_b_main`. -/
noncomputable def secCoeff (c k : ℕ) : ℝ :=
  ((c : ℝ) / 2) *
    (16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
        ((c : ℝ) * (1 - Real.pi ^ 2 / 24)) +
      32 * ((k * c + 1 : ℕ) : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
        deltaZero c k ^ ((k : ℝ) / 4) / (c : ℝ))

/-- Definitional unfolding of `secCoeff`. -/
theorem secCoeff_def (c k : ℕ) :
    secCoeff c k =
      ((c : ℝ) / 2) *
        (16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
            ((c : ℝ) * (1 - Real.pi ^ 2 / 24)) +
          32 * ((k * c + 1 : ℕ) : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
            deltaZero c k ^ ((k : ℝ) / 4) / (c : ℝ)) := by rfl

/-- Positivity of `secCoeff c k` for `3 ≤ c`, `1 ≤ k`, and `0 < deltaZero c k`. -/
theorem secCoeff_pos {c k : ℕ} (hc3 : 3 ≤ c) (hk1 : 1 ≤ k) (hδ0 : 0 < deltaZero c k) :
    0 < secCoeff c k := by
  rw [secCoeff_def]
  have hlog := one_add_log_half_sub_nonneg hc3
  have hden := one_sub_pi_sq_div_24_pos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have ht1 : 0 ≤ 16 * (k : ℝ) ^ ((k : ℝ) / 4) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
      ((c : ℝ) * (1 - Real.pi ^ 2 / 24)) := by positivity
  have ht2 : 0 < 32 * ((k * c + 1 : ℕ) : ℝ) * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
      deltaZero c k ^ ((k : ℝ) / 4) / (c : ℝ) := by positivity
  positivity

/-- Combined coefficient on the polynomial circle-method error `n ^ ((4 - k) / 8)` in
`repaired_b_main`, built from `explicitErrT4`–`explicitErrT9` evaluated at `n = 1`. -/
noncomputable def errCoeff (c k : ℕ) : ℝ :=
  2 * (explicitErrT4 k c 1 + explicitErrT5 k c 1 + explicitErrT6 k c 1 +
    explicitErrT7 k c 1 + explicitErrT8 k c 1 + explicitErrT9 k c 1)

/-- Definitional unfolding of `errCoeff`. -/
theorem errCoeff_def (c k : ℕ) :
    errCoeff c k =
      2 * (explicitErrT4 k c 1 + explicitErrT5 k c 1 + explicitErrT6 k c 1 +
        explicitErrT7 k c 1 + explicitErrT8 k c 1 + explicitErrT9 k c 1) := by rfl

private lemma one_sub_exp_neg_div_pos {a : ℝ} {c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    0 < 1 - Real.exp (-a / (c : ℝ)) := by
  have : Real.exp (-a / (c : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  linarith

private lemma one_sub_exp_neg_div_antitone {a : ℝ} {c₁ c : ℕ} (ha : 0 < a)
    (hc₁ : 1 ≤ c₁) (hle : c₁ ≤ c) :
    1 - Real.exp (-a / (c : ℝ)) ≤ 1 - Real.exp (-a / (c₁ : ℝ)) := by
  have hleR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
  have hdiv : a / (c : ℝ) ≤ a / (c₁ : ℝ) := div_le_div_of_nonneg_left ha.le (by positivity) hleR
  linarith [Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith : -a / (c₁ : ℝ) ≤ -a / (c : ℝ))]

private lemma errFuncGen_mono_c {k c₁ c : ℕ} (hc₁ : 3 ≤ c₁) (hle : c₁ ≤ c) :
    errFuncGen k c₁ ≤ errFuncGen k c := by
  have hδ := deltaZero_mono_c (k := k) hc₁ hle
  have hc1 := constC1_nonneg k; have hc2 := constC2_nonneg; have hc3 := constC3_nonneg
  have hden_pos := one_sub_exp_neg_div_pos Real.pi_pos (by omega : 0 < c)
  have hden_le := one_sub_exp_neg_div_antitone Real.pi_pos (by omega) hle
  rw [errFuncGen_def, errFuncGen_def]; gcongr

private lemma explicitErrSum_le_errCoeff_div_two {k c₁ c n : ℕ} (hk1 : 1 ≤ k)
    (hc₁ : 3 ≤ c₁) (hle : c₁ ≤ c) (hn : 1 ≤ n) :
    explicitErrT4 k c₁ n + explicitErrT5 k c₁ n + explicitErrT6 k c₁ n +
        explicitErrT7 k c₁ n + explicitErrT8 k c₁ n + explicitErrT9 k c₁ n ≤
      (errCoeff c k / 2) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
  have hc3 : 3 ≤ c := hc₁.trans hle
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_le : (n : ℝ) ^ ((2 - (k : ℝ)) / 4) ≤ (n : ℝ) ^ ((4 - (k : ℝ)) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlog_nn := one_add_log_half_sub_nonneg hc₁
  have hlog_nn_c := one_add_log_half_sub_nonneg hc3
  have hlog_le : 1 + Real.log (((c₁ : ℝ) - 1) / 2) ≤ 1 + Real.log (((c : ℝ) - 1) / 2) := by
    have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
    have hleR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
    linarith [Real.log_le_log (by linarith : 0 < ((c₁ : ℝ) - 1) / 2)
      (by linarith : ((c₁ : ℝ) - 1) / 2 ≤ ((c : ℝ) - 1) / 2)]
  have hden_pi : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) :=
    mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hden_2pi : 0 < 1 - Real.exp (-2 * Real.pi / (c : ℝ)) := by
    simpa [neg_mul] using one_sub_exp_neg_div_pos (a := 2 * Real.pi) (c := c) (by positivity)
      (by omega)
  have hden_2pi_le : 1 - Real.exp (-2 * Real.pi / (c : ℝ)) ≤
      1 - Real.exp (-2 * Real.pi / (c₁ : ℝ)) := by
    simpa [neg_mul] using one_sub_exp_neg_div_antitone (a := 2 * Real.pi) (by positivity)
      (by omega) hle
  have hden_2pi_c1 : 0 < 1 - Real.exp (-2 * Real.pi / (c₁ : ℝ)) :=
    lt_of_lt_of_le hden_2pi hden_2pi_le
  have hcos_le : |Real.cos (Real.pi / (c₁ : ℝ))| ≤ |Real.cos (Real.pi / (c : ℝ))| := by
    have hc₁R : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
    have hleR : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
    have ha1 : Real.pi / (c : ℝ) ≤ Real.pi / (c₁ : ℝ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hleR
    have ha2 : Real.pi / (c₁ : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hnn1 : 0 ≤ Real.pi / (c₁ : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.pi / (c : ℝ) := by positivity
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha2⟩),
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha1.trans ha2⟩)]
    exact Real.antitoneOn_cos ⟨hnn2, ha1.trans (ha2.trans (by linarith [Real.pi_pos]))⟩
      ⟨hnn1, ha2.trans (by linarith [Real.pi_pos])⟩ ha1
  have hδ_le := deltaZero_mono_c (k := k) hc₁ hle
  have herr_nn := errFuncGen_nonneg (k := k) (by omega : 0 < c₁)
  have herr_le := errFuncGen_mono_c (k := k) hc₁ hle
  have hc1 := constC1_nonneg k; have hc2 := constC2_nonneg
  have hCk_nn : 0 ≤ (2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
      (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ) := by positivity
  have hT4 : explicitErrT4 k c₁ n ≤ explicitErrT4 k c 1 * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    rw [explicitErrT4_def, explicitErrT4_def, Nat.cast_one, Real.one_rpow, mul_one]
    calc _ ≤ (2 : ℝ) ^ (((k : ℝ) + 6) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
            (n : ℝ) ^ ((4 - (k : ℝ)) / 8) *
            (constC1 k + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 k) * constC2) *
            (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by gcongr
      _ = _ := by ring
  have hT5 : explicitErrT5 k c₁ n ≤ explicitErrT5 k c 1 * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    rw [explicitErrT5_def, explicitErrT5_def, Nat.cast_one, Real.one_rpow, mul_one]
    calc _ ≤ 8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
            (n : ℝ) ^ ((4 - (k : ℝ)) / 8) * errFuncGen k c := by gcongr
      _ = _ := by ring
  have hT6 : explicitErrT6 k c₁ n ≤ explicitErrT6 k c 1 * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    rw [explicitErrT6_def, explicitErrT6_def, Nat.cast_one, Real.one_rpow, mul_one]
    calc _ ≤ 8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
            (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) /
            (Real.pi * (1 - Real.pi ^ 2 / 24)) := by gcongr
      _ = _ := by ring
  have hT7 : explicitErrT7 k c₁ n ≤ explicitErrT7 k c 1 * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    rw [explicitErrT7_def, explicitErrT7_def, Nat.cast_one, Real.one_rpow, mul_one]
    calc _ ≤ 16 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
            (n : ℝ) ^ ((4 - (k : ℝ)) / 8) *
            (Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) := by
          gcongr
      _ = _ := by ring
  have hT8 : explicitErrT8 k c₁ n ≤ explicitErrT8 k c 1 * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    rw [explicitErrT8_def, explicitErrT8_def, Nat.cast_one, Real.one_rpow, mul_one]
    calc _ ≤ 4 * ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
              (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
            (1 + Real.log (((c : ℝ) - 1) / 2)) *
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
            (n : ℝ) ^ ((4 - (k : ℝ)) / 8) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by gcongr
      _ = _ := by ring
  have hT9 : explicitErrT9 k c₁ n ≤ explicitErrT9 k c 1 * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    rw [explicitErrT9_def, explicitErrT9_def, Nat.cast_one, Real.one_rpow, mul_one]
    calc _ ≤ 8 * ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
              (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
            (Real.exp (2 * Real.pi + 2 * Real.pi * deltaZero c k) *
              (n : ℝ) ^ ((4 - (k : ℝ)) / 8) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) := by gcongr
      _ = _ := by ring
  rw [errCoeff_def]; linarith

/-- Nonnegativity of `errCoeff c k` for `3 ≤ c` and `1 ≤ k`. -/
theorem errCoeff_nonneg {c k : ℕ} (hc3 : 3 ≤ c) (hk1 : 1 ≤ k) : 0 ≤ errCoeff c k := by
  have hlog := one_add_log_half_sub_nonneg hc3
  have hden := mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hden2 : 0 < 1 - Real.exp (-2 * Real.pi / (c : ℝ)) := by
    simpa [neg_mul] using one_sub_exp_neg_div_pos (a := 2 * Real.pi) (c := c) (by positivity)
      (by omega)
  have hc1 := constC1_nonneg k; have hc2 := constC2_nonneg
  have herr := errFuncGen_nonneg (k := k) (by omega : 0 < c)
  rw [errCoeff_def, explicitErrT4_def, explicitErrT5_def, explicitErrT6_def,
    explicitErrT7_def, explicitErrT8_def, explicitErrT9_def]
  positivity

/-- Repaired Lemma `\ref{b-main}` (`L861–879`, `L1184`): explicit constructive upper bound on
`|(M_k(a, c; n) - M_k(b, c; n)) - T_1|` in terms of the strictly smaller secondary Bessel exponent
`deltaSec c k < deltaZero c k` and the polynomial error `errCoeff c k * n ^ ((4 - k) / 8)`. -/
theorem repaired_b_main {a b : ℤ} {c k n : ℕ} (hc_odd : Odd c)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)) (hn : 1 ≤ n) :
    |((kCrankModCount k a c n : ℝ) - (kCrankModCount k b c n : ℝ)) - diffMainT1 k a b c n| ≤
      secCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) / (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) *
          Real.besselI ((k : ℝ) / 2)
            (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) +
        errCoeff c k * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
  obtain ⟨hc3, hk3, hk12, hck0⟩ := hck_props hc_odd hck
  have h1_mem : 1 ∈ Finset.Icc 1 ((c - 1) / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hcard_half : ((Finset.Icc 1 ((c - 1) / 2)).card : ℝ) ≤ (c : ℝ) / 2 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hR : 2 * (((c - 1) / 2 : ℕ) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast (by omega : 2 * ((c - 1) / 2) ≤ c)
    linarith
  let errF : ℕ → ℝ := fun β ↦
    let β₁ := β / Nat.gcd β c; let c₁ := c / Nat.gcd β c
    rhoCoeff a b c β *
      (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n +
        crankS2Tail k β₁ c₁ n + crankHatS1Err k β₁ c₁ n + crankHatS2Err k β₁ c₁ n).re
  set s1 : ℝ := diffSigmaOneBeta k a b c 1 n +
    (diffSigmaTwoBetaPlus k a b c 1 n - diffMainT1 k a b c n) + diffSigmaTwoBetaMinus k a b c 1 n
  set sRest : ℝ := ∑ β ∈ (Finset.Icc 1 ((c - 1) / 2)).erase 1,
    (diffSigmaOneBeta k a b c β n + diffSigmaTwoBetaPlus k a b c β n +
      diffSigmaTwoBetaMinus k a b c β n)
  set sErr : ℝ := (2 / (c : ℝ)) * ∑ β ∈ Finset.Icc 1 ((c - 1) / 2), errF β
  have hsplit : ((kCrankModCount k a c n : ℝ) - (kCrankModCount k b c n : ℝ)) -
      diffMainT1 k a b c n = s1 + sRest + sErr := by
    have hdec := kCrankModCount_sub_eq_decomp k a b hc_odd hc3 hn
    rw [Int.cast_sub] at hdec
    rw [hdec, ← Finset.add_sum_erase _ _ h1_mem]; dsimp [s1, sRest, sErr, errF]; ring
  set M_sec : ℝ := repairedTildeT0 k c n + 2 * repairedTildeBranch k c n
  have hX_pos := twentyFour_mul_sub_pos hk12 hn
  have hM_eq : ((c : ℝ) / 2) * M_sec =
      secCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) / (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by
    dsimp [M_sec]; rw [repairedTildeT0_def, repairedTildeBranch_def, secCoeff_def]
    field_simp [(by positivity : (c : ℝ) ≠ 0),
      (by positivity : (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) ≠ 0),
      one_sub_pi_sq_div_24_pos.ne']
    ring
  have hM_nn : 0 ≤ M_sec := by
    have hsc := secCoeff_pos hc3 (by omega) (deltaZero_pos hck0)
    have hδsec := deltaSec_pos hck0
    have hI := Real.besselI_pos (neg_one_lt_half_nat k)
      (by positivity : 0 < Real.pi * Real.sqrt (2 * deltaSec c k * (24 * (n : ℝ) - (k : ℝ)) / 3))
    exact nonneg_of_mul_nonneg_right (by rw [hM_eq]; positivity)
      (by positivity : (0 : ℝ) < (c : ℝ) / 2)
  have hbeta1 : |s1| ≤ M_sec := by
    have h1 := abs_diffSigmaOneBeta_le (a := a) (b := b) hc_odd hck le_rfl (by omega) hn
    have h2 := abs_diffSigmaTwoBetaPlus_one_sub_diffMainT1_le (a := a) (b := b) hc_odd hck hn
    have h3 := abs_diffSigmaTwoBetaMinus_le (a := a) (b := b) hc_odd hck le_rfl (by omega) hn
    dsimp [s1, M_sec]
    linarith [abs_add_le (diffSigmaOneBeta k a b c 1 n +
        (diffSigmaTwoBetaPlus k a b c 1 n - diffMainT1 k a b c n))
        (diffSigmaTwoBetaMinus k a b c 1 n),
      abs_add_le (diffSigmaOneBeta k a b c 1 n)
        (diffSigmaTwoBetaPlus k a b c 1 n - diffMainT1 k a b c n)]
  have hbeta_rest : |sRest| ≤ (((Finset.Icc 1 ((c - 1) / 2)).erase 1).card : ℝ) * M_sec := by
    calc |sRest| ≤ ∑ _β ∈ (Finset.Icc 1 ((c - 1) / 2)).erase 1, M_sec :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ ↦ by
            have hne : β ≠ 1 := (Finset.mem_erase.mp hβ).1
            have hmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hβ)
            have h1 := abs_diffSigmaOneBeta_le (a := a) (b := b) hc_odd hck hmem.1 hmem.2 hn
            have h2 := abs_diffSigmaTwoBetaPlus_le (a := a) (b := b) hc_odd hck (by omega) hmem.2 hn
            have h3 := abs_diffSigmaTwoBetaMinus_le (a := a) (b := b) hc_odd hck hmem.1 hmem.2 hn
            dsimp [M_sec]
            linarith [abs_add_le (diffSigmaOneBeta k a b c β n + diffSigmaTwoBetaPlus k a b c β n)
              (diffSigmaTwoBetaMinus k a b c β n),
              abs_add_le (diffSigmaOneBeta k a b c β n) (diffSigmaTwoBetaPlus k a b c β n)])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmain_sec : |s1| + |sRest| ≤ ((c : ℝ) / 2) * M_sec := by
    have hcard_eq : 1 + (((Finset.Icc 1 ((c - 1) / 2)).erase 1).card : ℝ) =
        ((Finset.Icc 1 ((c - 1) / 2)).card : ℝ) := by
      exact_mod_cast (by rw [add_comm, Finset.card_erase_add_one h1_mem])
    calc |s1| + |sRest| ≤ M_sec + (((Finset.Icc 1 ((c - 1) / 2)).erase 1).card : ℝ) * M_sec :=
          add_le_add hbeta1 hbeta_rest
      _ = ((Finset.Icc 1 ((c - 1) / 2)).card : ℝ) * M_sec := by rw [← hcard_eq]; ring
      _ ≤ ((c : ℝ) / 2) * M_sec := mul_le_mul_of_nonneg_right hcard_half hM_nn
  have herr_bd : |sErr| ≤ errCoeff c k * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
    have herr_nn := errCoeff_nonneg hc3 (by omega : 1 ≤ k)
    have hterm : ∀ β ∈ Finset.Icc 1 ((c - 1) / 2),
        |errF β| ≤ 2 * ((errCoeff c k / 2) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8)) := fun β hβ ↦ by
      have hmem := Finset.mem_Icc.mp hβ
      obtain ⟨_, hβ₁_pos, hβ₁_lt, _, hcop, hc₁_odd, hc₁_ge3, hc₁_le, _⟩ :=
        reduced_beta_props hc_odd hmem.1 hmem.2
      dsimp [errF]; rw [abs_mul]
      set β₁ := β / Nat.gcd β c; set c₁ := c / Nat.gcd β c
      have hsum_norm : |(crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n +
            crankS2Tail k β₁ c₁ n + crankHatS1Err k β₁ c₁ n + crankHatS2Err k β₁ c₁ n).re| ≤
          (errCoeff c k / 2) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        linarith [norm_add_le (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n +
            crankS2Tail k β₁ c₁ n + crankHatS1Err k β₁ c₁ n) (crankHatS2Err k β₁ c₁ n),
          norm_add_le (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n +
            crankS2Tail k β₁ c₁ n) (crankHatS1Err k β₁ c₁ n),
          norm_add_le (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n + crankS1Tail k β₁ c₁ n)
            (crankS2Tail k β₁ c₁ n),
          norm_add_le (crankS2 k β₁ c₁ n + crankTerr k β₁ c₁ n) (crankS1Tail k β₁ c₁ n),
          norm_add_le (crankS2 k β₁ c₁ n) (crankTerr k β₁ c₁ n),
          norm_crankS2_le (by omega) hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop hn,
          norm_crankTerr_le (by omega) hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop hn,
          norm_crankS1Tail_le (by omega) hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop hn,
          norm_crankS2Tail_le (by omega) hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop hn,
          norm_crankHatS1Err_le (by omega) hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop hn,
          norm_crankHatS2Err_le (by omega) hk12 hc₁_odd hβ₁_pos hβ₁_lt hcop hn,
          explicitErrSum_le_errCoeff_div_two (by omega : 1 ≤ k) hc₁_ge3 hc₁_le hn]
      exact mul_le_mul (abs_rhoCoeff_le_two a b c β) hsum_norm (abs_nonneg _) zero_le_two
    dsimp [sErr]; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (c : ℝ))]
    calc _ ≤ (2 / (c : ℝ)) * (((Finset.Icc 1 ((c - 1) / 2)).card : ℝ) *
            (2 * ((errCoeff c k / 2) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8)))) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
      _ ≤ (2 / (c : ℝ)) * (((c : ℝ) / 2) *
            (2 * ((errCoeff c k / 2) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8)))) := by gcongr
      _ = errCoeff c k * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by
          field_simp [(by positivity : (c : ℝ) ≠ 0)]
  rw [hsplit, ← hM_eq]
  linarith [abs_add_le (s1 + sRest) sErr, abs_add_le s1 sRest]

/-! ### 3. Constructive Threshold `thresholdInequalityN` and Theorem `\ref{ineq-M3}` -/

/-- Explicit constructive threshold $N_{a, b, c, k}$ for Theorem `\ref{ineq-M3}` (`L254`, `L258`),
derived from Poisson-integral Bessel bounds on `diffMainT1` and `repaired_b_main`. -/
noncomputable def thresholdInequalityN (a b : ℤ) (c k : ℕ) : ℕ :=
  let α₀ := Real.pi * Real.sqrt (2 * deltaZero c k / 3)
  let α₁ := Real.pi * Real.sqrt (2 * deltaSec c k / 3)
  let η := (α₀ - α₁) / (2 * α₀)
  let γ := (α₀ - α₁) / 2
  let P₀ := rhoCoeff a b c 1 * (8 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
    deltaZero c k ^ ((k : ℝ) / 4) * Real.sin (Real.pi / (c : ℝ)) / (c : ℝ))
  let C_main := P₀ * ((α₀ / 2) ^ ((k : ℝ) / 2) /
    (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) *
    ((η / 2) ^ ((k : ℝ) / 2 + 1 / 2) / 2))
  let C_sec := secCoeff c k * ((α₁ / 2) ^ ((k : ℝ) / 2) /
    (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) * 2)
  max 1 (Nat.floor ((2 * (C_sec + errCoeff c k) / (C_main * γ ^ 2)) ^ 2))

/-- Definitional unfolding of `thresholdInequalityN`. -/
theorem thresholdInequalityN_def (a b : ℤ) (c k : ℕ) :
    thresholdInequalityN a b c k =
      let α₀ := Real.pi * Real.sqrt (2 * deltaZero c k / 3)
      let α₁ := Real.pi * Real.sqrt (2 * deltaSec c k / 3)
      let η := (α₀ - α₁) / (2 * α₀)
      let γ := (α₀ - α₁) / 2
      let P₀ := rhoCoeff a b c 1 * (8 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
        deltaZero c k ^ ((k : ℝ) / 4) * Real.sin (Real.pi / (c : ℝ)) / (c : ℝ))
      let C_main := P₀ * ((α₀ / 2) ^ ((k : ℝ) / 2) /
        (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) *
        ((η / 2) ^ ((k : ℝ) / 2 + 1 / 2) / 2))
      let C_sec := secCoeff c k * ((α₁ / 2) ^ ((k : ℝ) / 2) /
        (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) * 2)
      max 1 (Nat.floor ((2 * (C_sec + errCoeff c k) / (C_main * γ ^ 2)) ^ 2)) := by rfl

/-- General unimodality inequality `M_k(a, c; n) > M_k(b, c; n)` without parity restriction on `k`,
holding for odd `c`, `0 ≤ a < b ≤ (c - 1) / 2`, `(2 ≤ c ∧ 5 ≤ k ≤ 12) ∨ (4 ≤ c ∧ k = 3)`, and
`n > thresholdInequalityN a b c k`. -/
theorem kCrankModCount_gt_of_lt_general {a b : ℤ} {c k : ℕ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ ((c - 1) / 2 : ℕ))
    (hc_odd : Odd c) (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3))
    {n : ℕ} (hn : thresholdInequalityN a b c k < n) :
    kCrankModCount k a c n > kCrankModCount k b c n := by
  obtain ⟨hc3, hk3, hk12, hck0⟩ := hck_props hc_odd hck
  have hδ0_pos : 0 < deltaZero c k := deltaZero_pos hck0
  have hδsec_pos : 0 < deltaSec c k := deltaSec_pos hck0
  have hδ_lt : deltaSec c k < deltaZero c k := deltaSec_lt_deltaZero hc_odd hck
  set α₀ : ℝ := Real.pi * Real.sqrt (2 * deltaZero c k / 3)
  set α₁ : ℝ := Real.pi * Real.sqrt (2 * deltaSec c k / 3)
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; positivity
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hα_lt : α₁ < α₀ := mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)) Real.pi_pos
  set η : ℝ := (α₀ - α₁) / (2 * α₀); set γ : ℝ := (α₀ - α₁) / 2
  have hη0 : 0 < η := div_pos (sub_pos.mpr hα_lt) (by positivity)
  have hη1 : η ≤ 1 := by dsimp [η]; rw [div_le_one (by positivity)]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hρ_pos : 0 < rhoCoeff a b c 1 := rhoCoeff_one_pos hc3 ha hab hbc
  have hsin_pos : 0 < Real.sin (Real.pi / (c : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < c)))
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  set P₀ : ℝ := rhoCoeff a b c 1 * (8 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
    deltaZero c k ^ ((k : ℝ) / 4) * Real.sin (Real.pi / (c : ℝ)) / (c : ℝ))
  set C_main : ℝ := P₀ * ((α₀ / 2) ^ ((k : ℝ) / 2) /
    (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) *
    ((η / 2) ^ ((k : ℝ) / 2 + 1 / 2) / 2))
  set C_sec : ℝ := secCoeff c k * ((α₁ / 2) ^ ((k : ℝ) / 2) /
    (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) * 2)
  have hC_main_pos : 0 < C_main := by dsimp [C_main, P₀]; positivity
  have hC_sec_pos : 0 < C_sec := by
    have hsc := secCoeff_pos hc3 (by omega) hδ0_pos; dsimp [C_sec]; positivity
  have herr_nn : 0 ≤ errCoeff c k := errCoeff_nonneg hc3 (by omega)
  have hn_max : max 1 (Nat.floor ((2 * (C_sec + errCoeff c k) / (C_main * γ ^ 2)) ^ 2)) < n := by
    rwa [thresholdInequalityN_def] at hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_max.le
  have hn_gt : (2 * (C_sec + errCoeff c k) / (C_main * γ ^ 2)) ^ 2 < (n : ℝ) :=
    Nat.lt_of_floor_lt (lt_of_le_of_lt (le_max_right _ _) hn_max)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set X : ℝ := 24 * (n : ℝ) - (k : ℝ)
  have hX_pos : 0 < X := twentyFour_mul_sub_pos hk12 hn1
  set x₀ : ℝ := α₀ * Real.sqrt X; set x₁ : ℝ := α₁ * Real.sqrt X
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hx₀_eq : Real.pi * Real.sqrt (2 * deltaZero c k * X / 3) = x₀ := by
    dsimp [x₀, α₀]
    rw [show 2 * deltaZero c k * X / 3 = (2 * deltaZero c k / 3) * X by ring,
      Real.sqrt_mul (by positivity), mul_assoc]
  have hx₁_eq : Real.pi * Real.sqrt (2 * deltaSec c k * X / 3) = x₁ := by
    dsimp [x₁, α₁]
    rw [show 2 * deltaSec c k * X / 3 = (2 * deltaSec c k / 3) * X by ring,
      Real.sqrt_mul (by positivity), mul_assoc]
  have hx_gap : (1 - η) * x₀ = γ * Real.sqrt X + x₁ := by
    dsimp [x₀, x₁, η, γ]; field_simp [hα₀_pos.ne']; ring
  have hx_pow : ∀ α : ℝ, 0 ≤ α →
      (α * Real.sqrt X / 2) ^ ((k : ℝ) / 2) / X ^ ((k : ℝ) / 4) = (α / 2) ^ ((k : ℝ) / 2) :=
    fun α hα ↦ by
      rw [show α * Real.sqrt X / 2 = (α / 2) * Real.sqrt X by ring,
        Real.mul_rpow (by positivity) (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hX_pos.le, show (1 / 2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) / 4 by ring]
      field_simp [(Real.rpow_pos_of_pos hX_pos ((k : ℝ) / 4)).ne']
  have hν_ge : (1 / 2 : ℝ) ≤ (k : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    linarith
  have hmain_lb : C_main * Real.exp (γ * Real.sqrt X) * Real.exp x₁ ≤ diffMainT1 k a b c n := by
    have hI_lb := besselI_ge_of_poisson hν_ge hx₀_pos hη0 hη1
    rw [diffMainT1_def, show 24 * (n : ℝ) - (k : ℝ) = X by rfl, hx₀_eq]
    calc C_main * Real.exp (γ * Real.sqrt X) * Real.exp x₁
        = C_main * Real.exp ((1 - η) * x₀) := by rw [hx_gap, Real.exp_add]; ring
      _ = P₀ / X ^ ((k : ℝ) / 4) * ((x₀ / 2) ^ ((k : ℝ) / 2) /
            (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) *
            ((η / 2) ^ ((k : ℝ) / 2 + 1 / 2) / 2) * Real.exp ((1 - η) * x₀)) := by
          dsimp [C_main, x₀]; rw [← hx_pow α₀ hα₀_pos.le]; ring
      _ ≤ P₀ / X ^ ((k : ℝ) / 4) * Real.besselI ((k : ℝ) / 2) x₀ := by gcongr
      _ = _ := by dsimp [P₀]; ring
  have hsec_ub : secCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((k : ℝ) / 4) *
        Real.besselI ((k : ℝ) / 2) x₁ ≤ C_sec * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₁ := by
    have hI_ub := besselI_le_of_poisson hν_ge hx₁_pos
    have hsc := (secCoeff_pos hc3 (by omega) hδ0_pos).le
    calc _ ≤ secCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) / X ^ ((k : ℝ) / 4) *
            ((x₁ / 2) ^ ((k : ℝ) / 2) /
              (Real.Gamma ((k : ℝ) / 2 + 1 / 2) * Real.sqrt Real.pi) * 2 * Real.exp x₁) := by
          gcongr
      _ = C_sec * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₁ := by
          dsimp [C_sec, x₁]; rw [← hx_pow α₁ hα₁_pos.le]; ring
  have herr_ub : errCoeff c k * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) ≤
      errCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₁ := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hpow : (n : ℝ) ^ ((4 - (k : ℝ)) / 8) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have hexp1 : (1 : ℝ) ≤ Real.exp x₁ := Real.one_le_exp hx₁_pos.le
    calc _ ≤ errCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) * 1 := by rw [mul_one]; gcongr
      _ ≤ errCoeff c k * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₁ := by gcongr
  have hbeat : (C_sec + errCoeff c k) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp x₁ <
      C_main * Real.exp (γ * Real.sqrt X) * Real.exp x₁ :=
    mul_lt_mul_of_pos_right
      (exp_gap_beats_sqrt hC_main_pos (by positivity) hγ_pos hk12 hn1 hn_gt) (Real.exp_pos x₁)
  have hrem := repaired_b_main (a := a) (b := b) hc_odd hck hn1
  rw [show 24 * (n : ℝ) - (k : ℝ) = X by rfl, hx₁_eq] at hrem
  exact_mod_cast (sub_pos.mp (by linarith [(abs_le.mp hrem).1] :
    0 < (kCrankModCount k a c n : ℝ) - (kCrankModCount k b c n : ℝ)))

/-- Theorem `\ref{ineq-M3}` (`main.tex:253–259`): for `0 ≤ a < b ≤ (c - 1) / 2`, odd `c` and `k`
with either `c ≥ 2, 5 ≤ k ≤ 12` or `c ≥ 4, k = 3`, and every `n > thresholdInequalityN a b c k`,
we have `M_k(a, c; n) > M_k(b, c; n)`. (The paper assumes `Odd k` because monotonicity of
`I_{k/2}` at `L836` is verified only for odd `k ≤ 12`; `strictMonoOn_besselI` removes that
restriction in `kCrankModCount_gt_of_lt_general`.) -/
theorem kCrankModCount_gt_of_lt {a b : ℤ} {c k : ℕ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ ((c - 1) / 2 : ℕ))
    (hc_odd : Odd c) (_hk_odd : Odd k)
    (hck : (2 ≤ c ∧ 5 ≤ k ∧ k ≤ 12) ∨ (4 ≤ c ∧ k = 3))
    {n : ℕ} (hn : thresholdInequalityN a b c k < n) :
    kCrankModCount k a c n > kCrankModCount k b c n :=
  kCrankModCount_gt_of_lt_general ha hab hbc hc_odd hck hn

end Papers.arxiv_2304_06316
