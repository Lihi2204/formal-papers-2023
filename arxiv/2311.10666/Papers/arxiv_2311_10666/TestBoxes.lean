module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Trödler, J. Volec, J. Vybíral, "A tight
   lower bound on the minimal dispersion", arXiv:2311.10666, https://arxiv.org/abs/2311.10666,
   DOI: https://doi.org/10.1016/j.ejc.2024.103945. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import Papers.arxiv_2311_10666.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Dyadic Exponents, Test Boxes, Small-Coordinate Slices, and the $k = 2$ Regime

This module formalizes the test-box family $\mathcal{B}$, its volume lower bounds via convexity of
$2^{-2x}$, the cover-free family $\mathcal{F} = \{F_1, \dots, F_d\}$ of small-coordinate slices,
and the $k = 2$ ($\varepsilon \in (1/8, 1/4]$) dispersion lower bound from Section 2
(`lines 162–220`) of M. Trödler, J. Volec, and J. Vybíral, *A tight lower bound on the minimal
dispersion*, `arXiv:2311.10666` (`main.tex`), proved under standard
Lean axioms.

## Main declarations

- **Dyadic exponent $k(\varepsilon)$**:
  - `Papers.«arxiv-2311.10666».dyadicExp`, `Papers.«arxiv-2311.10666».dyadicExp_def`,
    `Papers.«arxiv-2311.10666».two_le_dyadicExp`, `Papers.«arxiv-2311.10666».dyadicExp_spec_zpow`,
    `Papers.«arxiv-2311.10666».existsUnique_dyadicExp_int`,
    `Papers.«arxiv-2311.10666».dyadicExp_eq_two_iff`,
    `Papers.«arxiv-2311.10666».three_le_dyadicExp_iff`.
  - `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_le_one_div_four_mul`,
    `Papers.«arxiv-2311.10666».one_div_eight_mul_lt_two_pow_dyadicExp_sub_two`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_lt_one_div`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_le_sqrt`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_add_one_le`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_le_sub_one`.
- **Test boxes $B^{A, j}$ and test family $\mathcal{B}$**:
  - `Papers.«arxiv-2311.10666».testBox`, `Papers.«arxiv-2311.10666».testBox_lower`,
    `Papers.«arxiv-2311.10666».testBox_upper`, `Papers.«arxiv-2311.10666».isUnitSubbox_testBox`,
    `Papers.«arxiv-2311.10666».mem_Ioo_testBox_iff`, `Papers.«arxiv-2311.10666».testBox_eq_iff`.
  - `Papers.«arxiv-2311.10666».testBoxFamily`, `Papers.«arxiv-2311.10666».testBoxFamily_def`,
    `Papers.«arxiv-2311.10666».mem_testBoxFamily_iff`,
    `Papers.«arxiv-2311.10666».card_testBoxFamily`.
- **Convexity of $2^{-2x}$ and test-box volume lower bounds**:
  - `Papers.«arxiv-2311.10666».two_rpow_neg_two_mul_lt_one_sub`,
    `Papers.«arxiv-2311.10666».two_rpow_neg_two_mul_le_one_sub`,
    `Papers.«arxiv-2311.10666».volume_real_Ioo_testBox`,
    `Papers.«arxiv-2311.10666».le_volume_real_Ioo_testBox`,
    `Papers.«arxiv-2311.10666».lt_volume_real_Ioo_testBox_of_three_le`,
    `Papers.«arxiv-2311.10666».inter_testBox_nonempty_of_dispersion_le_of_three_le`.
- **Small-coordinate slices $F_j$ and $2^{k - 2}$-cover-freeness**:
  - `Papers.«arxiv-2311.10666».smallCoordSlice`, `Papers.«arxiv-2311.10666».smallCoordSlice_def`,
    `Papers.«arxiv-2311.10666».mem_smallCoordSlice`,
    `Papers.«arxiv-2311.10666».smallCoordSlice_subset`,
    `Papers.«arxiv-2311.10666».smallCoordFamily`, `Papers.«arxiv-2311.10666».smallCoordFamily_def`,
    `Papers.«arxiv-2311.10666».mem_smallCoordFamily_iff`.
  - `Papers.«arxiv-2311.10666».injective_smallCoordSlice`,
    `Papers.«arxiv-2311.10666».card_smallCoordFamily`,
    `Papers.«arxiv-2311.10666».isCoverFree_smallCoordFamily`.
- **The $k = 2$ ($\varepsilon \in (1/8, 1/4]$) bound and `k = 2, ε = 1/4` counterexample**:
  - `Papers.«arxiv-2311.10666».testBoxFamily_two_disjoint_counterexample`,
    `Papers.«arxiv-2311.10666».log_div_log_two_lt_card_of_hit_testBoxFamily_two`,
    `Papers.«arxiv-2311.10666».log_div_log_two_lt_card_of_dispersion_le_one_fourth`,
    `Papers.«arxiv-2311.10666».three_div_sixty_four_mul_log_lt`,
    `Papers.«arxiv-2311.10666».card_gt_of_dispersion_le_of_gt_one_eighth`.

## Source correspondence

- Section 2 (`main.tex`, `lines 162–220`):
  - Choice and uniqueness of the integer $k \ge 2$ satisfying $2^{-(k+1)} < \varepsilon \le 2^{-k}$,
    and quantitative bounds on $2^{k - 2}$ (`lines 163–165, 214, 220`):
    `Papers.«arxiv-2311.10666».dyadicExp`, `Papers.«arxiv-2311.10666».two_le_dyadicExp`,
    `Papers.«arxiv-2311.10666».dyadicExp_spec_zpow`,
    `Papers.«arxiv-2311.10666».existsUnique_dyadicExp_int`,
    `Papers.«arxiv-2311.10666».dyadicExp_eq_two_iff`,
    `Papers.«arxiv-2311.10666».three_le_dyadicExp_iff`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_le_one_div_four_mul`,
    `Papers.«arxiv-2311.10666».one_div_eight_mul_lt_two_pow_dyadicExp_sub_two`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_lt_one_div`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_le_sqrt`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_add_one_le`,
    `Papers.«arxiv-2311.10666».two_pow_dyadicExp_sub_two_le_sub_one`.
  - Axis-parallel test boxes $B^{A, j}$ and collection $\mathcal{B}$ of size
    $\binom{d}{2^{k-2}}(d - 2^{k-2})$ (`lines 167, 174–183`): `Papers.«arxiv-2311.10666».testBox`,
    `Papers.«arxiv-2311.10666».isUnitSubbox_testBox`,
    `Papers.«arxiv-2311.10666».mem_Ioo_testBox_iff`, `Papers.«arxiv-2311.10666».testBoxFamily`,
    `Papers.«arxiv-2311.10666».card_testBoxFamily`.
  - Convexity inequality $1 - x \ge 2^{-2x}$ on $[0, 1/2]$, Claim 1 (`lines 185–195`), and strict
    refinement for $k \ge 3$ (`line 184`):
    `Papers.«arxiv-2311.10666».two_rpow_neg_two_mul_lt_one_sub`,
    `Papers.«arxiv-2311.10666».two_rpow_neg_two_mul_le_one_sub`,
    `Papers.«arxiv-2311.10666».volume_real_Ioo_testBox`,
    `Papers.«arxiv-2311.10666».le_volume_real_Ioo_testBox`,
    `Papers.«arxiv-2311.10666».lt_volume_real_Ioo_testBox_of_three_le`,
    `Papers.«arxiv-2311.10666».inter_testBox_nonempty_of_dispersion_le_of_three_le`.
  - Small-coordinate sets $F_j = \{x \in X : (x)_j < 2^{1-k}\}$ and Claim 2 (`lines 197–211`):
    `Papers.«arxiv-2311.10666».smallCoordSlice`, `Papers.«arxiv-2311.10666».smallCoordFamily`,
    `Papers.«arxiv-2311.10666».injective_smallCoordSlice`,
    `Papers.«arxiv-2311.10666».card_smallCoordFamily`,
    `Papers.«arxiv-2311.10666».isCoverFree_smallCoordFamily`.
  - The $k = 2$ ($\varepsilon \in (1/8, 1/4]$) bound (`line 213`):
    `Papers.«arxiv-2311.10666».log_div_log_two_lt_card_of_hit_testBoxFamily_two`,
    `Papers.«arxiv-2311.10666».log_div_log_two_lt_card_of_dispersion_le_one_fourth`,
    `Papers.«arxiv-2311.10666».three_div_sixty_four_mul_log_lt`,
    `Papers.«arxiv-2311.10666».card_gt_of_dispersion_le_of_gt_one_eighth`.
-/

public section

namespace Papers.arxiv_2311_10666

open BoxIntegral MeasureTheory Set

/-! ### Dyadic exponent $k(\varepsilon)$ -/

/-- The dyadic exponent $k(\varepsilon) = \lfloor \log_2 \lfloor 1 / \varepsilon \rfloor \rfloor$
associated to $\varepsilon \in (0, 1/4]$, satisfying $2^{-(k + 1)} < \varepsilon \le 2^{-k}$. -/
noncomputable def dyadicExp (ε : ℝ) : ℕ := Nat.log 2 ⌊1 / ε⌋₊

/-- Definitional expansion of `dyadicExp`. -/
theorem dyadicExp_def (ε : ℝ) : dyadicExp ε = Nat.log 2 ⌊1 / ε⌋₊ := by rfl

/-- For $\varepsilon \in (0, 1/4]$, the dyadic exponent satisfies $2 \le k(\varepsilon)$. -/
theorem two_le_dyadicExp {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    2 ≤ dyadicExp ε := by
  have hdiv : (4 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
  have hfloor : 4 ≤ ⌊1 / ε⌋₊ := Nat.le_floor (by exact_mod_cast hdiv)
  rw [dyadicExp_def]
  calc 2 = Nat.log 2 (2 ^ 2) := (Nat.log_pow (by norm_num : 1 < 2) 2).symm
    _ ≤ Nat.log 2 ⌊1 / ε⌋₊ := Nat.log_mono_right hfloor

/-- For $\varepsilon \in (0, 1/4]$, $k = \mathrm{dyadicExp}(\varepsilon)$ satisfies
$2^{-(k + 1)} < \varepsilon \le 2^{-k}$. -/
theorem dyadicExp_spec_zpow {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    (2 : ℝ) ^ (-((dyadicExp ε : ℤ) + 1)) < ε ∧ ε ≤ (2 : ℝ) ^ (-(dyadicExp ε : ℤ)) := by
  have hdiv : (4 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
  have hfloor_ge : 4 ≤ ⌊1 / ε⌋₊ := Nat.le_floor (by exact_mod_cast hdiv)
  have hfloor_ne : ⌊1 / ε⌋₊ ≠ 0 := by omega
  have hpow_le : (2 : ℝ) ^ dyadicExp ε ≤ 1 / ε := by
    have hnat : 2 ^ dyadicExp ε ≤ ⌊1 / ε⌋₊ := Nat.pow_log_le_self 2 hfloor_ne
    exact (by exact_mod_cast hnat : (2 : ℝ) ^ dyadicExp ε ≤ (⌊1 / ε⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hlt_pow : 1 / ε < (2 : ℝ) ^ (dyadicExp ε + 1) := by
    have hnat : ⌊1 / ε⌋₊ + 1 ≤ 2 ^ (dyadicExp ε + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊1 / ε⌋₊
    exact (Nat.lt_floor_add_one (1 / ε)).trans_le (by exact_mod_cast hnat)
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (dyadicExp ε + 1) := by positivity
    have hmul : 1 < ε * (2 : ℝ) ^ (dyadicExp ε + 1) := by
      have h := (div_lt_iff₀ hε_pos).mp hlt_pow
      linarith
    have hinv : ((2 : ℝ) ^ (dyadicExp ε + 1))⁻¹ < ε := by
      rw [inv_eq_one_div, div_lt_iff₀ hpos]
      linarith
    have hzpow : (2 : ℝ) ^ (-((dyadicExp ε : ℤ) + 1)) = ((2 : ℝ) ^ (dyadicExp ε + 1))⁻¹ := by
      have hcast : ((dyadicExp ε + 1 : ℕ) : ℤ) = (dyadicExp ε : ℤ) + 1 := by push_cast; rfl
      rw [zpow_neg, ← hcast, zpow_natCast]
    rwa [hzpow]
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicExp ε := by positivity
    have hmul : ε * (2 : ℝ) ^ dyadicExp ε ≤ 1 := by
      have h := (le_div_iff₀ hε_pos).mp hpow_le
      linarith
    have hinv : ε ≤ ((2 : ℝ) ^ dyadicExp ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      linarith
    rwa [zpow_neg, zpow_natCast]

/-- For $\varepsilon \in (0, 1/4]$, there exists a unique integer $k \in \mathbb{Z}$ satisfying
$2^{-(k + 1)} < \varepsilon \le 2^{-k}$. -/
theorem existsUnique_dyadicExp_int {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃! k : ℤ, (2 : ℝ) ^ (-(k + 1)) < ε ∧ ε ≤ (2 : ℝ) ^ (-k) := by
  refine ⟨(dyadicExp ε : ℤ), dyadicExp_spec_zpow hε_pos hε_le, fun k hk ↦ ?_⟩
  have hspec := dyadicExp_spec_zpow hε_pos hε_le
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : -((dyadicExp ε : ℤ)) ≤ -(k + 1) := by omega
    have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith [hk.1, hspec.2]
  · have hle : -k ≤ -((dyadicExp ε : ℤ) + 1) := by omega
    have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith [hk.2, hspec.1]

/-- For $\varepsilon \in (0, 1/4]$, $\mathrm{dyadicExp}(\varepsilon) = 2$ if and only if
$1 / 8 < \varepsilon$. -/
theorem dyadicExp_eq_two_iff {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    dyadicExp ε = 2 ↔ 1 / 8 < ε := by
  refine ⟨fun h ↦ ?_, fun hgt ↦ ?_⟩
  · have hlt := (dyadicExp_spec_zpow hε_pos hε_le).1
    rw [h] at hlt
    norm_num at hlt
    exact hlt
  · have h2 : (2 : ℝ) ^ (-((2 : ℤ) + 1)) < ε ∧ ε ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
      ⟨by norm_num; exact hgt, by norm_num; exact hε_le⟩
    have huniq := (existsUnique_dyadicExp_int hε_pos hε_le).unique
      (dyadicExp_spec_zpow hε_pos hε_le) h2
    exact_mod_cast huniq

/-- For $\varepsilon \in (0, 1/4]$, $3 \le \mathrm{dyadicExp}(\varepsilon)$ if and only if
$\varepsilon \le 1 / 8$. -/
theorem three_le_dyadicExp_iff {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    3 ≤ dyadicExp ε ↔ ε ≤ 1 / 8 := by
  have hge2 := two_le_dyadicExp hε_pos hε_le
  have hiff : 3 ≤ dyadicExp ε ↔ dyadicExp ε ≠ 2 := by omega
  rw [hiff, Ne, dyadicExp_eq_two_iff hε_pos hε_le, not_lt]

/-- For $\varepsilon \in (0, 1/4]$,
$2^{\mathrm{dyadicExp}(\varepsilon) - 2} \le \frac{1}{4\varepsilon}$. -/
theorem two_pow_dyadicExp_sub_two_le_one_div_four_mul {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 4) :
    ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) ≤ 1 / (4 * ε) := by
  have hk2 := two_le_dyadicExp hε_pos hε_le
  have hup := (dyadicExp_spec_zpow hε_pos hε_le).2
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, le_div_iff₀ (by positivity)] at hup
  have hpow : (2 : ℝ) ^ dyadicExp ε = 4 * ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) := by
    have hnat : 2 ^ dyadicExp ε = 2 ^ 2 * 2 ^ (dyadicExp ε - 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    exact_mod_cast hnat
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- For $\varepsilon \in (0, 1/4]$,
$\frac{1}{8\varepsilon} < 2^{\mathrm{dyadicExp}(\varepsilon) - 2}$. -/
theorem one_div_eight_mul_lt_two_pow_dyadicExp_sub_two {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 4) :
    1 / (8 * ε) < ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) := by
  have hk2 := two_le_dyadicExp hε_pos hε_le
  have hlo := (dyadicExp_spec_zpow hε_pos hε_le).1
  have hzpow : (2 : ℝ) ^ (-((dyadicExp ε : ℤ) + 1)) = 1 / (2 : ℝ) ^ (dyadicExp ε + 1) := by
    have hcast : ((dyadicExp ε + 1 : ℕ) : ℤ) = (dyadicExp ε : ℤ) + 1 := by push_cast; rfl
    rw [zpow_neg, ← hcast, zpow_natCast, inv_eq_one_div]
  rw [hzpow, div_lt_iff₀ (by positivity)] at hlo
  have hpow : (2 : ℝ) ^ (dyadicExp ε + 1) = 8 * ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) := by
    have hnat : 2 ^ (dyadicExp ε + 1) = 2 ^ 3 * 2 ^ (dyadicExp ε - 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    exact_mod_cast hnat
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- For $\varepsilon \in (0, 1/4]$,
$2^{\mathrm{dyadicExp}(\varepsilon) - 2} < \frac{1}{\varepsilon}$. -/
theorem two_pow_dyadicExp_sub_two_lt_one_div {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) < 1 / ε := by
  have hle := two_pow_dyadicExp_sub_two_le_one_div_four_mul hε_pos hε_le
  have hlt : 1 / (4 * ε) < 1 / ε := by
    rw [div_lt_div_iff₀ (by positivity) hε_pos]
    linarith
  exact hle.trans_lt hlt

/-- For $d \ge 1$ and $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$,
$2^{\mathrm{dyadicExp}(\varepsilon) - 2} \le \sqrt{d}$. -/
theorem two_pow_dyadicExp_sub_two_le_sqrt {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt d) ≤ ε) (hε_le : ε ≤ 1 / 4) :
    ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) ≤ Real.sqrt d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
  have h1 := two_pow_dyadicExp_sub_two_le_one_div_four_mul hε_pos hε_le
  have hmul : 1 ≤ 4 * ε * Real.sqrt d := by
    have h := (div_le_iff₀ (by positivity)).mp hε_ge
    linarith
  have h2 : 1 / (4 * ε) ≤ Real.sqrt d := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact h1.trans h2

/-- For $d \ge 2$ and $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$,
$2^{\mathrm{dyadicExp}(\varepsilon) - 2} + 1 \le d$. -/
theorem two_pow_dyadicExp_sub_two_add_one_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt d) ≤ ε) (hε_le : ε ≤ 1 / 4) :
    2 ^ (dyadicExp ε - 2) + 1 ≤ d := by
  have hle_sqrt := two_pow_dyadicExp_sub_two_le_sqrt (by omega) hε_ge hε_le
  have hd_ge_two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt_lt : Real.sqrt d < (d : ℝ) := by
    have hsq : Real.sqrt d ^ 2 < (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg d]
  have hlt_nat : 2 ^ (dyadicExp ε - 2) < d := by exact_mod_cast hle_sqrt.trans_lt hsqrt_lt
  omega

/-- For $d \ge 2$ and $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$,
$2^{\mathrm{dyadicExp}(\varepsilon) - 2} \le d - 1$. -/
theorem two_pow_dyadicExp_sub_two_le_sub_one {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt d) ≤ ε) (hε_le : ε ≤ 1 / 4) :
    2 ^ (dyadicExp ε - 2) ≤ d - 1 := by
  have h := two_pow_dyadicExp_sub_two_add_one_le hd hε_ge hε_le
  omega

/-! ### Test boxes $B^{A, j}$ and test family $\mathcal{B}$ -/

private lemma two_zpow_one_sub_le_half {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) ^ (1 - (k : ℤ)) ≤ 1 / 2 := by
  have hexp : 1 - (k : ℤ) ≤ -1 := by omega
  calc (2 : ℝ) ^ (1 - (k : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    _ = 1 / 2 := by norm_num

/-- For $k \ge 2$, a subset $A \subseteq \mathrm{Fin}\, d$, and a coordinate
$j \in \mathrm{Fin}\, d$, the axis-parallel test box $B^{A, j} = \prod_{i=1}^d I_i$ with
$I_j = (0, 2^{1 - k})$, $I_i = (2^{1 - k}, 1)$ for $i \in A \setminus \{j\}$, and $I_i = (0, 1)$
otherwise. -/
noncomputable def testBox {d k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin d)) (j : Fin d) :
    Box (Fin d) where
  lower i := if i = j then 0 else if i ∈ A then (2 : ℝ) ^ (1 - (k : ℤ)) else 0
  upper i := if i = j then (2 : ℝ) ^ (1 - (k : ℤ)) else 1
  lower_lt_upper i := by
    split_ifs
    · positivity
    · exact (two_zpow_one_sub_le_half hk).trans_lt (by norm_num)
    · exact zero_lt_one

@[simp, grind =]
theorem testBox_lower {d k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin d)) (j i : Fin d) :
    (testBox hk A j).lower i =
      if i = j then 0 else if i ∈ A then (2 : ℝ) ^ (1 - (k : ℤ)) else 0 := by
  rfl

@[simp, grind =]
theorem testBox_upper {d k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin d)) (j i : Fin d) :
    (testBox hk A j).upper i = if i = j then (2 : ℝ) ^ (1 - (k : ℤ)) else 1 := by
  rfl

/-- Every test box $B^{A, j}$ is a unit sub-box of $[0, 1]^d$. -/
theorem isUnitSubbox_testBox {d k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin d)) (j : Fin d) :
    IsUnitSubbox (testBox hk A j) := by
  rw [isUnitSubbox_iff]
  intro i
  simp only [testBox_lower, testBox_upper]
  split_ifs
  · exact ⟨le_rfl, (two_zpow_one_sub_le_half hk).trans (by norm_num)⟩
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Coordinatewise membership characterization of the open test box $B^{A, j}$ when $j \notin A$:
$x \in B^{A, j}$ if and only if $x_j \in (0, 2^{1 - k})$, $x_i \in (2^{1 - k}, 1)$ for all
$i \in A$, and $x_i \in (0, 1)$ for all $i \notin A \cup \{j\}$. -/
theorem mem_Ioo_testBox_iff {d k : ℕ} {hk : 2 ≤ k} {A : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ A) {x : Fin d → ℝ} :
    x ∈ Box.Ioo (testBox hk A j) ↔
      (0 < x j ∧ x j < (2 : ℝ) ^ (1 - (k : ℤ))) ∧
        (∀ i ∈ A, (2 : ℝ) ^ (1 - (k : ℤ)) < x i ∧ x i < 1) ∧
          (∀ i, i ∉ A → i ≠ j → 0 < x i ∧ x i < 1) := by
  rw [mem_box_Ioo]
  refine ⟨fun hx ↦ ⟨?_, ?_, ?_⟩, fun ⟨hxj, hxA, hxrest⟩ i ↦ ?_⟩
  · simpa using hx j
  · intro i hiA
    have hij : i ≠ j := fun h ↦ hj (h ▸ hiA)
    simpa [hij, hiA] using hx i
  · intro i hiA hij
    simpa [hij, hiA] using hx i
  · by_cases hij : i = j
    · subst hij
      simpa using hxj
    · by_cases hiA : i ∈ A
      · simpa [hij, hiA] using hxA i hiA
      · simpa [hij, hiA] using hxrest i hiA hij

/-- Two test boxes $B^{A_1, j_1}$ and $B^{A_2, j_2}$ with $j_1 \notin A_1$ and $j_2 \notin A_2$
coincide if and only if $A_1 = A_2$ and $j_1 = j_2$. -/
theorem testBox_eq_iff {d k : ℕ} (hk : 2 ≤ k) {A₁ A₂ : Finset (Fin d)} {j₁ j₂ : Fin d}
    (hj₁ : j₁ ∉ A₁) (hj₂ : j₂ ∉ A₂) :
    testBox hk A₁ j₁ = testBox hk A₂ j₂ ↔ A₁ = A₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hj⟩ ↦ by rw [hA, hj]⟩
  have hlt1 : (2 : ℝ) ^ (1 - (k : ℤ)) < 1 :=
    (two_zpow_one_sub_le_half hk).trans_lt (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (k : ℤ)) := by positivity
  have hj_eq : j₁ = j₂ := by
    have hup : (testBox hk A₁ j₁).upper j₁ = (testBox hk A₂ j₂).upper j₁ := by rw [h]
    simp only [testBox_upper, ↓reduceIte] at hup
    by_contra hne
    simp only [hne, ↓reduceIte] at hup
    exact hlt1.ne hup
  subst hj_eq
  refine ⟨Finset.ext fun i ↦ ?_, rfl⟩
  have hlow : (testBox hk A₁ j₁).lower i = (testBox hk A₂ j₁).lower i := by rw [h]
  simp only [testBox_lower] at hlow
  by_cases hij : i = j₁
  · subst hij
    exact ⟨fun hi ↦ False.elim (hj₁ hi), fun hi ↦ False.elim (hj₂ hi)⟩
  · simp only [hij, ↓reduceIte] at hlow
    refine ⟨fun hi₁ ↦ ?_, fun hi₂ ↦ ?_⟩
    · by_contra hi₂
      simp only [hi₁, hi₂, ↓reduceIte] at hlow
      exact hpos.ne' hlow
    · by_contra hi₁
      simp only [hi₁, hi₂, ↓reduceIte] at hlow
      exact hpos.ne hlow

attribute [local instance] Classical.propDecidable in
/-- The finite collection $\mathcal{B} = \{B^{A, j} : A \in \binom{\mathrm{Fin}\, d}{2^{k - 2}},\,
j \in \mathrm{Fin}\, d \setminus A\}$ of axis-parallel test boxes for $k \ge 2$. -/
noncomputable def testBoxFamily (d k : ℕ) (hk : 2 ≤ k) : Finset (Box (Fin d)) :=
  ((Finset.univ : Finset (Fin d)).powersetCard (2 ^ (k - 2))).biUnion fun A ↦
    (Finset.univ \ A).image fun j ↦ testBox hk A j

attribute [local instance] Classical.propDecidable in
/-- Definitional expansion of `testBoxFamily`. -/
theorem testBoxFamily_def (d k : ℕ) (hk : 2 ≤ k) :
    testBoxFamily d k hk =
      ((Finset.univ : Finset (Fin d)).powersetCard (2 ^ (k - 2))).biUnion fun A ↦
        (Finset.univ \ A).image fun j ↦ testBox hk A j := by
  rfl

@[simp, grind =]
theorem mem_testBoxFamily_iff {d k : ℕ} {hk : 2 ≤ k} {B : Box (Fin d)} :
    B ∈ testBoxFamily d k hk ↔
      ∃ A : Finset (Fin d), A.card = 2 ^ (k - 2) ∧ ∃ j ∉ A, B = testBox hk A j := by
  classical
  rw [testBoxFamily_def, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hB⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨A, (Finset.mem_powersetCard.mp hA).2, j, (Finset.mem_sdiff.mp hj).2, rfl⟩
  · rintro ⟨A, hA_card, j, hj, rfl⟩
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA_card⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩

/-- For every dimension $d$ and exponent $k \ge 2$, the test-box family $\mathcal{B}$ has
cardinality $\binom{d}{2^{k - 2}} (d - 2^{k - 2})$. -/
theorem card_testBoxFamily (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (testBoxFamily d k hk).card = d.choose (2 ^ (k - 2)) * (d - 2 ^ (k - 2)) := by
  classical
  rw [testBoxFamily_def, Finset.card_biUnion]
  · have hinner : ∀ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (2 ^ (k - 2)),
        ((Finset.univ \ A).image fun j ↦ testBox hk A j).card = d - 2 ^ (k - 2) := by
      intro A hA
      have hA_card := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
          hA_card]
      · intro j₁ hj₁ j₂ hj₂ heq
        exact ((testBox_eq_iff hk (Finset.mem_sdiff.mp hj₁).2
          (Finset.mem_sdiff.mp hj₂).2).mp heq).2
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro B hB₁ hB₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hB₂
    exact hne ((testBox_eq_iff hk (Finset.mem_sdiff.mp hj₁).2
      (Finset.mem_sdiff.mp hj₂).2).mp heq.symm).1

/-! ### Convexity of $2^{-2x}$ and test-box volume lower bounds -/

/-- Strict convexity bound on $(0, 1/2)$: for every $x \in (0, 1/2)$, $2^{-2x} < 1 - x$. -/
theorem two_rpow_neg_two_mul_lt_one_sub {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 2)) :
    (2 : ℝ) ^ (-2 * x) < 1 - x := by
  have ha : 0 < 1 - 2 * x := by linarith [hx.2]
  have hb : 0 < 2 * x := by linarith [hx.1]
  have hab : (1 - 2 * x) + 2 * x = 1 := by ring
  have hne : (0 : ℝ) ≠ -Real.log 2 := ne_of_gt (neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    hne ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlhs : Real.exp (2 * x * -Real.log 2) = (2 : ℝ) ^ (-2 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hrhs : 1 - 2 * x + 2 * x * Real.exp (-Real.log 2) = 1 - x := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  rwa [hlhs, hrhs] at hconv

/-- Convexity bound on $[0, 1/2]$: for every $x \in [0, 1/2]$, $2^{-2x} \le 1 - x$. -/
theorem two_rpow_neg_two_mul_le_one_sub {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 2)) :
    (2 : ℝ) ^ (-2 * x) ≤ 1 - x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · norm_num
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · norm_num
    · exact (two_rpow_neg_two_mul_lt_one_sub ⟨hx_pos, hx_lt⟩).le

/-- For $k \ge 2$ and $j \notin A$, the Lebesgue volume of the open test box $B^{A, j}$ equals
$(1 - 2^{1 - k})^{\#A} \cdot 2^{1 - k}$. -/
theorem volume_real_Ioo_testBox {d k : ℕ} (hk : 2 ≤ k) {A : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ A) :
    MeasureTheory.volume.real (Box.Ioo (testBox hk A j)) =
      (1 - (2 : ℝ) ^ (1 - (k : ℤ))) ^ A.card * (2 : ℝ) ^ (1 - (k : ℤ)) := by
  rw [volume_real_Ioo, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  have hj_len : (testBox hk A j).upper j - (testBox hk A j).lower j =
      (2 : ℝ) ^ (1 - (k : ℤ)) := by
    simp
  have hsub : A ⊆ Finset.univ.erase j := Finset.subset_erase.mpr ⟨Finset.subset_univ A, hj⟩
  have hprod : ∏ i ∈ Finset.univ.erase j, ((testBox hk A j).upper i - (testBox hk A j).lower i) =
      ∏ i ∈ A, ((testBox hk A j).upper i - (testBox hk A j).lower i) := by
    refine (Finset.prod_subset hsub fun i hi hiA ↦ ?_).symm
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hij, hiA]
  have hA_prod : ∏ i ∈ A, ((testBox hk A j).upper i - (testBox hk A j).lower i) =
      (1 - (2 : ℝ) ^ (1 - (k : ℤ))) ^ A.card := by
    have hcongr : ∀ i ∈ A,
        (testBox hk A j).upper i - (testBox hk A j).lower i = 1 - (2 : ℝ) ^ (1 - (k : ℤ)) := by
      intro i hiA
      have hij : i ≠ j := fun h ↦ hj (h ▸ hiA)
      simp [hij, hiA]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [hj_len, hprod, hA_prod]

private lemma half_le_two_rpow_neg_two_mul_pow {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ 2 ^ (k - 2)) :
    (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (-2 * (2 : ℝ) ^ (1 - (k : ℤ)))) ^ m := by
  set x : ℝ := (2 : ℝ) ^ (1 - (k : ℤ))
  have hx_pos : 0 < x := by positivity
  have hprod_one : 2 * x * (2 : ℝ) ^ (k - 2) = 1 := by
    have hz : (2 : ℝ) * x * (2 : ℝ) ^ (k - 2) =
        (2 : ℝ) ^ ((1 : ℤ) + (1 - (k : ℤ)) + ((k - 2 : ℕ) : ℤ)) := by
      dsimp only [x]
      rw [← zpow_natCast (2 : ℝ) (k - 2), ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (1 : ℤ) + (1 - (k : ℤ)) + ((k - 2 : ℕ) : ℤ) = 0 := by omega
    rw [hz, hexp, zpow_zero]
  have hexp_ge : (-1 : ℝ) ≤ (-2 * x) * (m : ℝ) := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by exact_mod_cast hm
    have hmul : 2 * x * (m : ℝ) ≤ 2 * x * (2 : ℝ) ^ (k - 2) :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith
  calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ ((-2 * x) * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    _ = ((2 : ℝ) ^ (-2 * x)) ^ m := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma half_mul_two_zpow_one_sub (k : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  rw [hhalf, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

/-- Volume lower bound for test boxes: for $k \ge 2$, $\varepsilon \le 2^{-k}$, any subset
$A \subseteq \mathrm{Fin}\, d$ with $\#A \le 2^{k - 2}$, and any $j \notin A$, the test box
$B^{A, j}$ satisfies $\varepsilon \le |B^{A, j}|$. -/
theorem le_volume_real_Ioo_testBox {d k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε : ε ≤ (2 : ℝ) ^ (-(k : ℤ))) {A : Finset (Fin d)} (hA : A.card ≤ 2 ^ (k - 2))
    {j : Fin d} (hj : j ∉ A) :
    ε ≤ MeasureTheory.volume.real (Box.Ioo (testBox hk A j)) := by
  rw [volume_real_Ioo_testBox hk hj]
  set x : ℝ := (2 : ℝ) ^ (1 - (k : ℤ))
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 2 := two_zpow_one_sub_le_half hk
  have hconv : (2 : ℝ) ^ (-2 * x) ≤ 1 - x :=
    two_rpow_neg_two_mul_le_one_sub ⟨hx_pos.le, hx_le⟩
  have hpow : ((2 : ℝ) ^ (-2 * x)) ^ A.card ≤ (1 - x) ^ A.card :=
    pow_le_pow_left₀ (by positivity) hconv A.card
  have hhalf : (1 / 2 : ℝ) ≤ (1 - x) ^ A.card :=
    (half_le_two_rpow_neg_two_mul_pow hk hA).trans hpow
  calc ε ≤ (2 : ℝ) ^ (-(k : ℤ)) := hε
    _ = (1 / 2 : ℝ) * x := (half_mul_two_zpow_one_sub k).symm
    _ ≤ (1 - x) ^ A.card * x := mul_le_mul_of_nonneg_right hhalf hx_pos.le

/-- Strict volume lower bound for $k \ge 3$: when $k \ge 3$, $\varepsilon \le 2^{-k}$,
$1 \le \#A \le 2^{k - 2}$, and $j \notin A$, the open test box $B^{A, j}$ satisfies
$\varepsilon < |B^{A, j}|$. -/
theorem lt_volume_real_Ioo_testBox_of_three_le {d k : ℕ} (hk3 : 3 ≤ k) {ε : ℝ}
    (hε : ε ≤ (2 : ℝ) ^ (-(k : ℤ))) {A : Finset (Fin d)} (hA_pos : 1 ≤ A.card)
    (hA : A.card ≤ 2 ^ (k - 2)) {j : Fin d} (hj : j ∉ A) :
    ε < MeasureTheory.volume.real (Box.Ioo (testBox (by omega : 2 ≤ k) A j)) := by
  rw [volume_real_Ioo_testBox (by omega : 2 ≤ k) hj]
  set x : ℝ := (2 : ℝ) ^ (1 - (k : ℤ))
  have hx_pos : 0 < x := by positivity
  have hx_lt_half : x < 1 / 2 := by
    have hexp : 1 - (k : ℤ) ≤ -2 := by omega
    calc x ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
      _ < 1 / 2 := by norm_num
  have hconv : (2 : ℝ) ^ (-2 * x) < 1 - x :=
    two_rpow_neg_two_mul_lt_one_sub ⟨hx_pos, hx_lt_half⟩
  have hpow : ((2 : ℝ) ^ (-2 * x)) ^ A.card < (1 - x) ^ A.card :=
    pow_lt_pow_left₀ hconv (by positivity) (by omega)
  have hhalf : (1 / 2 : ℝ) < (1 - x) ^ A.card :=
    (half_le_two_rpow_neg_two_mul_pow (by omega : 2 ≤ k) hA).trans_lt hpow
  calc ε ≤ (2 : ℝ) ^ (-(k : ℤ)) := hε
    _ = (1 / 2 : ℝ) * x := (half_mul_two_zpow_one_sub k).symm
    _ < (1 - x) ^ A.card * x := mul_lt_mul_of_pos_right hhalf hx_pos

/-- For $k \ge 3$ and $\varepsilon \le 2^{-k}$, every subset $X \subseteq \mathbb{R}^d$ with
$\mathrm{disp}(X) \le \varepsilon$ has nonempty intersection with every test box
$B \in \mathcal{B}$. -/
theorem inter_testBox_nonempty_of_dispersion_le_of_three_le {d k : ℕ} (hk3 : 3 ≤ k) {ε : ℝ}
    (hε : ε ≤ (2 : ℝ) ^ (-(k : ℤ))) {X : Set (Fin d → ℝ)} (hdisp : dispersion d X ≤ ε)
    {B : Box (Fin d)} (hB : B ∈ testBoxFamily d k (by omega)) :
    (Box.Ioo B ∩ X).Nonempty := by
  obtain ⟨A, hA_card, j, hj, rfl⟩ := mem_testBoxFamily_iff.mp hB
  have hA_pos : 1 ≤ A.card := by
    rw [hA_card]
    exact Nat.one_le_two_pow
  exact not_disjoint_of_dispersion_lt (isUnitSubbox_testBox (by omega) A j)
    (hdisp.trans_lt (lt_volume_real_Ioo_testBox_of_three_le hk3 hε hA_pos hA_card.le hj))

/-! ### Small-coordinate slices $F_j$ and $2^{k - 2}$-cover-freeness -/

/-- For a finite point set $X \subseteq \mathbb{R}^d$ and coordinate $j \in \mathrm{Fin}\, d$,
the subset $F_j = \{x \in X : x_j < 2^{1 - k}\}$ of points with small $j$-th coordinate. -/
noncomputable def smallCoordSlice {d : ℕ} (k : ℕ) (X : Finset (Fin d → ℝ)) (j : Fin d) :
    Finset (Fin d → ℝ) := by
  classical
  exact X.filter fun x ↦ x j < (2 : ℝ) ^ (1 - (k : ℤ))

/-- Definitional expansion of `smallCoordSlice`. -/
theorem smallCoordSlice_def {d : ℕ} (k : ℕ) (X : Finset (Fin d → ℝ)) (j : Fin d) :
    smallCoordSlice k X j = X.filter fun x ↦ x j < (2 : ℝ) ^ (1 - (k : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_smallCoordSlice {d : ℕ} {k : ℕ} {X : Finset (Fin d → ℝ)} {j : Fin d}
    {x : Fin d → ℝ} :
    x ∈ smallCoordSlice k X j ↔ x ∈ X ∧ x j < (2 : ℝ) ^ (1 - (k : ℤ)) := by
  rw [smallCoordSlice_def, Finset.mem_filter]

/-- Every small-coordinate slice $F_j$ is a subset of $X$. -/
theorem smallCoordSlice_subset {d : ℕ} (k : ℕ) (X : Finset (Fin d → ℝ)) (j : Fin d) :
    smallCoordSlice k X j ⊆ X := by
  rw [smallCoordSlice_def]
  exact Finset.filter_subset _ _

/-- The family $\mathcal{F} = \{F_1, \dots, F_d\}$ of small-coordinate slices of $X$ across all
coordinates $j \in \mathrm{Fin}\, d$. -/
noncomputable def smallCoordFamily {d : ℕ} (k : ℕ) (X : Finset (Fin d → ℝ)) :
    Finset (Finset (Fin d → ℝ)) := by
  classical
  exact (Finset.univ : Finset (Fin d)).image (smallCoordSlice k X)

/-- Definitional expansion of `smallCoordFamily`. -/
theorem smallCoordFamily_def {d : ℕ} (k : ℕ) (X : Finset (Fin d → ℝ)) :
    smallCoordFamily k X = (Finset.univ : Finset (Fin d)).image (smallCoordSlice k X) := by
  rfl

@[simp, grind =]
theorem mem_smallCoordFamily_iff {d : ℕ} {k : ℕ} {X : Finset (Fin d → ℝ)}
    {F : Finset (Fin d → ℝ)} :
    F ∈ smallCoordFamily k X ↔ ∃ j : Fin d, smallCoordSlice k X j = F := by
  simp [smallCoordFamily_def]

private lemma exists_mem_smallCoordSlice_notMem {d k : ℕ} (hk : 2 ≤ k) {X : Finset (Fin d → ℝ)}
    (hhit : ∀ B ∈ testBoxFamily d k hk, (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty)
    {A : Finset (Fin d)} (hA_card : A.card = 2 ^ (k - 2)) {j : Fin d} (hj : j ∉ A) :
    ∃ x ∈ smallCoordSlice k X j, ∀ i ∈ A, x ∉ smallCoordSlice k X i := by
  have hB_mem : testBox hk A j ∈ testBoxFamily d k hk :=
    mem_testBoxFamily_iff.mpr ⟨A, hA_card, j, hj, rfl⟩
  obtain ⟨x, hxB, hxX⟩ := hhit (testBox hk A j) hB_mem
  obtain ⟨hxj, hxA, _⟩ := (mem_Ioo_testBox_iff hj).mp hxB
  refine ⟨x, mem_smallCoordSlice.mpr ⟨hxX, hxj.2⟩, fun i hiA hxi ↦ ?_⟩
  linarith [(mem_smallCoordSlice.mp hxi).2, (hxA i hiA).1]

/-- When $2^{k - 2} + 1 \le d$ and $X$ intersects every test box in $\mathcal{B}$, the map
$j \mapsto F_j$ sending a coordinate to its small-coordinate slice is injective. -/
theorem injective_smallCoordSlice {d k : ℕ} (hk : 2 ≤ k) (hkd : 2 ^ (k - 2) + 1 ≤ d)
    {X : Finset (Fin d → ℝ)}
    (hhit : ∀ B ∈ testBoxFamily d k hk, (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty) :
    Function.Injective (smallCoordSlice k X) := by
  intro j₁ j₂ heq
  by_contra hne
  have hpow_pos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hrem_card : 2 ^ (k - 2) - 1 ≤ (((Finset.univ : Finset (Fin d)).erase j₁).erase j₂).card := by
    have hj₂_mem : j₂ ∈ (Finset.univ : Finset (Fin d)).erase j₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩
    rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hrem_card
  let A : Finset (Fin d) := insert j₂ A'
  have hj₂_notMem : j₂ ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'_sub h)).1 rfl
  have hA_card : A.card = 2 ^ (k - 2) := by
    rw [Finset.card_insert_of_notMem hj₂_notMem, hA'_card]
    omega
  have hj₁_notMem : j₁ ∉ A := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hne h
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hA'_sub h)).2).1 rfl
  obtain ⟨x, hx₁, hxA⟩ := exists_mem_smallCoordSlice_notMem hk hhit hA_card hj₁_notMem
  exact hxA j₂ (Finset.mem_insert_self j₂ A') (heq ▸ hx₁)

/-- When $2^{k - 2} + 1 \le d$ and $X$ intersects every test box in $\mathcal{B}$, the family
$\mathcal{F} = \{F_1, \dots, F_d\}$ has cardinality $d$. -/
theorem card_smallCoordFamily {d k : ℕ} (hk : 2 ≤ k) (hkd : 2 ^ (k - 2) + 1 ≤ d)
    {X : Finset (Fin d → ℝ)}
    (hhit : ∀ B ∈ testBoxFamily d k hk, (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty) :
    (smallCoordFamily k X).card = d := by
  classical
  rw [smallCoordFamily_def,
    Finset.card_image_of_injective _ (injective_smallCoordSlice hk hkd hhit),
    Finset.card_univ, Fintype.card_fin]

/-- When $2^{k - 2} + 1 \le d$ and $X$ intersects every test box in $\mathcal{B}$, the family
$\mathcal{F} = \{F_1, \dots, F_d\}$ of small-coordinate slices is $2^{k - 2}$-cover-free. -/
theorem isCoverFree_smallCoordFamily {d k : ℕ} (hk : 2 ≤ k) (hkd : 2 ^ (k - 2) + 1 ≤ d)
    {X : Finset (Fin d → ℝ)}
    (hhit : ∀ B ∈ testBoxFamily d k hk, (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty) :
    (smallCoordFamily k X).IsCoverFree (2 ^ (k - 2)) := by
  classical
  have hinj := injective_smallCoordSlice hk hkd hhit
  rw [Finset.isCoverFree_def]
  refine ⟨fun F hF ↦ ?_, fun F hF ℬ hℬ hℬ_card ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := mem_smallCoordFamily_iff.mp hF
    have hcard_le : 2 ^ (k - 2) ≤ ((Finset.univ : Finset (Fin d)).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcard_le
    have hj_notMem : j ∉ A := fun h ↦ (Finset.mem_erase.mp (hA_sub h)).1 rfl
    obtain ⟨x, hx, _⟩ := exists_mem_smallCoordSlice_notMem hk hhit hA_card hj_notMem
    exact ⟨x, hx⟩
  · obtain ⟨j, rfl⟩ := mem_smallCoordFamily_iff.mp hF
    let A₀ : Finset (Fin d) :=
      (Finset.univ : Finset (Fin d)).filter fun i ↦ smallCoordSlice k X i ∈ ℬ
    have hj_not_A₀ : j ∉ A₀ := fun hj_mem ↦
      (hℬ (smallCoordSlice k X j) (Finset.mem_filter.mp hj_mem).2).2 rfl
    have hA₀_sub_erase : A₀ ⊆ (Finset.univ : Finset (Fin d)).erase j :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ A₀, hj_not_A₀⟩
    have hA₀_image : A₀.image (smallCoordSlice k X) = ℬ := by
      ext G
      simp only [A₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hG ↦ ?_⟩
      obtain ⟨i, rfl⟩ := mem_smallCoordFamily_iff.mp (hℬ G hG).1
      exact ⟨i, hG, rfl⟩
    have hA₀_card : A₀.card ≤ 2 ^ (k - 2) := by
      have heq_card : A₀.card = ℬ.card := by
        rw [← hA₀_image, Finset.card_image_of_injective _ hinj]
      omega
    have hsdiff_card :
        2 ^ (k - 2) - A₀.card ≤ (((Finset.univ : Finset (Fin d)).erase j) \ A₀).card := by
      rw [Finset.card_sdiff_of_subset hA₀_sub_erase,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hsdiff_card
    let A : Finset (Fin d) := A₀ ∪ A₁
    have hdisj : Disjoint A₀ A₁ :=
      Finset.disjoint_right.mpr fun i hi₁ ↦ (Finset.mem_sdiff.mp (hA₁_sub hi₁)).2
    have hA_card : A.card = 2 ^ (k - 2) := by
      rw [Finset.card_union_of_disjoint hdisj, hA₁_card]
      omega
    have hj_notMem : j ∉ A := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hj_not_A₀ h
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hA₁_sub h)).1).1 rfl
    obtain ⟨x, hxj, hxA⟩ := exists_mem_smallCoordSlice_notMem hk hhit hA_card hj_notMem
    refine ⟨x, hxj, fun G hG hxG ↦ ?_⟩
    obtain ⟨i, rfl⟩ := mem_smallCoordFamily_iff.mp (hℬ G hG).1
    have hi_A₀ : i ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hG⟩
    exact hxA i (Finset.mem_union_left A₁ hi_A₀) hxG

/-! ### Compiled proof-step counterexample at $k = 2$, $\varepsilon = 1 / 4$ -/

/-- Compiled proof-step counterexample at $d = 2$, $k = 2$, $\varepsilon = 1 / 4$ (`main.tex`
lines `184`, `197`, `213`): the $5$-point set
$X = \{(1/4, 1/2), (3/4, 1/2), (1/2, 1/4), (1/2, 3/4), (1/2, 1/2)\} \subseteq [0, 1]^2$ satisfies
$\mathrm{disp}(X) \le 1 / 4$ (indeed $= 1/4$) while remaining disjoint from every open test box
$B \in \mathcal{B}$ for $k = 2$. -/
theorem testBoxFamily_two_disjoint_counterexample :
    ∃ X : Finset (Fin 2 → ℝ),
      (X : Set (Fin 2 → ℝ)) ⊆ unitCube 2 ∧
        dispersion 2 (X : Set (Fin 2 → ℝ)) ≤ 1 / 4 ∧
        ∀ B ∈ testBoxFamily 2 2 le_rfl, Disjoint (Box.Ioo B) (X : Set (Fin 2 → ℝ)) := by
  classical
  let p₁ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let p₂ : Fin 2 → ℝ := ![3 / 4, 1 / 2]
  let p₃ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let p₄ : Fin 2 → ℝ := ![1 / 2, 3 / 4]
  let p₅ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let X : Finset (Fin 2 → ℝ) := {p₁, p₂, p₃, p₄, p₅}
  refine ⟨X, ?_, ?_, ?_⟩
  · intro x hx
    simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact mem_unitCube.mpr fun i ↦ by fin_cases i <;> norm_num [p₁, p₂, p₃, p₄, p₅]
  · rw [dispersion_def]
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨B, ⟨hB_unit, hB_disj⟩, rfl⟩
    dsimp only
    have hp_not : ∀ p ∈ ({p₁, p₂, p₃, p₄, p₅} : Set (Fin 2 → ℝ)), p ∉ Box.Ioo B := fun p hp hpB ↦
      Set.disjoint_left.mp hB_disj hpB (by
        simpa [X, Finset.coe_insert, Finset.coe_singleton] using hp)
    have hp₁ : p₁ ∉ Box.Ioo B := hp_not p₁ (by simp)
    have hp₂ : p₂ ∉ Box.Ioo B := hp_not p₂ (by simp)
    have hp₃ : p₃ ∉ Box.Ioo B := hp_not p₃ (by simp)
    have hp₄ : p₄ ∉ Box.Ioo B := hp_not p₄ (by simp)
    have hp₅ : p₅ ∉ Box.Ioo B := hp_not p₅ (by simp)
    have hbox0 : B.lower 0 < B.upper 0 := B.lower_lt_upper 0
    have hbox1 : B.lower 1 < B.upper 1 := B.lower_lt_upper 1
    have h0 := isUnitSubbox_iff.mp hB_unit 0
    have h1 := isUnitSubbox_iff.mp hB_unit 1
    have hm : ∀ (p : Fin 2 → ℝ), p ∉ Box.Ioo B →
        (p 0 ≤ B.lower 0 ∨ B.upper 0 ≤ p 0) ∨ (p 1 ≤ B.lower 1 ∨ B.upper 1 ≤ p 1) := by
      intro p hp
      rw [mem_box_Ioo] at hp
      push Not at hp
      obtain ⟨i, hi⟩ := hp
      fin_cases i
      · left; by_cases hlt : B.lower 0 < p 0
        · right; exact hi hlt
        · left; exact not_lt.mp hlt
      · right; by_cases hlt : B.lower 1 < p 1
        · right; exact hi hlt
        · left; exact not_lt.mp hlt
    have hq₁ := hm p₁ hp₁
    have hq₂ := hm p₂ hp₂
    have hq₃ := hm p₃ hp₃
    have hq₄ := hm p₄ hp₄
    have hq₅ := hm p₅ hp₅
    simp only [p₁, p₂, p₃, p₄, p₅, Matrix.cons_val_zero, Matrix.cons_val_one] at hq₁ hq₂ hq₃ hq₄ hq₅
    have hinterval : ∀ a b : ℝ, a ≤ b →
        ((1 / 2 : ℝ) ≤ a ∨ b ≤ 1 / 2) →
        ((1 / 4 : ℝ) ≤ a ∨ b ≤ 1 / 4) →
        ((3 / 4 : ℝ) ≤ a ∨ b ≤ 3 / 4) →
        0 ≤ a → b ≤ 1 →
        b - a ≤ 1 / 4 := by
      intro a b hab h5 h14 h34 ha0 hb1
      rcases h5 with h5a | h5b <;> rcases h14 with h14a | h14b <;> rcases h34 with h34a | h34b <;>
        linarith
    have hor : (B.upper 0 - B.lower 0 ≤ 1 / 2 ∧ B.upper 1 - B.lower 1 ≤ 1 / 2) ∨
        (B.upper 0 - B.lower 0 ≤ 1 / 4) ∨ (B.upper 1 - B.lower 1 ≤ 1 / 4) := by
      by_cases h0_cov : B.lower 0 < 1 / 2 ∧ 1 / 2 < B.upper 0
      · have h0_not : ¬ ((1 / 2 : ℝ) ≤ B.lower 0 ∨ B.upper 0 ≤ 1 / 2) := by
          rintro (h | h) <;> linarith
        have h3_1 : (1 / 4 : ℝ) ≤ B.lower 1 ∨ B.upper 1 ≤ 1 / 4 := hq₃.resolve_left h0_not
        have h4_1 : (3 / 4 : ℝ) ≤ B.lower 1 ∨ B.upper 1 ≤ 3 / 4 := hq₄.resolve_left h0_not
        have h5_1 : (1 / 2 : ℝ) ≤ B.lower 1 ∨ B.upper 1 ≤ 1 / 2 := hq₅.resolve_left h0_not
        right; right
        exact hinterval (B.lower 1) (B.upper 1) hbox1.le h5_1 h3_1 h4_1 h1.1 h1.2
      · have h0_split : (1 / 2 : ℝ) ≤ B.lower 0 ∨ B.upper 0 ≤ 1 / 2 := by
          by_cases hl : B.lower 0 < 1 / 2
          · right; exact not_lt.mp fun hu ↦ h0_cov ⟨hl, hu⟩
          · left; exact not_lt.mp hl
        have h0_half : B.upper 0 - B.lower 0 ≤ 1 / 2 := by
          rcases h0_split with hl | hu <;> linarith
        by_cases h1_cov : B.lower 1 < 1 / 2 ∧ 1 / 2 < B.upper 1
        · have h1_not : ¬ ((1 / 2 : ℝ) ≤ B.lower 1 ∨ B.upper 1 ≤ 1 / 2) := by
            rintro (h | h) <;> linarith
          have h1_0 : (1 / 4 : ℝ) ≤ B.lower 0 ∨ B.upper 0 ≤ 1 / 4 := hq₁.resolve_right h1_not
          have h2_0 : (3 / 4 : ℝ) ≤ B.lower 0 ∨ B.upper 0 ≤ 3 / 4 := hq₂.resolve_right h1_not
          right; left
          exact hinterval (B.lower 0) (B.upper 0) hbox0.le h0_split h1_0 h2_0 h0.1 h0.2
        · have h1_split : (1 / 2 : ℝ) ≤ B.lower 1 ∨ B.upper 1 ≤ 1 / 2 := by
            by_cases hl : B.lower 1 < 1 / 2
            · right; exact not_lt.mp fun hu ↦ h1_cov ⟨hl, hu⟩
            · left; exact not_lt.mp hl
          have h1_half : B.upper 1 - B.lower 1 ≤ 1 / 2 := by
            rcases h1_split with hl | hu <;> linarith
          left; exact ⟨h0_half, h1_half⟩
    rw [volume_real_Ioo, Fin.prod_univ_two]
    have hl0 : 0 ≤ B.upper 0 - B.lower 0 := (sub_pos.mpr hbox0).le
    have hl1 : 0 ≤ B.upper 1 - B.lower 1 := (sub_pos.mpr hbox1).le
    have hu0 : B.upper 0 - B.lower 0 ≤ 1 := by linarith
    have hu1 : B.upper 1 - B.lower 1 ≤ 1 := by linarith
    rcases hor with ⟨h0_half, h1_half⟩ | h0_q | h1_q <;> nlinarith
  · intro B hB
    obtain ⟨A, hA_card, j, hj, rfl⟩ := mem_testBoxFamily_iff.mp hB
    rw [Set.disjoint_right]
    intro x hxX hxB
    have hxm := (mem_Ioo_testBox_iff hj).mp hxB
    have hpow1 : (2 : ℝ) ^ (1 - ((2 : ℕ) : ℤ)) = 1 / 2 := by norm_num
    rw [hpow1] at hxm
    have hA1 : A.card = 1 := by simpa using hA_card
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hA1
    have hiA : i ∈ A := by rw [hi_eq]; exact Finset.mem_singleton_self i
    have hij : i ≠ j := fun h ↦ hj (h ▸ hiA)
    have hxj_lt : x j < 1 / 2 := hxm.1.2
    have hxi_gt : 1 / 2 < x i := (hxm.2.1 i hiA).1
    simp only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hxX
    fin_cases j <;> fin_cases i
    · exact absurd rfl hij
    · rcases hxX with rfl | rfl | rfl | rfl | rfl
      · norm_num [p₁] at hxi_gt
      · norm_num [p₂] at hxj_lt
      · norm_num [p₃] at hxj_lt
      · norm_num [p₄] at hxj_lt
      · norm_num [p₅] at hxj_lt
    · rcases hxX with rfl | rfl | rfl | rfl | rfl
      · norm_num [p₁] at hxj_lt
      · norm_num [p₂] at hxj_lt
      · norm_num [p₃] at hxi_gt
      · norm_num [p₄] at hxj_lt
      · norm_num [p₅] at hxj_lt
    · exact absurd rfl hij

/-! ### The $k = 2$ ($\varepsilon \in (1/8, 1/4]$) bound -/

private lemma log_div_log_two_lt_card_of_nonempty_subsets {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    {X : Finset α} {ℱ : Finset (Finset α)} (hsub : ∀ F ∈ ℱ, F ⊆ X)
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hcard : ℱ.card = d) :
    Real.log (d : ℝ) / Real.log 2 < (X.card : ℝ) := by
  classical
  have hℱ_pow : ℱ ⊆ X.powerset.erase ∅ := fun F hF ↦
    Finset.mem_erase.mpr ⟨(hne F hF).ne_empty, Finset.mem_powerset.mpr (hsub F hF)⟩
  have hle : d ≤ (X.powerset.erase ∅).card := hcard ▸ Finset.card_le_card hℱ_pow
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset X), Finset.card_powerset] at hle
  have hpow_pos : 1 ≤ 2 ^ X.card := Nat.one_le_two_pow
  have hlt_pow : d < 2 ^ X.card := by omega
  have hlt_real : (d : ℝ) < (2 : ℝ) ^ X.card := by exact_mod_cast hlt_pow
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog_lt : Real.log (d : ℝ) < (X.card : ℝ) * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log hd_pos hlt_real
  exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr hlog_lt

/-- For $d \ge 2$, any finite point set $X \subseteq \mathbb{R}^d$ that intersects every test box in
$\mathcal{B}$ for $k = 2$ satisfies $\frac{\log d}{\log 2} < \#X$. -/
theorem log_div_log_two_lt_card_of_hit_testBoxFamily_two {d : ℕ} (hd : 2 ≤ d)
    {X : Finset (Fin d → ℝ)}
    (hhit : ∀ B ∈ testBoxFamily d 2 le_rfl, (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty) :
    Real.log (d : ℝ) / Real.log 2 < (X.card : ℝ) := by
  have hcf := isCoverFree_smallCoordFamily le_rfl hd hhit
  refine log_div_log_two_lt_card_of_nonempty_subsets (by omega) ?_
    (fun F hF ↦ hcf.nonempty_of_mem hF) (card_smallCoordFamily le_rfl hd hhit)
  intro F hF
  obtain ⟨j, rfl⟩ := mem_smallCoordFamily_iff.mp hF
  exact smallCoordSlice_subset 2 X j

/-- For $d \ge 2$, any finite point set $X \subseteq \mathbb{R}^d$ with
$\mathrm{disp}(X) \le 1 / 4$ satisfies $\frac{\log d}{\log 2} < \#X$. -/
theorem log_div_log_two_lt_card_of_dispersion_le_one_fourth {d : ℕ} (hd : 2 ≤ d)
    {X : Finset (Fin d → ℝ)} (hdisp : dispersion d (X : Set (Fin d → ℝ)) ≤ 1 / 4) :
    Real.log (d : ℝ) / Real.log 2 < (X.card : ℝ) := by
  classical
  let coords : Finset ℝ :=
    ((X ×ˢ (Finset.univ : Finset (Fin d))).image fun p ↦ p.1 p.2).filter fun v ↦ 1 / 2 < v
  let S' : Finset ℝ := insert (1 : ℝ) coords
  have hS'_ne : S'.Nonempty := Finset.insert_nonempty _ _
  let b : ℝ := S'.min' hS'_ne
  have hb_gt_half : 1 / 2 < b := by
    have hb_mem : b ∈ S' := Finset.min'_mem S' hS'_ne
    rcases Finset.mem_insert.mp hb_mem with h1 | hc
    · linarith
    · exact (Finset.mem_filter.mp hc).2
  have hb_le_one : b ≤ 1 := Finset.min'_le S' 1 (Finset.mem_insert_self 1 coords)
  have hle_half_of_lt_b : ∀ x ∈ X, ∀ j : Fin d, x j < b → x j ≤ 1 / 2 := by
    intro x hx j hlt
    by_contra hgt
    push Not at hgt
    have hmem : x j ∈ S' := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x, j), Finset.mem_product.mpr ⟨hx, Finset.mem_univ j⟩, rfl⟩, hgt⟩)
    linarith [Finset.min'_le S' (x j) hmem]
  let u : ℝ := (1 / 2 + b) / 2
  have hu_gt_half : 1 / 2 < u := by dsimp [u]; linarith
  have hu_lt_b : u < b := by dsimp [u]; linarith
  have hu_le_one : u ≤ 1 := hu_lt_b.le.trans hb_le_one
  let E : Fin d → Finset (Fin d → ℝ) := fun j ↦ X.filter fun x ↦ x j ≤ 1 / 2
  have hex_sep : ∀ {j i : Fin d}, j ≠ i → ∃ x ∈ E j, x ∉ E i := by
    intro j i hji
    let B : Box (Fin d) :=
      { lower := fun m ↦ if m = j then 0 else if m = i then 1 / 2 else 0
        upper := fun m ↦ if m = j then u else 1
        lower_lt_upper := fun m ↦ by
          split_ifs
          · linarith
          · norm_num
          · exact zero_lt_one }
    have hB_unit : IsUnitSubbox B := isUnitSubbox_iff.mpr fun m ↦ by
      dsimp [B]
      split_ifs
      · exact ⟨le_rfl, hu_le_one⟩
      · exact ⟨by norm_num, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    have hvol : MeasureTheory.volume.real (Box.Ioo B) = u / 2 := by
      have hi_erase : i ∈ (Finset.univ : Finset (Fin d)).erase j :=
        Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      rw [volume_real_Ioo, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_erase]
      have hj_term : B.upper j - B.lower j = u := by simp [B]
      have hi_term : B.upper i - B.lower i = 1 / 2 := by
        simp only [B, hji.symm, ↓reduceIte]
        norm_num
      have hrest : ∏ m ∈ ((Finset.univ : Finset (Fin d)).erase j).erase i,
          (B.upper m - B.lower m) = 1 := by
        refine Finset.prod_eq_one fun m hm ↦ ?_
        have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
        have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        simp [B, hmj, hmi]
      rw [hj_term, hi_term, hrest]
      ring
    have hlt_vol : dispersion d (X : Set (Fin d → ℝ)) < MeasureTheory.volume.real (Box.Ioo B) := by
      rw [hvol]
      linarith
    obtain ⟨x, hxB, hxX⟩ := not_disjoint_of_dispersion_lt hB_unit hlt_vol
    have hxj : x j < u := by simpa [B] using (mem_box_Ioo.mp hxB j).2
    have hxi : 1 / 2 < x i := by simpa [B, hji.symm] using (mem_box_Ioo.mp hxB i).1
    refine ⟨x, Finset.mem_filter.mpr ⟨hxX, hle_half_of_lt_b x hxX j (hxj.trans hu_lt_b)⟩, ?_⟩
    intro hxEi
    linarith [(Finset.mem_filter.mp hxEi).2]
  have hE_inj : Function.Injective E := by
    intro j₁ j₂ heq
    by_contra hne
    obtain ⟨x, hx₁, hx₂⟩ := hex_sep hne
    exact hx₂ (heq ▸ hx₁)
  let ℱ : Finset (Finset (Fin d → ℝ)) := (Finset.univ : Finset (Fin d)).image E
  refine log_div_log_two_lt_card_of_nonempty_subsets (ℱ := ℱ) (by omega) ?_ ?_ ?_
  · intro F hF
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    exact Finset.filter_subset _ _
  · intro F hF
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨i, hji⟩ : ∃ i : Fin d, j ≠ i := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hj0]; exact Fin.ne_of_val_ne (by norm_num)⟩
      · exact ⟨⟨0, by omega⟩, hj0⟩
    obtain ⟨x, hx, _⟩ := hex_sep hji
    exact ⟨x, hx⟩
  · rw [Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin]

/-- Analytic inequality for the $k = 2$ regime: for $d \ge 2$ and $\varepsilon \in (1/8, 1/4]$,
$\frac{3}{64} \cdot \frac{\log d}{\varepsilon^2 \log(1 / \varepsilon)} < \frac{\log d}{\log 2}$. -/
theorem three_div_sixty_four_mul_log_lt {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_gt : 1 / 8 < ε) (hε_le : ε ≤ 1 / 4) :
    (3 / 64 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) <
      Real.log (d : ℝ) / Real.log 2 := by
  have hε_pos : 0 < ε := by linarith
  have hinv_gt_one : 1 < 1 / ε := (one_lt_div hε_pos).mpr (by linarith)
  have hlog_inv_pos : 0 < Real.log (1 / ε) := Real.log_pos hinv_gt_one
  have hlog_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_gt_one : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt_one
  set t : ℝ := 8 * ε
  have ht_gt_one : 1 < t := by dsimp [t]; linarith
  have ht_le_two : t ≤ 2 := by dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hlog_eq : Real.log (1 / ε) = 3 * Real.log 2 - Real.log t := by
    have hdiv_eq : 1 / ε = 8 / t := by
      dsimp [t]
      field_simp
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      ring
    rw [hdiv_eq, Real.log_div (by norm_num) ht_pos.ne', hlog8]
  have hdenom_eq : 64 * (ε ^ 2 * Real.log (1 / ε)) = t ^ 2 * (3 * Real.log 2 - Real.log t) := by
    rw [hlog_eq]
    dsimp [t]
    ring
  have hlog_t_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 :=
    (by norm_num : (0.693 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hcore : 3 * Real.log 2 < t ^ 2 * (3 * Real.log 2 - Real.log t) := by
    have hstep1 : t ^ 2 * (3 * Real.log 2 - (t - 1)) ≤ t ^ 2 * (3 * Real.log 2 - Real.log t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hquad : t ^ 2 < 3 * Real.log 2 * (t + 1) := by nlinarith
    have hfac : t ^ 2 * (3 * Real.log 2 - (t - 1)) - 3 * Real.log 2 =
        (t - 1) * (3 * Real.log 2 * (t + 1) - t ^ 2) := by ring
    have hpos_diff : 0 < t ^ 2 * (3 * Real.log 2 - (t - 1)) - 3 * Real.log 2 := by
      rw [hfac]
      exact mul_pos (by linarith) (by linarith)
    linarith
  rw [div_lt_div_iff₀ (by positivity) hlog_two_pos]
  nlinarith

/-- Dispersion lower bound in the $k = 2$ regime: for $d \ge 2$, $\varepsilon \in (1/8, 1/4]$, and
any finite point set $X \subseteq \mathbb{R}^d$ with $\mathrm{disp}(X) \le \varepsilon$,
$\frac{3}{64} \cdot \frac{\log d}{\varepsilon^2 \log(1 / \varepsilon)} < \#X$. -/
theorem card_gt_of_dispersion_le_of_gt_one_eighth {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_gt : 1 / 8 < ε) (hε_le : ε ≤ 1 / 4) {X : Finset (Fin d → ℝ)}
    (hdisp : dispersion d (X : Set (Fin d → ℝ)) ≤ ε) :
    (3 / 64 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) < (X.card : ℝ) :=
  (three_div_sixty_four_mul_log_lt hd hε_gt hε_le).trans
    (log_div_log_two_lt_card_of_dispersion_le_one_fourth hd (hdisp.trans hε_le))

end Papers.arxiv_2311_10666
