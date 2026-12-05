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

public import PaperLib.Combinatorics.SetFamily.AlonAsodi
public import Papers.arxiv_2311_10666.TestBoxes

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Lower Bounds on Inverse Minimal Dispersion and Minimal Dispersion

This module completes the proof of the main lower bound on the inverse minimal dispersion
$N(\varepsilon, d)$ (including the explicit constant $c = 1 / 1920$) and deduces the corresponding
high-dimensional lower bound on the minimal dispersion $\mathrm{disp}^*(n, d)$, together with
benchmark evaluations and joint intended-domain non-vacuity witnesses, from Sections 1 and 2 of
M. Trödler, J. Volec, and J. Vybíral, *A tight lower bound on the minimal dispersion*,
`arXiv:2311.10666` (`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Benchmark evaluations and basic inverse minimal dispersion bounds**:
  - `Papers.«arxiv-2311.10666».minDispersion_one`,
    `Papers.«arxiv-2311.10666».one_le_invMinDispersion`.
- **The $k \ge 3$ ($\varepsilon \le 1/8$) Alon–Asodi regime and unified point-set bound**:
  - `Papers.«arxiv-2311.10666».isCoverFree_smallCoordFamily_dyadicExp`,
    `Papers.«arxiv-2311.10666».log_div_three_le_log_sub_half_sqrt`,
    `Papers.«arxiv-2311.10666».dyadicExp_mul_log_sub_half_sqrt_le`,
    `Papers.«arxiv-2311.10666».alon_asodi_dyadicExp_lt_card_of_dispersion_le`,
    `Papers.«arxiv-2311.10666».alon_asodi_dyadicExp_bounds_of_dispersion_le`,
    `Papers.«arxiv-2311.10666».card_gt_of_dispersion_le_of_le_one_eighth`,
    `Papers.«arxiv-2311.10666».card_gt_of_dispersion_le`.
- **Main lower bound on $N(\varepsilon, d)$ and explicit constant $c = 1 / 1920$**:
  - `Papers.«arxiv-2311.10666».lt_invMinDispersion_of_le_one_fourth`,
    `Papers.«arxiv-2311.10666».exists_pos_lt_invMinDispersion`.
- **High-dimensional lower bound on minimal dispersion $\mathrm{disp}^*(n, d)$**:
  - `Papers.«arxiv-2311.10666».two_le_of_two_mul_log_le`,
    `Papers.«arxiv-2311.10666».lt_minDispersion_of_two_mul_log_le`,
    `Papers.«arxiv-2311.10666».le_minDispersion_of_two_mul_log_le`,
    `Papers.«arxiv-2311.10666».exists_pos_le_minDispersion`.
- **Intended-domain joint non-vacuity witnesses**:
  - `Papers.«arxiv-2311.10666».exists_main_theorem_alon_asodi_regime_witness`,
    `Papers.«arxiv-2311.10666».exists_minDispersion_corollary_regime_witness`.

## Source correspondence

- Section 1 (`main.tex`, `lines 103–138`):
  - Main lower bound on $N(\varepsilon, d)$ (`\label{thm:main}`, `\label{eq:mainthm}`,
    `lines 103–110`) and explicit constant $c = 1 / 1920$ (`line 132`):
    `Papers.«arxiv-2311.10666».exists_pos_lt_invMinDispersion`,
    `Papers.«arxiv-2311.10666».lt_invMinDispersion_of_le_one_fourth`.
  - Lower bound on minimal dispersion $\mathrm{disp}^*(n, d)$ (`lines 123–127`):
    `Papers.«arxiv-2311.10666».two_le_of_two_mul_log_le`,
    `Papers.«arxiv-2311.10666».lt_minDispersion_of_two_mul_log_le`,
    `Papers.«arxiv-2311.10666».le_minDispersion_of_two_mul_log_le`,
    `Papers.«arxiv-2311.10666».exists_pos_le_minDispersion`.
- Section 2 (`main.tex`, `lines 163–165, 197–224`):
  - $2^{k - 2}$-cover-freeness of $\{F_1, \dots, F_d\}$ at $k = \mathrm{dyadicExp}(\varepsilon)$
    (`lines 163–165, 197–203`):
    `Papers.«arxiv-2311.10666».isCoverFree_smallCoordFamily_dyadicExp`.
  - Application of the Alon–Asodi bound in the $k \ge 3$ ($\varepsilon \le 1/8$) regime, logarithmic
    estimate $\log(d - \sqrt{d}/2) \ge (\log d)/3$, and unified bound `#X > (1/1920) ...`
    (`lines 214–224`): `Papers.«arxiv-2311.10666».log_div_three_le_log_sub_half_sqrt`,
    `Papers.«arxiv-2311.10666».dyadicExp_mul_log_sub_half_sqrt_le`,
    `Papers.«arxiv-2311.10666».alon_asodi_dyadicExp_lt_card_of_dispersion_le`,
    `Papers.«arxiv-2311.10666».alon_asodi_dyadicExp_bounds_of_dispersion_le`,
    `Papers.«arxiv-2311.10666».card_gt_of_dispersion_le_of_le_one_eighth`,
    `Papers.«arxiv-2311.10666».card_gt_of_dispersion_le`.
-/

public section

namespace Papers.arxiv_2311_10666

open BoxIntegral MeasureTheory Set

/-! ### Benchmark evaluations and basic `invMinDispersion` properties -/

/-- For every dimension $d \ge 1$, the minimal dispersion of $1$-point subsets of $[0, 1]^d$ is
$1 / 2$, attained by the center point $(1/2, \dots, 1/2)$. -/
theorem minDispersion_one {d : ℕ} (hd : 1 ≤ d) : minDispersion 1 d = 1 / 2 := by
  refine le_antisymm ?_ (by
    have h := one_div_succ_le_minDispersion hd 1
    norm_num at h
    exact h)
  let c : Fin d → ℝ := fun _ ↦ 1 / 2
  have hc_sub : (({c} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ unitCube d := by
    intro x hx
    rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hx)]
    exact mem_unitCube.mpr fun _ ↦ by dsimp [c]; norm_num
  refine (minDispersion_le_of_card_eq hc_sub (Finset.card_singleton c)).trans ?_
  rw [dispersion_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨B, ⟨hB_unit, hB_disj⟩, rfl⟩
  dsimp only
  have hc_notMem : c ∉ Box.Ioo B := fun hcB ↦
    Set.disjoint_right.mp hB_disj (Finset.mem_coe.mpr (Finset.mem_singleton_self c)) hcB
  rw [mem_box_Ioo, not_forall] at hc_notMem
  obtain ⟨i₀, hi₀⟩ := hc_notMem
  have hbi₀ := isUnitSubbox_iff.mp hB_unit i₀
  have hi₀_len : B.upper i₀ - B.lower i₀ ≤ 1 / 2 := by
    by_cases hlow : B.lower i₀ < 1 / 2
    · have hup : B.upper i₀ ≤ 1 / 2 := not_lt.mp fun hup ↦ hi₀ ⟨hlow, hup⟩
      linarith
    · linarith
  rw [volume_real_Ioo, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest_le : ∏ i ∈ Finset.univ.erase i₀, (B.upper i - B.lower i) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ ↦ (sub_pos.mpr (B.lower_lt_upper i)).le) fun i _ ↦ ?_
    have hi := isUnitSubbox_iff.mp hB_unit i
    linarith
  have hrest_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, (B.upper i - B.lower i) :=
    Finset.prod_nonneg fun i _ ↦ (sub_pos.mpr (B.lower_lt_upper i)).le
  exact (mul_le_mul hi₀_len hrest_le hrest_nonneg (by norm_num)).trans_eq (mul_one _)

/-- For $d \ge 1$ and $\varepsilon \in (0, 1)$, the inverse minimal dispersion satisfies
$1 \le N(\varepsilon, d)$. -/
theorem one_le_invMinDispersion {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    1 ≤ invMinDispersion ε d := by
  refine Nat.succ_le_of_lt ((lt_invMinDispersion_iff hd hε_pos).mpr ?_)
  rwa [minDispersion_zero hd]

/-! ### The $k \ge 3$ ($\varepsilon \le 1/8$) Alon–Asodi regime and unified point-set bound -/

/-- For $d \ge 2$, $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$, and any finite point set
$X \subseteq \mathbb{R}^d$ intersecting every test box in $\mathcal{B}$ at
$k = \mathrm{dyadicExp}(\varepsilon)$, the small-coordinate family
$\mathcal{F} = \{F_1, \dots, F_d\}$ is $2^{\mathrm{dyadicExp}(\varepsilon) - 2}$-cover-free. -/
theorem isCoverFree_smallCoordFamily_dyadicExp {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 4) {X : Finset (Fin d → ℝ)}
    (hhit : ∀ B ∈ testBoxFamily d (dyadicExp ε)
      (two_le_dyadicExp (lt_of_lt_of_le (by positivity) hε_ge) hε_le),
        (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty) :
    (smallCoordFamily (dyadicExp ε) X).IsCoverFree (2 ^ (dyadicExp ε - 2)) :=
  isCoverFree_smallCoordFamily _ (two_pow_dyadicExp_sub_two_add_one_le hd hε_ge hε_le) hhit

/-- For every integer $d \ge 2$, $\frac{\log d}{3} \le \log(d - \sqrt{d} / 2)$. -/
theorem log_div_three_le_log_sub_half_sqrt {d : ℕ} (hd : 2 ≤ d) :
    Real.log (d : ℝ) / 3 ≤ Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set t : ℝ := Real.sqrt (d : ℝ)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg (d : ℝ)
  have ht_sq : t ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have h8d_le : 8 * (d : ℝ) ≤ (2 * (d : ℝ) - t) ^ 3 := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · norm_num at ht_sq ⊢
      have h25 : 25 * t ≤ 36 := by nlinarith
      have hexp : (4 - t) ^ 3 = 64 - 48 * t + 12 * t ^ 2 - t ^ 2 * t := by ring
      rw [hexp, ht_sq]
      linarith
    · have hd3_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      have ht_gt : (3 / 2 : ℝ) < t := by nlinarith
      have h2t : (2 : ℝ) < 2 * t - 1 := by linarith
      have hcube : (8 : ℝ) < (2 * t - 1) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < (2 * t - 1) ^ 3 := pow_lt_pow_left₀ h2t (by norm_num) (by norm_num)
      have ht_cube : 8 < t * (2 * t - 1) ^ 3 := by nlinarith
      calc 8 * (d : ℝ) = t ^ 2 * 8 := by rw [ht_sq]; ring
        _ ≤ t ^ 2 * (t * (2 * t - 1) ^ 3) :=
            mul_le_mul_of_nonneg_left ht_cube.le (sq_nonneg t)
        _ = (2 * (d : ℝ) - t) ^ 3 := by rw [← ht_sq]; ring
  have hcube_ge : (d : ℝ) ≤ ((d : ℝ) - t / 2) ^ 3 := by linarith
  have hsub_pos : 0 < (d : ℝ) - t / 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht_lt : t < (d : ℝ) := by nlinarith
    linarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hlog := Real.log_le_log hd_pos hcube_ge
  rw [Real.log_pow] at hlog
  linarith

private lemma dyadicExp_pow_identities_of_three_le {k : ℕ} (hk3 : 3 ≤ k) :
    ((2 ^ (k - 2) : ℕ) : ℝ) = (2 : ℝ) ^ (k - 2) ∧
      ((2 ^ (k - 2) : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * k - 4) ∧
      ((2 ^ (k - 2) : ℕ) : ℝ) / 2 = (2 : ℝ) ^ (k - 3) := by
  refine ⟨by norm_cast, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    congr 1
    omega
  · rw [Nat.cast_pow, Nat.cast_ofNat, show k - 2 = (k - 3) + 1 by omega, pow_succ]
    ring

private lemma pos_and_three_le_dyadicExp_of_le_one_eighth {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 8) :
    0 < ε ∧ ε ≤ 1 / 4 ∧ 3 ≤ dyadicExp ε := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
  have hε_le4 : ε ≤ 1 / 4 := hε_le.trans (by norm_num)
  exact ⟨hε_pos, hε_le4, (three_le_dyadicExp_iff hε_pos hε_le4).mpr hε_le⟩

/-- Monotonicity step in the $k \ge 3$ ($\varepsilon \le 1/8$) regime: since
$2^{\mathrm{dyadicExp}(\varepsilon) - 3} \le \sqrt{d} / 2$, replacing $2^{k - 3}$ by $\sqrt{d} / 2$
decreases the Alon–Asodi expression. -/
theorem dyadicExp_mul_log_sub_half_sqrt_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 8) :
    (1 / 10 : ℝ) * ((2 : ℝ) ^ (2 * dyadicExp ε - 4) *
      Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) /
        Real.log ((2 : ℝ) ^ (dyadicExp ε - 2))) ≤
      (1 / 10 : ℝ) * ((2 : ℝ) ^ (2 * dyadicExp ε - 4) *
        Real.log ((d : ℝ) - (2 : ℝ) ^ (dyadicExp ε - 3)) /
          Real.log ((2 : ℝ) ^ (dyadicExp ε - 2))) := by
  obtain ⟨_, hε_le4, hk3⟩ := pos_and_three_le_dyadicExp_of_le_one_eighth hd hε_ge hε_le
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  have hpow_le_sqrt :=
    two_pow_dyadicExp_sub_two_le_sqrt (le_trans (by norm_num : 1 ≤ 2) hd) hε_ge hε_le4
  have hdiv_eq := (dyadicExp_pow_identities_of_three_le hk3).2.2
  have hpow3_le : (2 : ℝ) ^ (dyadicExp ε - 3) ≤ Real.sqrt (d : ℝ) / 2 := by linarith
  have hsub_pos : 0 < (d : ℝ) - Real.sqrt (d : ℝ) / 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hlt : Real.sqrt (d : ℝ) < (d : ℝ) := by nlinarith
    linarith
  have hlog_le : Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) ≤
      Real.log ((d : ℝ) - (2 : ℝ) ^ (dyadicExp ε - 3)) :=
    Real.log_le_log hsub_pos (by linarith)
  have hr_gt_one : (1 : ℝ) < (2 : ℝ) ^ (dyadicExp ε - 2) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hlogr_pos : 0 < Real.log ((2 : ℝ) ^ (dyadicExp ε - 2)) := Real.log_pos hr_gt_one
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hlogr_pos.le

/-- Direct Alon–Asodi lower bound in the $k \ge 3$ ($\varepsilon \le 1/8$) regime: for $d \ge 2$,
$\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{8}$, and any finite point set
$X \subseteq \mathbb{R}^d$ with $\mathrm{disp}(X) \le \varepsilon$, setting
$k = \mathrm{dyadicExp}(\varepsilon)$ gives
$\frac{1}{10} \cdot \frac{2^{2k - 4} \log(d - 2^{k - 3})}{\log(2^{k - 2})} < \#X$. -/
theorem alon_asodi_dyadicExp_lt_card_of_dispersion_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 8) {X : Finset (Fin d → ℝ)}
    (hdisp : dispersion d (X : Set (Fin d → ℝ)) ≤ ε) :
    (1 / 10 : ℝ) * ((2 : ℝ) ^ (2 * dyadicExp ε - 4) *
      Real.log ((d : ℝ) - (2 : ℝ) ^ (dyadicExp ε - 3)) /
        Real.log ((2 : ℝ) ^ (dyadicExp ε - 2))) < (X.card : ℝ) := by
  obtain ⟨hε_pos, hε_le4, hk3⟩ := pos_and_three_le_dyadicExp_of_le_one_eighth hd hε_ge hε_le
  have hk2 : 2 ≤ dyadicExp ε := by omega
  have hε_zpow : ε ≤ (2 : ℝ) ^ (-(dyadicExp ε : ℤ)) := (dyadicExp_spec_zpow hε_pos hε_le4).2
  have hhit : ∀ B ∈ testBoxFamily d (dyadicExp ε) hk2,
      (Box.Ioo B ∩ (X : Set (Fin d → ℝ))).Nonempty := fun B hB ↦
    inter_testBox_nonempty_of_dispersion_le_of_three_le hk3 hε_zpow hdisp hB
  have hkd : 2 ^ (dyadicExp ε - 2) + 1 ≤ d :=
    two_pow_dyadicExp_sub_two_add_one_le hd hε_ge hε_le4
  have hcf := isCoverFree_smallCoordFamily hk2 hkd hhit
  have hcard_fam := card_smallCoordFamily hk2 hkd hhit
  have hsub_fam : ∀ F ∈ smallCoordFamily (dyadicExp ε) X, F ⊆ X := by
    intro F hF
    obtain ⟨j, rfl⟩ := mem_smallCoordFamily_iff.mp hF
    exact smallCoordSlice_subset (dyadicExp ε) X j
  have hr2 : 2 ≤ 2 ^ (dyadicExp ε - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (dyadicExp ε - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrd : ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    have hle := two_pow_dyadicExp_sub_two_le_sqrt (le_trans (by norm_num : 1 ≤ 2) hd) hε_ge hε_le4
    linarith
  have haa := hcf.alon_asodi_lt_card hd hr2 hrd hcard_fam hsub_fam
  obtain ⟨hid1, hid2, hid3⟩ := dyadicExp_pow_identities_of_three_le hk3
  rwa [hid2, hid3, hid1] at haa

/-- Both chained inequalities in the $k \ge 3$ ($\varepsilon \le 1/8$) Alon–Asodi step: for
$d \ge 2$, $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{8}$, and any finite point set
$X \subseteq \mathbb{R}^d$ with $\mathrm{disp}(X) \le \varepsilon$, setting
$k = \mathrm{dyadicExp}(\varepsilon)$ gives
$\frac{1}{10} \cdot \frac{2^{2k - 4} \log(d - \sqrt{d}/2)}{\log(2^{k - 2})} \le
\frac{1}{10} \cdot \frac{2^{2k - 4} \log(d - 2^{k - 3})}{\log(2^{k - 2})} < \#X$. -/
theorem alon_asodi_dyadicExp_bounds_of_dispersion_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 8) {X : Finset (Fin d → ℝ)}
    (hdisp : dispersion d (X : Set (Fin d → ℝ)) ≤ ε) :
    (1 / 10 : ℝ) * ((2 : ℝ) ^ (2 * dyadicExp ε - 4) *
      Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) /
        Real.log ((2 : ℝ) ^ (dyadicExp ε - 2))) ≤
      (1 / 10 : ℝ) * ((2 : ℝ) ^ (2 * dyadicExp ε - 4) *
        Real.log ((d : ℝ) - (2 : ℝ) ^ (dyadicExp ε - 3)) /
          Real.log ((2 : ℝ) ^ (dyadicExp ε - 2))) ∧
    (1 / 10 : ℝ) * ((2 : ℝ) ^ (2 * dyadicExp ε - 4) *
      Real.log ((d : ℝ) - (2 : ℝ) ^ (dyadicExp ε - 3)) /
        Real.log ((2 : ℝ) ^ (dyadicExp ε - 2))) < (X.card : ℝ) :=
  ⟨dyadicExp_mul_log_sub_half_sqrt_le hd hε_ge hε_le,
    alon_asodi_dyadicExp_lt_card_of_dispersion_le hd hε_ge hε_le hdisp⟩

/-- Dispersion lower bound in the $k \ge 3$ ($\varepsilon \le 1/8$) regime: for $d \ge 2$,
$\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{8}$, and any finite point set
$X \subseteq \mathbb{R}^d$ with $\mathrm{disp}(X) \le \varepsilon$,
$\frac{1}{1920} \cdot \frac{\log d}{\varepsilon^2 \log(1 / \varepsilon)} < \#X$. -/
theorem card_gt_of_dispersion_le_of_le_one_eighth {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 8) {X : Finset (Fin d → ℝ)}
    (hdisp : dispersion d (X : Set (Fin d → ℝ)) ≤ ε) :
    (1 / 1920 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) < (X.card : ℝ) := by
  obtain ⟨hε_pos, hε_le4, hk3⟩ := pos_and_three_le_dyadicExp_of_le_one_eighth hd hε_ge hε_le
  obtain ⟨hid1, hid2, _⟩ := dyadicExp_pow_identities_of_three_le hk3
  obtain ⟨hle_step, hlt_step⟩ := alon_asodi_dyadicExp_bounds_of_dispersion_le hd hε_ge hε_le hdisp
  refine lt_of_lt_of_le ?_ hle_step |>.trans hlt_step
  have hr_gt_eighth := one_div_eight_mul_lt_two_pow_dyadicExp_sub_two hε_pos hε_le4
  have hr_sq_gt : 1 / (64 * ε ^ 2) < (2 : ℝ) ^ (2 * dyadicExp ε - 4) := by
    rw [← hid2]
    calc 1 / (64 * ε ^ 2) = (1 / (8 * ε)) ^ 2 := by ring
      _ < ((2 ^ (dyadicExp ε - 2) : ℕ) : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hr_gt_eighth (by positivity) (by norm_num)
  have hr_lt_inv : (2 : ℝ) ^ (dyadicExp ε - 2) < 1 / ε := by
    rw [← hid1]
    exact two_pow_dyadicExp_sub_two_lt_one_div hε_pos hε_le4
  have hr_gt_one : (1 : ℝ) < (2 : ℝ) ^ (dyadicExp ε - 2) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hlogr_pos : 0 < Real.log ((2 : ℝ) ^ (dyadicExp ε - 2)) := Real.log_pos hr_gt_one
  have hlogr_lt : Real.log ((2 : ℝ) ^ (dyadicExp ε - 2)) < Real.log (1 / ε) :=
    Real.log_lt_log (by positivity) hr_lt_inv
  have hlog_inv_pos : 0 < Real.log (1 / ε) := hlogr_pos.trans hlogr_lt
  have hlogd_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hd))
  have hlog_sub_ge := log_div_three_le_log_sub_half_sqrt hd
  have hnum_lt : (1 / (64 * ε ^ 2)) * (Real.log (d : ℝ) / 3) <
      (2 : ℝ) ^ (2 * dyadicExp ε - 4) * Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) := by
    calc (1 / (64 * ε ^ 2)) * (Real.log (d : ℝ) / 3)
        < (2 : ℝ) ^ (2 * dyadicExp ε - 4) * (Real.log (d : ℝ) / 3) :=
          mul_lt_mul_of_pos_right hr_sq_gt (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * dyadicExp ε - 4) * Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hlog_sub_ge (by positivity)
  have hdiv_lt : ((1 / (64 * ε ^ 2)) * (Real.log (d : ℝ) / 3)) / Real.log (1 / ε) <
      (2 : ℝ) ^ (2 * dyadicExp ε - 4) * Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) /
        Real.log ((2 : ℝ) ^ (dyadicExp ε - 2)) := by
    calc ((1 / (64 * ε ^ 2)) * (Real.log (d : ℝ) / 3)) / Real.log (1 / ε)
        < ((2 : ℝ) ^ (2 * dyadicExp ε - 4) * Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2)) /
            Real.log (1 / ε) := div_lt_div_of_pos_right hnum_lt hlog_inv_pos
      _ < (2 : ℝ) ^ (2 * dyadicExp ε - 4) * Real.log ((d : ℝ) - Real.sqrt (d : ℝ) / 2) /
            Real.log ((2 : ℝ) ^ (dyadicExp ε - 2)) :=
          div_lt_div_of_pos_left (by linarith [
            show 0 < (1 / (64 * ε ^ 2)) * (Real.log (d : ℝ) / 3) by positivity])
            hlogr_pos hlogr_lt
  have hlhs_eq : (1 / 1920 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) =
      (1 / 10 : ℝ) * (((1 / (64 * ε ^ 2)) * (Real.log (d : ℝ) / 3)) / Real.log (1 / ε)) := by
    field_simp
    ring
  rw [hlhs_eq]
  exact mul_lt_mul_of_pos_left hdiv_lt (by norm_num)

/-- Unified point-set lower bound across all $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$:
for $d \ge 2$ and any finite point set $X \subseteq \mathbb{R}^d$ with
$\mathrm{disp}(X) \le \varepsilon$,
$\frac{1}{1920} \cdot \frac{\log d}{\varepsilon^2 \log(1 / \varepsilon)} < \#X$. -/
theorem card_gt_of_dispersion_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 4) {X : Finset (Fin d → ℝ)}
    (hdisp : dispersion d (X : Set (Fin d → ℝ)) ≤ ε) :
    (1 / 1920 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) < (X.card : ℝ) := by
  rcases le_or_gt ε (1 / 8) with hε8 | hε8
  · exact card_gt_of_dispersion_le_of_le_one_eighth hd hε_ge hε8 hdisp
  · have hk2_lt := card_gt_of_dispersion_le_of_gt_one_eighth hd hε8 hε_le hdisp
    have hε_pos : 0 < ε := by linarith
    have hlogd_pos : 0 < Real.log (d : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hlog_inv_pos : 0 < Real.log (1 / ε) :=
      Real.log_pos ((one_lt_div hε_pos).mpr (by linarith))
    have hfrac_pos : 0 < Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) := by positivity
    have hconst : (1 / 1920 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) <
        (3 / 64 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_lt_mul_of_pos_right (by norm_num) hfrac_pos
    exact hconst.trans hk2_lt

/-! ### Main lower bound on $N(\varepsilon, d)$ and explicit constant $c = 1 / 1920$ -/

/-- Explicit-constant lower bound on the inverse minimal dispersion: for every integer $d \ge 2$
and every real $\varepsilon$ satisfying $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$,
$\frac{1}{1920} \cdot \frac{\log d}{\varepsilon^2 \log(1 / \varepsilon)} < N(\varepsilon, d)$. -/
theorem lt_invMinDispersion_of_le_one_fourth {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε) (hε_le : ε ≤ 1 / 4) :
    (1 / 1920 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) <
      (invMinDispersion ε d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
  obtain ⟨X, _, hX_card, hX_disp⟩ :=
    exists_dispersion_le_card_eq_invMinDispersion (le_trans (by norm_num : 1 ≤ 2) hd) hε_pos
  rw [← hX_card]
  exact card_gt_of_dispersion_le hd hε_ge hε_le hX_disp

/-- Main lower bound on the inverse minimal dispersion: there exists an absolute constant $c > 0$
such that for every integer $d \ge 2$ and every real $\varepsilon$ satisfying
$\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$,
$\frac{c \log d}{\varepsilon^2 \log(1 / \varepsilon)} < N(\varepsilon, d)$. -/
theorem exists_pos_lt_invMinDispersion :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ,
      1 / (4 * Real.sqrt (d : ℝ)) ≤ ε → ε ≤ 1 / 4 →
        c * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) < (invMinDispersion ε d : ℝ) :=
  ⟨1 / 1920, by norm_num, fun _ hd _ hε_ge hε_le ↦
    lt_invMinDispersion_of_le_one_fourth hd hε_ge hε_le⟩

/-! ### High-dimensional lower bound on minimal dispersion $\mathrm{disp}^*(n, d)$ -/

/-- Whenever $d \ge 2$ and $2 \log d \le n$, the integer $n$ satisfies $2 \le n$. -/
theorem two_le_of_two_mul_log_le {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : 2 * Real.log (d : ℝ) ≤ (n : ℝ)) : 2 ≤ n := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 :=
    (by norm_num : (0.693 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlogd : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_real
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_nat : 1 < n := by exact_mod_cast hn_gt_one
  omega

/-- Strict explicit-constant high-dimensional lower bound on minimal dispersion: for integers
$d, n$ satisfying $d \ge 2$ and $2 \log d \le n \le \frac{1}{4096} d$,
$\frac{1}{256} \bigl(\frac{\log d}{n}\bigr)^{1/2} \bigl(\log\frac{n}{\log d}\bigr)^{-1/2} <
\mathrm{disp}^*(n, d)$. -/
theorem lt_minDispersion_of_two_mul_log_le {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : 2 * Real.log (d : ℝ) ≤ (n : ℝ))
    (hn_hi : (n : ℝ) ≤ (1 / 4096 : ℝ) * (d : ℝ)) :
    (1 / 256 : ℝ) * ((Real.log (d : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)) *
      ((Real.log ((n : ℝ) / Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ))) <
        minDispersion n d := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 :=
    (by norm_num : (0.693 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlogd_ge : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_real
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hn2 : 2 ≤ n := two_le_of_two_mul_log_le hd hn_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := (n : ℝ) / Real.log (d : ℝ)
  have hu_ge_two : 2 ≤ u := (le_div_iff₀ hlogd_pos).mpr hn_lo
  have hu_pos : 0 < u := by linarith
  have hlogu_ge : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu_ge_two
  have hlogu_pos : 0 < Real.log u := by linarith
  set ε : ℝ := (1 / 256 : ℝ) * ((Real.log (d : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)) *
    ((Real.log u) ^ (-(1 / 2 : ℝ)))
  have hε_sqrt : ε = (1 / 256 : ℝ) * Real.sqrt (Real.log (d : ℝ) / (n : ℝ)) /
      Real.sqrt (Real.log u) := by
    dsimp only [ε]
    rw [← Real.sqrt_eq_rpow, Real.rpow_neg hlogu_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  have hε_pos : 0 < ε := by rw [hε_sqrt]; positivity
  have hε_sq : ε ^ 2 = Real.log (d : ℝ) / (65536 * (n : ℝ) * Real.log u) := by
    rw [hε_sqrt, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlogu_pos.le]
    ring
  have hu_le_d : u ≤ (d : ℝ) := by
    rw [le_iff_lt_or_eq]
    left
    exact (div_lt_iff₀ hlogd_pos).mpr (by nlinarith)
  have hlogu_le_logd : Real.log u ≤ Real.log (d : ℝ) := Real.log_le_log hu_pos hu_le_d
  have hε_ge : 1 / (4 * Real.sqrt (d : ℝ)) ≤ ε := by
    have hsq_le : (1 / (4 * Real.sqrt (d : ℝ))) ^ 2 ≤ ε ^ 2 := by
      rw [hε_sq, div_pow, mul_pow, Real.sq_sqrt hd_pos.le, one_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : 4096 * (n : ℝ) * Real.log u ≤ (d : ℝ) * Real.log (d : ℝ) := by
        have h1 : 4096 * (n : ℝ) ≤ (d : ℝ) := by linarith
        exact mul_le_mul h1 hlogu_le_logd hlogu_pos.le hd_pos.le
      linarith
    nlinarith [show 0 < 1 / (4 * Real.sqrt (d : ℝ)) by positivity]
  have hε_le : ε ≤ 1 / 4 := by
    have hsq_le : ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [hε_sq, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have hinv_le : 1 / ε ≤ 256 * u := by
    have hlogu_le_u : Real.log u ≤ u := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hsq_le : (1 / ε) ^ 2 ≤ (256 * u) ^ 2 := by
      have hinv_sq : (1 / ε) ^ 2 = 65536 * u * Real.log u := by
        have hn_eq : (n : ℝ) = u * Real.log (d : ℝ) := (div_mul_cancel₀ _ hlogd_pos.ne').symm
        rw [div_pow, one_pow, hε_sq, hn_eq]
        field_simp
      rw [hinv_sq]
      nlinarith
    nlinarith [show 0 < 256 * u by positivity]
  have hlog_inv_le : Real.log (1 / ε) ≤ 9 * Real.log u := by
    have h1 := Real.log_le_log (by positivity) hinv_le
    have h256 : Real.log (256 * u) = 8 * Real.log 2 + Real.log u := by
      rw [Real.log_mul (by norm_num) hu_pos.ne', show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
        Real.log_pow]
      ring
    linarith
  have hlog_inv_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div hε_pos).mpr (by linarith))
  have hn_le_rhs : (n : ℝ) ≤
      (1 / 1920 : ℝ) * Real.log (d : ℝ) / (ε ^ 2 * Real.log (1 / ε)) := by
    rw [le_div_iff₀ (by positivity)]
    have hprod_le : (n : ℝ) * (ε ^ 2 * Real.log (1 / ε)) ≤
        (9 / 65536 : ℝ) * Real.log (d : ℝ) := by
      calc (n : ℝ) * (ε ^ 2 * Real.log (1 / ε))
          ≤ (n : ℝ) * (ε ^ 2 * (9 * Real.log u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_inv_le (by positivity)) hn_pos.le
        _ = (9 / 65536 : ℝ) * Real.log (d : ℝ) := by
            rw [hε_sq]
            field_simp
    linarith
  have hn_lt_inv : (n : ℝ) < (invMinDispersion ε d : ℝ) :=
    hn_le_rhs.trans_lt (lt_invMinDispersion_of_le_one_fourth hd hε_ge hε_le)
  have hn_lt_nat : n < invMinDispersion ε d := by exact_mod_cast hn_lt_inv
  exact (lt_invMinDispersion_iff (le_trans (by norm_num : 1 ≤ 2) hd) hε_pos).mp hn_lt_nat

/-- Explicit-constant high-dimensional lower bound on minimal dispersion: for integers $d, n$
satisfying $d \ge 2$ and $2 \log d \le n \le \frac{1}{4096} d$,
$\frac{1}{256} \bigl(\frac{\log d}{n}\bigr)^{1/2} \bigl(\log\frac{n}{\log d}\bigr)^{-1/2} \le
\mathrm{disp}^*(n, d)$. -/
theorem le_minDispersion_of_two_mul_log_le {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : 2 * Real.log (d : ℝ) ≤ (n : ℝ))
    (hn_hi : (n : ℝ) ≤ (1 / 4096 : ℝ) * (d : ℝ)) :
    (1 / 256 : ℝ) * ((Real.log (d : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)) *
      ((Real.log ((n : ℝ) / Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ))) ≤
        minDispersion n d :=
  (lt_minDispersion_of_two_mul_log_le hd hn_lo hn_hi).le

/-- High-dimensional lower bound on minimal dispersion: there exist absolute constants
$c_1, c_2 > 0$ such that for all integers $d, n$ with $d \ge 2$ and $2 \log d \le n \le c_1 d$,
$c_2 \bigl(\frac{\log d}{n}\bigr)^{1/2} \bigl(\log\frac{n}{\log d}\bigr)^{-1/2} \le
\mathrm{disp}^*(n, d)$. -/
theorem exists_pos_le_minDispersion :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ d n : ℕ, 2 ≤ d →
        2 * Real.log (d : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ c₁ * (d : ℝ) →
          c₂ * ((Real.log (d : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)) *
            ((Real.log ((n : ℝ) / Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ))) ≤
              minDispersion n d :=
  ⟨1 / 4096, 1 / 256, by norm_num, by norm_num, fun _ _ hd hn_lo hn_hi ↦
    le_minDispersion_of_two_mul_log_le hd hn_lo hn_hi⟩

/-! ### Intended-domain joint non-vacuity witnesses -/

/-- Intended-domain joint non-vacuity witness for the main inverse minimal dispersion bound inside
the $k \ge 3$ Alon–Asodi regime: at $d = 64$ and $\varepsilon = 1/16$,
$\mathrm{dyadicExp}(1/16) = 4$ ($r = 2^{k - 2} = 4 \ge 2$), and an optimal $N(1/16, 64)$-point set
$X \subseteq [0, 1]^{64}$ induces a $4$-cover-free family of $64$ small-coordinate slices while
satisfying the explicit $c = 1 / 1920$ lower bound. -/
theorem exists_main_theorem_alon_asodi_regime_witness :
    ∃ (d : ℕ) (ε : ℝ) (X : Finset (Fin 64 → ℝ)),
      d = 64 ∧ ε = 1 / 16 ∧
      2 ≤ d ∧
      1 / (4 * Real.sqrt (d : ℝ)) ≤ ε ∧
      ε ≤ 1 / 4 ∧
      dyadicExp ε = 4 ∧
      3 ≤ dyadicExp ε ∧
      2 ≤ 2 ^ (dyadicExp ε - 2) ∧
      (X : Set (Fin 64 → ℝ)) ⊆ unitCube 64 ∧
      X.card = invMinDispersion (1 / 16) 64 ∧
      dispersion 64 (X : Set (Fin 64 → ℝ)) ≤ 1 / 16 ∧
      (smallCoordFamily 4 X).card = 64 ∧
      (smallCoordFamily 4 X).IsCoverFree 4 ∧
      (1 / 1920 : ℝ) * Real.log (64 : ℝ) /
        ((1 / 16 : ℝ) ^ 2 * Real.log (1 / (1 / 16 : ℝ))) <
          (invMinDispersion (1 / 16) 64 : ℝ) := by
  have hsqrt64 : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
    rw [show ((64 : ℕ) : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε_ge : 1 / (4 * Real.sqrt ((64 : ℕ) : ℝ)) ≤ (1 / 16 : ℝ) := by
    rw [hsqrt64]
    norm_num
  have hdyad : dyadicExp (1 / 16 : ℝ) = 4 := by
    have h4 : (2 : ℝ) ^ (-((4 : ℤ) + 1)) < (1 / 16 : ℝ) ∧
        (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (-(4 : ℤ)) := ⟨by norm_num, by norm_num⟩
    have huniq := (existsUnique_dyadicExp_int (ε := 1 / 16) (by norm_num) (by norm_num)).unique
      (dyadicExp_spec_zpow (by norm_num) (by norm_num)) h4
    exact_mod_cast huniq
  obtain ⟨X, hX_cube, hX_card, hX_disp⟩ :=
    exists_dispersion_le_card_eq_invMinDispersion (d := 64) (ε := 1 / 16)
      (by norm_num) (by norm_num)
  have hhit : ∀ B ∈ testBoxFamily 64 4 (by norm_num),
      (Box.Ioo B ∩ (X : Set (Fin 64 → ℝ))).Nonempty := fun B hB ↦
    inter_testBox_nonempty_of_dispersion_le_of_three_le (k := 4) (by norm_num) (by norm_num)
      hX_disp hB
  refine ⟨64, 1 / 16, X, rfl, rfl, by norm_num, hε_ge, by norm_num, hdyad,
    by rw [hdyad]; norm_num, by rw [hdyad]; norm_num, hX_cube, hX_card, hX_disp,
    card_smallCoordFamily (by norm_num) (by norm_num) hhit, ?_,
    lt_invMinDispersion_of_le_one_fourth (by norm_num) hε_ge (by norm_num)⟩
  simpa using isCoverFree_smallCoordFamily (d := 64) (k := 4) (by norm_num) (by norm_num) hhit

/-- Intended-domain joint non-vacuity witness for the high-dimensional minimal dispersion lower
bound: at $d = 2^{20}$ and $n = 64$, all domain hypotheses $2 \le d$, $2 \le n$,
$2 \log d \le n \le \frac{1}{4096} d$, and strict positivity of the lower bound hold jointly with
the minimal dispersion bound. -/
theorem exists_minDispersion_corollary_regime_witness :
    ∃ d n : ℕ,
      d = 2 ^ 20 ∧ n = 64 ∧
      2 ≤ d ∧ 2 ≤ n ∧
      2 * Real.log (d : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ (1 / 4096 : ℝ) * (d : ℝ) ∧
      0 < (1 / 256 : ℝ) * ((Real.log (d : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)) *
        ((Real.log ((n : ℝ) / Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ))) ∧
      (1 / 256 : ℝ) * ((Real.log (d : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)) *
        ((Real.log ((n : ℝ) / Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ))) ≤
          minDispersion n d := by
  have hd : 2 ≤ 2 ^ 20 := by norm_num
  have hlog_d : Real.log ((2 ^ 20 : ℕ) : ℝ) = 20 * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_lo : 2 * Real.log ((2 ^ 20 : ℕ) : ℝ) ≤ ((64 : ℕ) : ℝ) := by
    rw [hlog_d]
    push_cast
    linarith
  have hn_hi : ((64 : ℕ) : ℝ) ≤ (1 / 4096 : ℝ) * ((2 ^ 20 : ℕ) : ℝ) := by norm_num
  have hlogd_pos : 0 < Real.log ((2 ^ 20 : ℕ) : ℝ) := by rw [hlog_d]; positivity
  have hdiv_gt_one : 1 < ((64 : ℕ) : ℝ) / Real.log ((2 ^ 20 : ℕ) : ℝ) :=
    (one_lt_div hlogd_pos).mpr (by linarith)
  have hlog_ratio_pos : 0 < Real.log (((64 : ℕ) : ℝ) / Real.log ((2 ^ 20 : ℕ) : ℝ)) :=
    Real.log_pos hdiv_gt_one
  refine ⟨2 ^ 20, 64, rfl, rfl, hd, by norm_num, hn_lo, hn_hi, ?_,
    le_minDispersion_of_two_mul_log_le hd hn_lo hn_hi⟩
  positivity

end Papers.arxiv_2311_10666
