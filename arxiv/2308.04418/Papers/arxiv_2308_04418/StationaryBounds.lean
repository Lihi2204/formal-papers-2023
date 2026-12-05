module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Petrov, Josep Miquel Jornet, Arjun
   Singh, "Near-field 6G Networks: Why Mobile Terahertz Communications MUST Operate in the Near
   Field", arXiv:2308.04418 (v1), https://arxiv.org/abs/2308.04418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04418.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General and Stationary Far-Field Bandwidth Bounds

This module formalizes Section 3.1 (`\ref{sec:general}`, equations (1)–(12)) of Petrov, Jornet,
and Singh (`arXiv:2308.04418v1`), establishing the quadratic feasibility analysis for joint
exclusively far-field operation and cell-edge SNR reliability, the frequency invariance of the
resulting maximum bandwidth, the uniqueness of symmetric square antenna arrays at maximum
bandwidth, and the closed-form stationary link bandwidth limit.

## Main declarations

- `Papers.arxiv_2308_04418.snrCondition_of_le_dMax`: cell-edge SNR monotonicity.
- `Papers.arxiv_2308_04418.quadratic_nonpos_iff_discriminant`,
  `Papers.arxiv_2308_04418.quadratic_roots_pos_of_vieta`,
  `Papers.arxiv_2308_04418.quadratic_nonpos_bounds_pos`,
  `Papers.arxiv_2308_04418.quadratic_infeasible_zero_linear`: discriminant criterion and Vieta
  root bounds for the feasibility quadratic.
- `Papers.arxiv_2308_04418.joint_feasibility_iff_bandwidth_le`,
  `Papers.arxiv_2308_04418.joint_feasibility_indep_freq`: exact bandwidth characterization and
  carrier-frequency invariance.
- `Papers.arxiv_2308_04418.maxBandwidth_unique_symmetric_arrays`: uniqueness and optimality of
  symmetric arrays $D_1 = D_2 = \sqrt{\lambda d_{\min}} / 4$ at maximum bandwidth.
- `Papers.arxiv_2308_04418.generalMaxBandwidth_stationary_eq`,
  `Papers.arxiv_2308_04418.stationary_feasibility_iff`: stationary link limit in
  $\mathrm{dBm}$ / $\mathrm{dB}$ scale.

## Source correspondence

- `mobile_near_field_theory_43_arxiv.tex` (`arXiv:2308.04418v1`,
  Section `\ref{sec:general}`, lines 91–210):
  - Equations `\eqref{eq:d_f_arrays}`–`\eqref{eq:condition2}` and cell-edge sufficiency:
    `snrCondition_of_le_dMax`.
  - Equations `\eqref{eq:cases_orig}`–`\eqref{eq:bw_general}` and Footnote 4:
    `quadratic_nonpos_iff_discriminant`, `quadratic_roots_pos_of_vieta`,
    `quadratic_nonpos_bounds_pos`, `quadratic_infeasible_zero_linear`,
    `joint_feasibility_iff_bandwidth_le`, `joint_feasibility_indep_freq`.
  - Equation `\eqref{eq:D_1_best}`: `maxBandwidth_unique_symmetric_arrays`.
  - Equation `\eqref{eq:bw_final_stationary}`: `generalMaxBandwidth_stationary_eq`,
    `stationary_feasibility_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_04418

open PaperLib

/-! ### Cell-Edge SNR Sufficiency -/

/-- Cell-edge SNR sufficiency: if the SNR threshold `S_L` is met at `dMax`, then it is met at
every distance `d` with `0 < d ≤ dMax`. -/
theorem snrCondition_of_le_dMax {c fc P_Tx D₁ D₂ B N_F k T d dMax S_L : ℝ}
    (hd : 0 < d) (hdle : d ≤ dMax) (hc : 0 < c) (hfc : 0 < fc) (hP : 0 ≤ P_Tx)
    (hB : 0 < B) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T)
    (hsnr : snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax S_L) :
    snrCondition c fc P_Tx D₁ D₂ B N_F k T d S_L := by
  have hdMax : 0 < dMax := lt_of_lt_of_le hd hdle
  have hlam : 0 < RadioPropagation.wavelength c fc :=
    RadioPropagation.wavelength_pos hc hfc
  rw [snrCondition_def, farFieldSNR_eq_wavelength hc.ne' hfc.ne' hdMax.ne'] at hsnr
  rw [snrCondition_def, farFieldSNR_eq_wavelength hc.ne' hfc.ne' hd.ne']
  have hden1 : 0 < RadioPropagation.wavelength c fc ^ 2 * d ^ 2 * B * N_F * k * T := by
    positivity
  have h1 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hdle)
    (sq_nonneg (RadioPropagation.wavelength c fc))
  have hden_le :
      RadioPropagation.wavelength c fc ^ 2 * d ^ 2 * B * N_F * k * T ≤
        RadioPropagation.wavelength c fc ^ 2 * dMax ^ 2 * B * N_F * k * T :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hB.le) hNF.le) hk.le) hT.le
  exact hsnr.trans (div_le_div_of_nonneg_left (by positivity) hden1 hden_le)

/-! ### Quadratic Feasibility Analysis and Vieta Root Positivity -/

/-- A monic quadratic `x ^ 2 + p * x + q` takes a nonpositive real value if and only if its
discriminant satisfies `q ≤ (p / 2) ^ 2`. -/
theorem quadratic_nonpos_iff_discriminant (p q : ℝ) :
    (∃ x : ℝ, x ^ 2 + p * x + q ≤ 0) ↔ q ≤ (p / 2) ^ 2 := by
  constructor
  · rintro ⟨x, hx⟩
    have hsq : 0 ≤ (x + p / 2) ^ 2 := sq_nonneg _
    linarith [show x ^ 2 + p * x + q = (x + p / 2) ^ 2 + q - (p / 2) ^ 2 by ring]
  · intro hq
    refine ⟨-p / 2, ?_⟩
    linarith [show (-p / 2) ^ 2 + p * (-p / 2) + q = q - (p / 2) ^ 2 by ring]

/-- Vieta root factorization and positivity for a monic quadratic `x ^ 2 + p * x + q` with
`p < 0`, `0 < q`, and `q ≤ (p / 2) ^ 2`. -/
theorem quadratic_roots_pos_of_vieta {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hdisc : q ≤ (p / 2) ^ 2) :
    let x₁ := (-p - Real.sqrt (p ^ 2 - 4 * q)) / 2
    let x₂ := (-p + Real.sqrt (p ^ 2 - 4 * q)) / 2
    x₁ + x₂ = -p ∧ x₁ * x₂ = q ∧ 0 < x₁ ∧ x₁ ≤ x₂ ∧ x₂ < -p ∧
      ∀ x : ℝ, x ^ 2 + p * x + q ≤ 0 ↔ x₁ ≤ x ∧ x ≤ x₂ := by
  intro x₁ x₂
  have hΔ_nonneg : 0 ≤ p ^ 2 - 4 * q := by linarith [show (p / 2) ^ 2 = p ^ 2 / 4 by ring]
  have hs_nonneg : 0 ≤ Real.sqrt (p ^ 2 - 4 * q) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (p ^ 2 - 4 * q) ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hΔ_nonneg
  have hsum : x₁ + x₂ = -p := by dsimp only [x₁, x₂]; ring
  have hprod : x₁ * x₂ = q := by
    dsimp only [x₁, x₂]
    rw [show (-p - Real.sqrt (p ^ 2 - 4 * q)) / 2 * ((-p + Real.sqrt (p ^ 2 - 4 * q)) / 2) =
      (p ^ 2 - Real.sqrt (p ^ 2 - 4 * q) ^ 2) / 4 by ring, hs_sq]
    ring
  have hs_lt : Real.sqrt (p ^ 2 - 4 * q) < -p := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₁_le : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; linarith
  have hx₂_lt : x₂ < -p := by dsimp only [x₂]; linarith
  refine ⟨hsum, hprod, hx₁_pos, hx₁_le, hx₂_lt, fun x ↦ ?_⟩
  have hfac : x ^ 2 + p * x + q = (x - x₁) * (x - x₂) := by
    rw [show (x - x₁) * (x - x₂) = x ^ 2 - (x₁ + x₂) * x + x₁ * x₂ by ring, hsum, hprod]
    ring
  rw [hfac]
  constructor
  · intro hx
    constructor
    · by_contra hlt
      push Not at hlt
      have hmul := mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
        (sub_neg.mpr (lt_of_lt_of_le hlt hx₁_le))
      linarith
    · by_contra hlt
      push Not at hlt
      have hmul := mul_pos (sub_pos.mpr (lt_of_le_of_lt hx₁_le hlt)) (sub_pos.mpr hlt)
      linarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)

/-- When `p = 0` and `0 < q`, `x ^ 2 + p * x + q ≤ 0` has no real solution (clarifying the
boundary case `dMin = 0`). -/
theorem quadratic_infeasible_zero_linear {p q : ℝ} (hp : p = 0) (hq : 0 < q) :
    ¬ ∃ x : ℝ, x ^ 2 + p * x + q ≤ 0 := by
  rintro ⟨x, hx⟩
  rw [hp, zero_mul, add_zero] at hx
  linarith [sq_nonneg x]

/-- Any solution `x` to `x ^ 2 + p * x + q ≤ 0` with `p ≤ 0` and `0 < q` satisfies `0 < x`
and `0 < -p - x`. -/
theorem quadratic_nonpos_bounds_pos {p q x : ℝ} (hp : p ≤ 0) (hq : 0 < q)
    (hx : x ^ 2 + p * x + q ≤ 0) : 0 < x ∧ 0 < -p - x := by
  have hp_neg : p < 0 := by
    rcases lt_or_eq_of_le hp with hlt | rfl
    · exact hlt
    · exact absurd ⟨x, hx⟩ (quadratic_infeasible_zero_linear rfl hq)
  have hdisc : q ≤ (p / 2) ^ 2 := (quadratic_nonpos_iff_discriminant p q).mp ⟨x, hx⟩
  rcases quadratic_roots_pos_of_vieta hp_neg hq hdisc with ⟨_, _, hx₁_pos, _, hx₂_lt, hiff⟩
  rcases (hiff x).mp hx with ⟨h1, h2⟩
  exact ⟨lt_of_lt_of_le hx₁_pos h1, sub_pos.mpr (lt_of_le_of_lt h2 hx₂_lt)⟩

/-! ### Joint Far-Field and Link-Budget Bandwidth Limit -/

private theorem quad_q_sq {lam dMax P_Tx B N_F k T S_L : ℝ}
    (hP : 0 < P_Tx) (hB : 0 < B) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hSL : 0 < S_L) :
    (lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
        (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20)) ^ 2 =
      lam ^ 2 * dMax ^ 2 * (N_F * k * T * B * S_L / P_Tx) := by
  have hsqrt : Real.sqrt (N_F * k * T * B / P_Tx) ^ 2 = N_F * k * T * B / P_Tx :=
    Real.sq_sqrt (by positivity)
  have hrpow : ((10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20)) ^ 2 = S_L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show RadioPropagation.toDecibel S_L / 20 * (2 : ℕ) =
        RadioPropagation.toDecibel S_L / 10 by norm_num; ring,
      ← RadioPropagation.fromDecibel_def, RadioPropagation.fromDecibel_toDecibel hSL]
  rw [mul_pow, mul_pow, mul_pow, hsqrt, hrpow]
  ring

private theorem quad_half_p_sq {lam dMin : ℝ} (hlam : 0 ≤ lam) (hdMin : 0 ≤ dMin) :
    ((-(Real.sqrt (lam * dMin) / 2) / 2) ^ 2) ^ 2 = lam ^ 2 * dMin ^ 2 / 256 := by
  have hsqrt : Real.sqrt (lam * dMin) ^ 2 = lam * dMin := Real.sq_sqrt (mul_nonneg hlam hdMin)
  rw [show ((-(Real.sqrt (lam * dMin) / 2) / 2) ^ 2) ^ 2 =
    (Real.sqrt (lam * dMin) ^ 2) ^ 2 / 256 by ring, hsqrt]
  ring

private theorem discriminant_le_iff_bandwidth_le
    {lam dMin dMax P_Tx B N_F k T S_L : ℝ}
    (hlam : 0 < lam) (hdMin : 0 ≤ dMin) (hdMax : 0 < dMax) (hP : 0 < P_Tx)
    (hB : 0 < B) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hSL : 0 < S_L) :
    lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
        (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20) ≤
        (-(Real.sqrt (lam * dMin) / 2) / 2) ^ 2 ↔
      B ≤ generalMaxBandwidth P_Tx dMin dMax S_L N_F k T := by
  set q := lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
    (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20)
  set r := (-(Real.sqrt (lam * dMin) / 2) / 2) ^ 2
  have hsq_iff : q ≤ r ↔ q ^ 2 ≤ r ^ 2 :=
    ⟨fun h => sq_le_sq' (by linarith [show 0 ≤ q by positivity]) h,
      fun h => le_of_sq_le_sq h (sq_nonneg _)⟩
  rw [hsq_iff]
  dsimp only [q, r]
  rw [quad_q_sq hP hB hNF hk hT hSL, quad_half_p_sq hlam.le hdMin, generalMaxBandwidth_def]
  set D := 256 * dMax ^ 2 * S_L * N_F * k * T
  have hD : 0 < D := by positivity
  rw [show lam ^ 2 * dMax ^ 2 * (N_F * k * T * B * S_L / P_Tx) =
      (lam ^ 2 * (B * D)) / (256 * P_Tx) by dsimp only [D]; field_simp,
    show lam ^ 2 * dMin ^ 2 / 256 = (lam ^ 2 * (P_Tx * dMin ^ 2)) / (256 * P_Tx) by field_simp,
    le_div_iff₀ hD]
  have hden : 0 < 256 * P_Tx := by positivity
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  constructor
  · intro h
    rw [div_le_iff₀ hden, div_mul_cancel₀ _ hden.ne'] at h
    exact le_of_mul_le_mul_left h hlam2
  · intro h
    rw [div_le_iff₀ hden, div_mul_cancel₀ _ hden.ne']
    exact mul_le_mul_of_nonneg_left h hlam2.le

private theorem discriminant_eq_of_bandwidth_eq
    {lam dMin dMax P_Tx B N_F k T S_L : ℝ}
    (hlam : 0 < lam) (hdMin : 0 ≤ dMin) (hdMax : 0 < dMax) (hP : 0 < P_Tx)
    (hB : 0 < B) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hSL : 0 < S_L)
    (hBeq : B = generalMaxBandwidth P_Tx dMin dMax S_L N_F k T) :
    lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
        (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20) =
      (-(Real.sqrt (lam * dMin) / 2) / 2) ^ 2 := by
  have hsq :
      (lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
          (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20)) ^ 2 =
        ((-(Real.sqrt (lam * dMin) / 2) / 2) ^ 2) ^ 2 := by
    rw [quad_q_sq hP hB hNF hk hT hSL, quad_half_p_sq hlam.le hdMin, hBeq,
      generalMaxBandwidth_def]
    field_simp
  exact le_antisymm (le_of_sq_le_sq hsq.le (sq_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (by positivity))

/-- Exact bandwidth characterization for simultaneous far-field operation and cell-edge SNR
reliability: a positive pair `(D₁, D₂)` exists if and only if
`B ≤ generalMaxBandwidth P_Tx dMin dMax S_L N_F k T`. -/
theorem joint_feasibility_iff_bandwidth_le
    {c fc dMin dMax P_Tx B N_F k T S_L : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (hP : 0 < P_Tx) (hB : 0 < B) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hSL : 0 < S_L) :
    (∃ D₁ > 0, ∃ D₂ > 0,
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c fc) dMin ∧
      snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax S_L) ↔
    B ≤ generalMaxBandwidth P_Tx dMin dMax S_L N_F k T := by
  set lam := RadioPropagation.wavelength c fc
  have hlam : 0 < lam := RadioPropagation.wavelength_pos hc hfc
  have hfrom : RadioPropagation.fromDecibel (RadioPropagation.toDecibel S_L) = S_L :=
    RadioPropagation.fromDecibel_toDecibel hSL
  set p := -(Real.sqrt (lam * dMin) / 2)
  set q := lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
    (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20)
  rw [← discriminant_le_iff_bandwidth_le hlam hdMin.le hdMax hP hB hNF hk hT hSL]
  change (∃ D₁ > 0, ∃ D₂ > 0, farFieldCondition D₁ D₂ lam dMin ∧
    snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax S_L) ↔ q ≤ (p / 2) ^ 2
  rw [← quadratic_nonpos_iff_discriminant p q]
  constructor
  · rintro ⟨D₁, hD₁, D₂, hD₂, hff, hsnr⟩
    have hsum : D₁ + D₂ ≤ -p := by
      have h := (farFieldCondition_iff_sum_le (by positivity) hlam hdMin.le).mp hff
      dsimp only [p]; linarith
    have hprod : q ≤ D₁ * D₂ := by
      rw [← hfrom] at hsnr
      exact (snrCondition_iff_prod_ge hc hfc hP hD₁.le hD₂.le hB hNF hk hT hdMax).mp hsnr
    refine ⟨D₁, ?_⟩
    nlinarith
  · rintro ⟨D₁, hD₁q⟩
    have hp_le : p ≤ 0 := by
      dsimp only [p]; linarith [Real.sqrt_nonneg (lam * dMin)]
    rcases quadratic_nonpos_bounds_pos hp_le (by positivity : 0 < q) hD₁q with ⟨hD₁, hD₂⟩
    refine ⟨D₁, hD₁, -p - D₁, hD₂, ?_, ?_⟩
    · apply (farFieldCondition_iff_sum_le (by linarith) hlam hdMin.le).mpr
      dsimp only [p]; linarith
    · rw [← hfrom, snrCondition_iff_prod_ge hc hfc hP hD₁.le hD₂.le hB hNF hk hT hdMax]
      change q ≤ D₁ * (-p - D₁)
      linarith

/-- Frequency invariance of joint far-field and SNR feasibility: feasibility at `(c₁, fc₁)` is
equivalent to feasibility at `(c₂, fc₂)`. -/
theorem joint_feasibility_indep_freq
    {c₁ fc₁ c₂ fc₂ dMin dMax P_Tx B N_F k T S_L : ℝ}
    (hc₁ : 0 < c₁) (hfc₁ : 0 < fc₁) (hc₂ : 0 < c₂) (hfc₂ : 0 < fc₂)
    (hdMin : 0 < dMin) (hdMax : 0 < dMax) (hP : 0 < P_Tx) (hB : 0 < B)
    (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hSL : 0 < S_L) :
    (∃ D₁ > 0, ∃ D₂ > 0,
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c₁ fc₁) dMin ∧
      snrCondition c₁ fc₁ P_Tx D₁ D₂ B N_F k T dMax S_L) ↔
    (∃ D₁ > 0, ∃ D₂ > 0,
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c₂ fc₂) dMin ∧
      snrCondition c₂ fc₂ P_Tx D₁ D₂ B N_F k T dMax S_L) := by
  rw [joint_feasibility_iff_bandwidth_le hc₁ hfc₁ hdMin hdMax hP hB hNF hk hT hSL,
    joint_feasibility_iff_bandwidth_le hc₂ hfc₂ hdMin hdMax hP hB hNF hk hT hSL]

/-! ### Uniqueness of Symmetric Arrays and Stationary Link Limit -/

/-- At maximum bandwidth `B = generalMaxBandwidth P_Tx dMin dMax S_L N_F k T`, a positive pair
`(D₁, D₂)` satisfies both far-field and SNR constraints if and only if both arrays equal the
symmetric optimal aperture `Real.sqrt (RadioPropagation.wavelength c fc * dMin) / 4`. -/
theorem maxBandwidth_unique_symmetric_arrays
    {c fc dMin dMax P_Tx N_F k T S_L D₁ D₂ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (hP : 0 < P_Tx) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hSL : 0 < S_L) :
    let B := generalMaxBandwidth P_Tx dMin dMax S_L N_F k T
    let Dopt := Real.sqrt (RadioPropagation.wavelength c fc * dMin) / 4
    (0 < D₁ ∧ 0 < D₂ ∧
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c fc) dMin ∧
      snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax S_L) ↔
    (D₁ = Dopt ∧ D₂ = Dopt) := by
  intro B Dopt
  have hB : 0 < B := by dsimp only [B]; rw [generalMaxBandwidth_def]; positivity
  set lam := RadioPropagation.wavelength c fc
  have hlam : 0 < lam := RadioPropagation.wavelength_pos hc hfc
  have hfrom : RadioPropagation.fromDecibel (RadioPropagation.toDecibel S_L) = S_L :=
    RadioPropagation.fromDecibel_toDecibel hSL
  set p := -(Real.sqrt (lam * dMin) / 2)
  set q := lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
    (10 : ℝ) ^ (RadioPropagation.toDecibel S_L / 20)
  have hq_eq : q = (p / 2) ^ 2 :=
    discriminant_eq_of_bandwidth_eq hlam hdMin.le hdMax hP hB hNF hk hT hSL rfl
  have hDopt_pos : 0 < Dopt := by dsimp only [Dopt]; positivity
  have hDopt_eq : -p / 2 = Dopt := by dsimp only [p, Dopt]; ring
  constructor
  · rintro ⟨hD₁, hD₂, hff, hsnr⟩
    have hsum : D₁ + D₂ ≤ -p := by
      have h := (farFieldCondition_iff_sum_le (by positivity) hlam hdMin.le).mp hff
      dsimp only [p]; linarith
    have hprod : q ≤ D₁ * D₂ := by
      rw [← hfrom] at hsnr
      exact (snrCondition_iff_prod_ge hc hfc hP hD₁.le hD₂.le hB hNF hk hT hdMax).mp hsnr
    have hsq_zero : (D₁ + p / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have hD₁_eq : D₁ = Dopt := by linarith [sq_eq_zero_iff.mp hsq_zero]
    have hD₂_le : D₂ ≤ Dopt := by linarith
    have hD₂_ge : Dopt ≤ D₂ := by
      have hmul : Dopt * Dopt ≤ Dopt * D₂ := by
        rw [← hDopt_eq, show (-p / 2) * (-p / 2) = (p / 2) ^ 2 by ring, ← hq_eq, hDopt_eq,
          ← hD₁_eq]
        exact hprod
      exact le_of_mul_le_mul_left hmul hDopt_pos
    exact ⟨hD₁_eq, le_antisymm hD₂_le hD₂_ge⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hDopt_pos, hDopt_pos, ?_, ?_⟩
    · apply (farFieldCondition_iff_sum_le (by positivity) hlam hdMin.le).mpr
      dsimp only [Dopt]; linarith
    · rw [← hfrom,
        snrCondition_iff_prod_ge hc hfc hP hDopt_pos.le hDopt_pos.le hB hNF hk hT hdMax]
      change q ≤ Dopt * Dopt
      exact le_of_eq (by rw [hq_eq, ← hDopt_eq]; ring)

/-- Stationary far-field maximum bandwidth equivalence (`dMin = dMax = d`) between the general
linear formula and the logarithmic $\mathrm{dBm}$ / $\mathrm{dB}$ closed form. -/
theorem generalMaxBandwidth_stationary_eq
    {P_Tx_dBm S_L_dB N_F_dB k T d : ℝ} (hd : 0 < d) (hk : 0 < k) (hT : 0 < T) :
    generalMaxBandwidth (RadioPropagation.dBmToWatts P_Tx_dBm) d d
        (RadioPropagation.fromDecibel S_L_dB) (RadioPropagation.fromDecibel N_F_dB) k T =
      stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T := by
  rw [generalMaxBandwidth_def, stationaryMaxBandwidth_def,
    RadioPropagation.dBmToWatts_eq_fromDecibel_sub]
  have hnum : RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) =
      RadioPropagation.fromDecibel (P_Tx_dBm - 30) /
        (RadioPropagation.fromDecibel S_L_dB * RadioPropagation.fromDecibel N_F_dB) := by
    rw [show P_Tx_dBm - S_L_dB - N_F_dB - 30 = (P_Tx_dBm - 30) - (S_L_dB + N_F_dB) by ring,
      RadioPropagation.fromDecibel_sub, RadioPropagation.fromDecibel_add]
  rw [hnum]
  have hS : 0 < RadioPropagation.fromDecibel S_L_dB := RadioPropagation.fromDecibel_pos S_L_dB
  have hN : 0 < RadioPropagation.fromDecibel N_F_dB := RadioPropagation.fromDecibel_pos N_F_dB
  field_simp

/-- Feasibility characterization for a stationary link (`dMin = dMax = d`) in logarithmic
$\mathrm{dBm}$ / $\mathrm{dB}$ parameters. -/
theorem stationary_feasibility_iff
    {c fc P_Tx_dBm S_L_dB N_F_dB k T d B : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (hB : 0 < B) (hk : 0 < k) (hT : 0 < T) :
    (∃ D₁ > 0, ∃ D₂ > 0,
      farFieldCondition D₁ D₂ (RadioPropagation.wavelength c fc) d ∧
      snrCondition c fc (RadioPropagation.dBmToWatts P_Tx_dBm) D₁ D₂ B
        (RadioPropagation.fromDecibel N_F_dB) k T d (RadioPropagation.fromDecibel S_L_dB)) ↔
    B ≤ stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T := by
  rw [← generalMaxBandwidth_stationary_eq (P_Tx_dBm := P_Tx_dBm) (S_L_dB := S_L_dB)
    (N_F_dB := N_F_dB) hd hk hT]
  exact joint_feasibility_iff_bandwidth_le hc hfc hd hd
    (RadioPropagation.dBmToWatts_pos P_Tx_dBm) hB
    (RadioPropagation.fromDecibel_pos N_F_dB) hk hT
    (RadioPropagation.fromDecibel_pos S_L_dB)

end Papers.arxiv_2308_04418
