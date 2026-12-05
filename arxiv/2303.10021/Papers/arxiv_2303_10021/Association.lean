module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.DistanceDistributions

/-!
# Crossover Distances and Tier Association Probabilities (Lemmas 3 and 4)

This module proves strict antitonicity of the nominal RF and THz achievable rates with respect to
the relay-to-destination distance, derives the exact Lambert $W$ and power-law rate-matching
identities for the crossover distances $R_{\mathrm{R2T}}(r)$ and $R_{\mathrm{T2R}}(r)$, proves
that $R_{\mathrm{R2T}}$ and $R_{\mathrm{T2R}}$ are strictly increasing mutual inverses on
$(0, \infty)$ characterizing cross-tier rate dominance, and establishes Lemmas 3 and 4 of the
paper in both analytical integral form and Poisson point-process void-probability form.

## Main declarations

- `Papers.«arxiv-2303.10021».rf_nominalRate_strictAntiOn`,
  `Papers.«arxiv-2303.10021».thz_nominalRate_strictAntiOn`: strict decrease of nominal link rates
  with distance to $D$.
- `Papers.«arxiv-2303.10021».rR2T_pos`, `Papers.«arxiv-2303.10021».rT2R_pos`,
  `Papers.«arxiv-2303.10021».rateOfSnr_thz_rR2T`,
  `Papers.«arxiv-2303.10021».rateOfSnr_rf_rT2R`,
  `Papers.«arxiv-2303.10021».rT2R_rR2T`, `Papers.«arxiv-2303.10021».rR2T_rT2R`: positivity,
  exact rate-equality, and mutual-inverse identities for $R_{\mathrm{R2T}}$ and $R_{\mathrm{T2R}}$.
- `Papers.«arxiv-2303.10021».thz_nominalRate_lt_rf_nominalRate_iff`,
  `Papers.«arxiv-2303.10021».rf_nominalRate_lt_thz_nominalRate_iff`: cross-tier nominal rate
  dominance equivalences governing HRS relay selection.
- `Papers.«arxiv-2303.10021».rfAssocProb_eq_voidProb_wholePlane`,
  `Papers.«arxiv-2303.10021».rfAssocProbDisc_eq_voidProb_disc`,
  `Papers.«arxiv-2303.10021».thzAssocProb_eq_voidProb_wholePlane`,
  `Papers.«arxiv-2303.10021».thzAssocProbDisc_eq_voidProb_disc`: Lemmas 3 and 4 (conditional tier
  association probabilities).

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section III:
  nearest-relay nominal rate optimality, Lemma 3 (`\label{lemma5}`, Eqs. (15)--(16)), and
  Lemma 4 (`\label{lemma6}`, Eqs. (19)--(20)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2303_10021

/-! ### Monotonicity of nominal SNR and achievable rate with distance -/

/-- Nominal RF SNR `p.nominalSnr r` is strictly decreasing on `(0, ∞)`. -/
theorem rf_nominalSnr_strictAntiOn {p : RFParams} (hp : p.Positive) :
    StrictAntiOn p.nominalSnr (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases (RFParams.positive_iff p).mp hp with ⟨heps, hgain, _, hβ, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  rw [RFParams.nominalSnr_def, RFParams.snr_def, RFParams.nominalSnr_def, RFParams.snr_def]
  have hpow : r₂ ^ (-p.beta) < r₁ ^ (-p.beta) :=
    Real.rpow_lt_rpow_of_neg hr₁ hlt (neg_lt_zero.mpr hβ)
  have hc : 0 < p.eps * p.gain * p.gamma := by positivity
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hpow hc) zero_lt_one) hnoise

/-- Nominal RF achievable rate is strictly decreasing on `(0, ∞)`. -/
theorem rf_nominalRate_strictAntiOn {p : RFParams} (hp : p.Positive) :
    StrictAntiOn (fun r ↦ rateOfSnr p.bw (p.nominalSnr r)) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hbw : 0 < p.bw := (RFParams.positive_iff p).mp hp |>.2.2.2.2.1
  have h1 : -1 < p.nominalSnr r₂ := by linarith [p.nominalSnr_pos hp hr₂]
  have h2 : -1 < p.nominalSnr r₁ := by linarith [p.nominalSnr_pos hp hr₁]
  exact rateOfSnr_strictMonoOn hbw h1 h2 (rf_nominalSnr_strictAntiOn hp hr₁ hr₂ hlt)

/-- Nominal THz SNR `p.nominalSnr r` is strictly decreasing on `(0, ∞)`. -/
theorem thz_nominalSnr_strictAntiOn {p : THzParams} (hp : p.Positive) :
    StrictAntiOn p.nominalSnr (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases (THzParams.positive_iff p).mp hp with ⟨heps, hgain, _, hβ, _, _, _, hnoise, _⟩
  have hgam : 0 < p.gamma := p.gamma_pos hp
  rw [THzParams.nominalSnr_def, THzParams.snr_def, THzParams.nominalSnr_def, THzParams.snr_def]
  have hexp : Real.exp (-p.beta * r₂) < Real.exp (-p.beta * r₁) :=
    Real.exp_strictMono (by nlinarith)
  have hsq : p.noise * r₁ ^ 2 < p.noise * r₂ ^ 2 :=
    mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by rw [abs_of_pos hr₁, abs_of_pos hr₂]; exact hlt)) hnoise
  have hnum : p.eps * p.gain * p.gamma * Real.exp (-p.beta * r₂) * 1 <
      p.eps * p.gain * p.gamma * Real.exp (-p.beta * r₁) * 1 := by
    have hc : 0 < p.eps * p.gain * p.gamma := by positivity
    nlinarith
  have hr₁_pos : 0 < r₁ := hr₁
  have hden_pos : 0 < p.noise * r₁ ^ 2 := by positivity
  gcongr

/-- Nominal THz achievable rate is strictly decreasing on `(0, ∞)`. -/
theorem thz_nominalRate_strictAntiOn {p : THzParams} (hp : p.Positive) :
    StrictAntiOn (fun r ↦ rateOfSnr p.bw (p.nominalSnr r)) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hbw : 0 < p.bw := (THzParams.positive_iff p).mp hp |>.2.2.2.2.2.2.1
  have h1 : -1 < p.nominalSnr r₂ := by linarith [p.nominalSnr_pos hp hr₂]
  have h2 : -1 < p.nominalSnr r₁ := by linarith [p.nominalSnr_pos hp hr₁]
  exact rateOfSnr_strictMonoOn hbw h1 h2 (thz_nominalSnr_strictAntiOn hp hr₁ hr₂ hlt)

/-! ### Crossover distances `rR2T` and `rT2R`: positivity, rate matching, and inversion -/

private lemma rf_nominalSnr_eq_div (p : RFParams) {r : ℝ} (hr : 0 < r) :
    p.nominalSnr r = p.eps * p.gain * p.gamma / (r ^ p.beta * p.noise) := by
  rw [RFParams.nominalSnr_def, RFParams.snr_def, mul_one, Real.rpow_neg hr.le]
  ring

private lemma rR2T_inner_pos (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) :
    0 < ((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
      (net.rf.bw / net.thz.bw) - 1) *
      (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma)) := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  rcases (RFParams.positive_iff net.rf).mp hrf with ⟨_, _, _, _, hrf_bw, _, _⟩
  rcases (THzParams.positive_iff net.thz).mp hthz with
    ⟨hthz_eps, hthz_gain, _, _, _, _, hthz_bw, hthz_noise, _⟩
  have hthz_gam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
  have hsnr : 0 < net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise) := by
    rw [← rf_nominalSnr_eq_div net.rf hr]
    exact net.rf.nominalSnr_pos hrf hr
  have hpow : 1 < (1 + net.rf.eps * net.rf.gain * net.rf.gamma /
      (r ^ net.rf.beta * net.rf.noise)) ^ (net.rf.bw / net.thz.bw) :=
    Real.one_lt_rpow (by linarith) (div_pos hrf_bw hthz_bw)
  have hsub : 0 < (1 + net.rf.eps * net.rf.gain * net.rf.gamma /
      (r ^ net.rf.beta * net.rf.noise)) ^ (net.rf.bw / net.thz.bw) - 1 := sub_pos.mpr hpow
  positivity

/-- Positivity of the RF-to-THz crossover distance `rR2T net r` for `r > 0`. -/
theorem rR2T_pos (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 < r) :
    0 < rR2T net r := by
  have hthz := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.1
  have hβ : 0 < net.thz.beta := (THzParams.positive_iff net.thz).mp hthz |>.2.2.2.1
  rw [rR2T_def]
  have hin := rR2T_inner_pos net hpos hr
  have harg : 0 < (net.thz.beta / 2) *
      (((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
        (net.rf.bw / net.thz.bw) - 1) *
        (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) ^ (-(1 / 2 : ℝ)) :=
    mul_pos (half_pos hβ) (Real.rpow_pos_of_pos hin _)
  exact mul_pos (div_pos two_pos hβ) (Real.lambertW_pos harg)

/-- Exact nominal THz SNR at `rR2T net r`:
$\mathrm{SNR}_{\mathrm{THz}}^{\mathrm{nom}}(R_{\mathrm{R2T}}(r)) =
(1 + \mathrm{SNR}_{\mathrm{RF}}^{\mathrm{nom}}(r))^{B_{\mathrm{RF}}/B_{\mathrm{THz}}} - 1$. -/
theorem thz_nominalSnr_rR2T (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) :
    net.thz.nominalSnr (rR2T net r) =
      (1 + net.rf.nominalSnr r) ^ (net.rf.bw / net.thz.bw) - 1 := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, _⟩
  rcases (THzParams.positive_iff net.thz).mp hthz with
    ⟨heps, hgain, _, hβ, _, _, _, hnoise, _⟩
  have hgam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
  set u := ((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
    (net.rf.bw / net.thz.bw) - 1) * (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))
  have hu : 0 < u := rR2T_inner_pos net hpos hr
  set z := (net.thz.beta / 2) * u ^ (-(1 / 2 : ℝ))
  have hz : 0 < z := mul_pos (half_pos hβ) (Real.rpow_pos_of_pos hu _)
  set w := Real.lambertW z
  have hw_eq : w * Real.exp w = z := Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hrR : rR2T net r = (2 / net.thz.beta) * w := by
    rw [rR2T_def]
  have hden_eq : (rR2T net r) ^ 2 * Real.exp (net.thz.beta * rR2T net r) = u⁻¹ := by
    rw [hrR]
    have hbw : net.thz.beta * ((2 / net.thz.beta) * w) = 2 * w := by field_simp [hβ.ne']
    rw [hbw, mul_pow, show (2 : ℝ) * w = w + w by ring, Real.exp_add]
    have hsq : ((2 / net.thz.beta) ^ 2 * w ^ 2) * (Real.exp w * Real.exp w) =
        (4 / net.thz.beta ^ 2) * (w * Real.exp w) ^ 2 := by ring
    rw [hsq, hw_eq]
    dsimp [z]
    rw [mul_pow, ← Real.rpow_natCast (u ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hu.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    field_simp [hβ.ne']
    ring
  rw [THzParams.nominalSnr_def, THzParams.snr_def, mul_one,
    show -net.thz.beta * rR2T net r = -(net.thz.beta * rR2T net r) by ring, Real.exp_neg]
  have hfrac : net.thz.eps * net.thz.gain * net.thz.gamma *
      (Real.exp (net.thz.beta * rR2T net r))⁻¹ / (net.thz.noise * (rR2T net r) ^ 2) =
      (net.thz.eps * net.thz.gain * net.thz.gamma / net.thz.noise) *
        ((rR2T net r) ^ 2 * Real.exp (net.thz.beta * rR2T net r))⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  rw [hfrac, hden_eq, inv_inv, rf_nominalSnr_eq_div net.rf hr]
  dsimp [u]
  field_simp [heps.ne', hgain.ne', hgam.ne', hnoise.ne']

/-- Exact rate-matching property of `rR2T`: a THz relay at distance `rR2T net r` achieves the
exact same nominal rate as an RF relay at distance `r > 0`. -/
theorem rateOfSnr_thz_rR2T (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) :
    rateOfSnr net.thz.bw (net.thz.nominalSnr (rR2T net r)) =
      rateOfSnr net.rf.bw (net.rf.nominalSnr r) := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  have hrf_bw : 0 < net.rf.bw := (RFParams.positive_iff net.rf).mp hrf |>.2.2.2.2.1
  have hthz_bw : 0 < net.thz.bw := (THzParams.positive_iff net.thz).mp hthz |>.2.2.2.2.2.2.1
  have h1 : 0 < 1 + net.rf.nominalSnr r := by linarith [net.rf.nominalSnr_pos hrf hr]
  rw [rateOfSnr_def, thz_nominalSnr_rR2T net hpos hr, add_sub_cancel,
    Real.logb_rpow_eq_mul_logb_of_pos h1, rateOfSnr_def]
  field_simp [hthz_bw.ne']

private lemma rT2R_inner_pos (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) :
    0 < ((1 + net.thz.eps * net.thz.gain * net.thz.gamma /
      (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) - 1) *
      (net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma)) := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  rcases (RFParams.positive_iff net.rf).mp hrf with
    ⟨hrf_eps, hrf_gain, _, _, hrf_bw, hrf_noise, _⟩
  rcases (THzParams.positive_iff net.thz).mp hthz with
    ⟨hthz_eps, hthz_gain, _, _, _, _, hthz_bw, hthz_noise, _⟩
  have hrf_gam : 0 < net.rf.gamma := net.rf.gamma_pos hrf
  have hthz_gam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
  have hsnr : 0 < net.thz.eps * net.thz.gain * net.thz.gamma /
      (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise) := by positivity
  have hpow : 1 < (1 + net.thz.eps * net.thz.gain * net.thz.gamma /
      (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) :=
    Real.one_lt_rpow (by linarith) (div_pos hthz_bw hrf_bw)
  have hsub : 0 < (1 + net.thz.eps * net.thz.gain * net.thz.gamma /
      (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) - 1 :=
    sub_pos.mpr hpow
  positivity

/-- Positivity of the THz-to-RF crossover distance `rT2R net r` for `r > 0`. -/
theorem rT2R_pos (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 < r) :
    0 < rT2R net r := by
  rw [rT2R_def]
  exact Real.rpow_pos_of_pos (rT2R_inner_pos net hpos hr) _

/-- Exact nominal RF SNR at `rT2R net r`:
$\mathrm{SNR}_{\mathrm{RF}}^{\mathrm{nom}}(R_{\mathrm{T2R}}(r)) =
(1 + \mathrm{SNR}_{\mathrm{THz}}^{\mathrm{nom}}(r))^{B_{\mathrm{THz}}/B_{\mathrm{RF}}} - 1$. -/
theorem rf_nominalSnr_rT2R (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) :
    net.rf.nominalSnr (rT2R net r) =
      (1 + net.thz.nominalSnr r) ^ (net.thz.bw / net.rf.bw) - 1 := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, _, _, _, _⟩
  rcases (RFParams.positive_iff net.rf).mp hrf with
    ⟨heps, hgain, _, hβ, _, hnoise, _⟩
  have hgam : 0 < net.rf.gamma := net.rf.gamma_pos hrf
  set u := ((1 + net.thz.eps * net.thz.gain * net.thz.gamma /
    (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) - 1) *
    (net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma))
  have hu : 0 < u := rT2R_inner_pos net hpos hr
  have hrT : rT2R net r = u ^ (-(1 / net.rf.beta)) := rT2R_def net r
  rw [RFParams.nominalSnr_def, RFParams.snr_def, mul_one, hrT, ← Real.rpow_mul hu.le,
    show -(1 / net.rf.beta) * -net.rf.beta = 1 by field_simp [hβ.ne'], Real.rpow_one]
  have hthz_eq : net.thz.nominalSnr r = net.thz.eps * net.thz.gain * net.thz.gamma /
      (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise) := by
    rw [THzParams.nominalSnr_def, THzParams.snr_def, mul_one,
      show -net.thz.beta * r = -(net.thz.beta * r) by ring, Real.exp_neg,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  rw [hthz_eq]
  dsimp [u]
  field_simp [heps.ne', hgain.ne', hgam.ne', hnoise.ne']

/-- Exact rate-matching property of `rT2R`: an RF relay at distance `rT2R net r` achieves the
exact same nominal rate as a THz relay at distance `r > 0`. -/
theorem rateOfSnr_rf_rT2R (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) :
    rateOfSnr net.rf.bw (net.rf.nominalSnr (rT2R net r)) =
      rateOfSnr net.thz.bw (net.thz.nominalSnr r) := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  have hrf_bw : 0 < net.rf.bw := (RFParams.positive_iff net.rf).mp hrf |>.2.2.2.2.1
  have hthz_bw : 0 < net.thz.bw := (THzParams.positive_iff net.thz).mp hthz |>.2.2.2.2.2.2.1
  have h1 : 0 < 1 + net.thz.nominalSnr r := by linarith [net.thz.nominalSnr_pos hthz hr]
  rw [rateOfSnr_def, rf_nominalSnr_rT2R net hpos hr, add_sub_cancel,
    Real.logb_rpow_eq_mul_logb_of_pos h1, rateOfSnr_def]
  field_simp [hrf_bw.ne']

/-- Left-inverse identity `rT2R net (rR2T net r) = r` for `r > 0`. -/
theorem rT2R_rR2T (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 < r) :
    rT2R net (rR2T net r) = r := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, _, _, _, _⟩
  have hrf_bw : 0 < net.rf.bw := (RFParams.positive_iff net.rf).mp hrf |>.2.2.2.2.1
  have hrate : rateOfSnr net.rf.bw (net.rf.nominalSnr (rT2R net (rR2T net r))) =
      rateOfSnr net.rf.bw (net.rf.nominalSnr r) := by
    rw [rateOfSnr_rf_rT2R net hpos (rR2T_pos net hpos hr), rateOfSnr_thz_rR2T net hpos hr]
  exact (rf_nominalRate_strictAntiOn hrf).injOn (rT2R_pos net hpos (rR2T_pos net hpos hr)) hr hrate

/-- Right-inverse identity `rR2T net (rT2R net r) = r` for `r > 0`. -/
theorem rR2T_rT2R (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 < r) :
    rR2T net (rT2R net r) = r := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, _⟩
  have hrate : rateOfSnr net.thz.bw (net.thz.nominalSnr (rR2T net (rT2R net r))) =
      rateOfSnr net.thz.bw (net.thz.nominalSnr r) := by
    rw [rateOfSnr_thz_rR2T net hpos (rT2R_pos net hpos hr), rateOfSnr_rf_rT2R net hpos hr]
  exact (thz_nominalRate_strictAntiOn hthz).injOn
    (rR2T_pos net hpos (rT2R_pos net hpos hr)) hr hrate

/-- Cross-tier nominal rate dominance for RF selection: a reliable RF relay at distance `rRF > 0`
yields strictly higher nominal rate to $D$ than a reliable THz relay at distance `rTHz > 0` if
and only if `rR2T net rRF < rTHz`. -/
theorem thz_nominalRate_lt_rf_nominalRate_iff (net : HybridRelayNetwork) (hpos : net.Positive)
    {rRF rTHz : ℝ} (hrRF : 0 < rRF) (hrTHz : 0 < rTHz) :
    rateOfSnr net.thz.bw (net.thz.nominalSnr rTHz) <
        rateOfSnr net.rf.bw (net.rf.nominalSnr rRF) ↔
      rR2T net rRF < rTHz := by
  have hthz := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.1
  rw [← rateOfSnr_thz_rR2T net hpos hrRF]
  exact (thz_nominalRate_strictAntiOn hthz).lt_iff_gt hrTHz (rR2T_pos net hpos hrRF)

/-- Cross-tier nominal rate dominance for THz selection: a reliable THz relay at distance
`rTHz > 0` yields strictly higher nominal rate to $D$ than a reliable RF relay at distance
`rRF > 0` if and only if `rT2R net rTHz < rRF`. -/
theorem rf_nominalRate_lt_thz_nominalRate_iff (net : HybridRelayNetwork) (hpos : net.Positive)
    {rRF rTHz : ℝ} (hrRF : 0 < rRF) (hrTHz : 0 < rTHz) :
    rateOfSnr net.rf.bw (net.rf.nominalSnr rRF) <
        rateOfSnr net.thz.bw (net.thz.nominalSnr rTHz) ↔
      rT2R net rTHz < rRF := by
  have hrf := (HybridRelayNetwork.positive_iff net).mp hpos |>.1
  rw [← rateOfSnr_rf_rT2R net hpos hrTHz]
  exact (rf_nominalRate_strictAntiOn hrf).lt_iff_gt hrRF (rT2R_pos net hpos hrTHz)

/-- Strict monotonicity of `rR2T net` on `(0, ∞)`. -/
theorem rR2T_strictMonoOn (net : HybridRelayNetwork) (hpos : net.Positive) :
    StrictMonoOn (rR2T net) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  have hrate : rateOfSnr net.thz.bw (net.thz.nominalSnr (rR2T net r₂)) <
      rateOfSnr net.thz.bw (net.thz.nominalSnr (rR2T net r₁)) := by
    rw [rateOfSnr_thz_rR2T net hpos hr₂, rateOfSnr_thz_rR2T net hpos hr₁]
    exact rf_nominalRate_strictAntiOn hrf hr₁ hr₂ hlt
  exact (thz_nominalRate_strictAntiOn hthz).lt_iff_gt
    (rR2T_pos net hpos hr₂) (rR2T_pos net hpos hr₁) |>.mp hrate

/-- Strict monotonicity of `rT2R net` on `(0, ∞)`. -/
theorem rT2R_strictMonoOn (net : HybridRelayNetwork) (hpos : net.Positive) :
    StrictMonoOn (rT2R net) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  have hrate : rateOfSnr net.rf.bw (net.rf.nominalSnr (rT2R net r₂)) <
      rateOfSnr net.rf.bw (net.rf.nominalSnr (rT2R net r₁)) := by
    rw [rateOfSnr_rf_rT2R net hpos hr₂, rateOfSnr_rf_rT2R net hpos hr₁]
    exact thz_nominalRate_strictAntiOn hthz hr₁ hr₂ hlt
  exact (rf_nominalRate_strictAntiOn hrf).lt_iff_gt
    (rT2R_pos net hpos hr₂) (rT2R_pos net hpos hr₁) |>.mp hrate

/-! ### Lemmas 3 and 4: Conditional tier association probabilities -/

/-- Evaluation of `rfAssocProb net r` as `thzDistCCDF net (rR2T net r)`. -/
theorem rfAssocProb_eq_thzDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    rfAssocProb net r = thzDistCCDF net (rR2T net r) := by
  rw [rfAssocProb_def, intervalIntegral_thzDistPDF_zero net hpos (rR2T net r)]
  ring

/-- Evaluation of `rfAssocProbDisc net r` as `thzDistCCDF net (min (rR2T net r) net.rC)`. -/
theorem rfAssocProbDisc_eq_thzDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    rfAssocProbDisc net r = thzDistCCDF net (min (rR2T net r) net.rC) := by
  rw [rfAssocProbDisc_def, intervalIntegral_thzDistPDF_zero net hpos (min (rR2T net r) net.rC)]
  ring

/-- Evaluation of `thzAssocProb net r` as `rfDistCCDF net (rT2R net r)`. -/
theorem thzAssocProb_eq_rfDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    thzAssocProb net r = rfDistCCDF net (rT2R net r) := by
  rw [thzAssocProb_def, intervalIntegral_rfDistPDF_zero net hpos (rT2R net r)]
  ring

/-- Evaluation of `thzAssocProbDisc net r` as `rfDistCCDF net (min (rT2R net r) net.rC)`. -/
theorem thzAssocProbDisc_eq_rfDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    thzAssocProbDisc net r = rfDistCCDF net (min (rT2R net r) net.rC) := by
  rw [thzAssocProbDisc_def, intervalIntegral_rfDistPDF_zero net hpos (min (rT2R net r) net.rC)]
  ring

/-- **Lemma 3 (whole-plane model)**: given nearest reliable RF relay distance $r > 0$, the
probability that the nearest reliable THz relay lies strictly beyond $R_{\mathrm{R2T}}(r)$
equals $P_{\mathrm{RF}}^A(r) = 1 - \int_0^{R_{\mathrm{R2T}}(r)}
f_{R_D,\mathrm{THz}}(\rho)\,d\rho$. -/
theorem rfAssocProb_eq_voidProb_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net Set.univ))
    {r : ℝ} (hr : 0 < r) :
    P.real {ω | ENNReal.ofReal (rR2T net r) <
        nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))} =
      rfAssocProb net r := by
  rw [thzNearestDist_ccdf_wholePlane hpos hmTHz (rR2T_pos net hpos hr).le,
    rfAssocProb_eq_thzDistCCDF net hpos r]

/-- **Lemma 3 (finite-disc model)**: under deployment on $\mathcal{C}(x_D, R_C)$, the probability
that no reliable THz relay lies within $R_{\mathrm{R2T}}(r)$ equals
$P_{\mathrm{RF},\mathrm{disc}}^A(r)$. -/
theorem rfAssocProbDisc_eq_voidProb_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    {r : ℝ} (hr : 0 < r) :
    P.real {ω | ENNReal.ofReal (rR2T net r) <
        nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))} =
      rfAssocProbDisc net r := by
  rw [Measure.real_def, thzNearestDist_ennreal_ccdf_disc hpos hmTHz (rR2T_pos net hpos hr).le,
    ENNReal.toReal_ofReal (thzDistCCDF_pos net _).le, rfAssocProbDisc_eq_thzDistCCDF net hpos r]

/-- **Lemma 4 (whole-plane model)**: given nearest reliable THz relay distance $r > 0$, the
probability that the nearest reliable RF relay lies strictly beyond $R_{\mathrm{T2R}}(r)$
equals $P_{\mathrm{THz}}^A(r) = 1 - \int_0^{R_{\mathrm{T2R}}(r)}
f_{R_D,\mathrm{RF}}(\rho)\,d\rho$. -/
theorem thzAssocProb_eq_voidProb_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net Set.univ))
    {r : ℝ} (hr : 0 < r) :
    P.real {ω | ENNReal.ofReal (rT2R net r) <
        nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))} =
      thzAssocProb net r := by
  rw [rfNearestDist_ccdf_wholePlane hpos hmRF (rT2R_pos net hpos hr).le,
    thzAssocProb_eq_rfDistCCDF net hpos r]

/-- **Lemma 4 (finite-disc model)**: under deployment on $\mathcal{C}(x_D, R_C)$, the probability
that no reliable RF relay lies within $R_{\mathrm{T2R}}(r)$ equals
$P_{\mathrm{THz},\mathrm{disc}}^A(r)$. -/
theorem thzAssocProbDisc_eq_voidProb_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    {r : ℝ} (hr : 0 < r) :
    P.real {ω | ENNReal.ofReal (rT2R net r) <
        nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))} =
      thzAssocProbDisc net r := by
  rw [Measure.real_def, rfNearestDist_ennreal_ccdf_disc hpos hmRF (rT2R_pos net hpos hr).le,
    ENNReal.toReal_ofReal (rfDistCCDF_pos net _).le, thzAssocProbDisc_eq_rfDistCCDF net hpos r]

/-! ### Regularity and `[0, 1]` bounds for association probabilities -/

/-- Nonnegativity of `rfAssocProb net r` for all `r : ℝ`. -/
theorem rfAssocProb_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    0 ≤ rfAssocProb net r := by
  rw [rfAssocProb_eq_thzDistCCDF net hpos r]
  exact (thzDistCCDF_pos net _).le

/-- Upper bound `rfAssocProb net r ≤ 1` for `0 < r`. -/
theorem rfAssocProb_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) : rfAssocProb net r ≤ 1 := by
  rw [rfAssocProb_eq_thzDistCCDF net hpos r]
  exact thzDistCCDF_le_one net hpos (rR2T_pos net hpos hr).le

/-- Nonnegativity of `rfAssocProbDisc net r` for all `r : ℝ`. -/
theorem rfAssocProbDisc_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    0 ≤ rfAssocProbDisc net r := by
  rw [rfAssocProbDisc_eq_thzDistCCDF net hpos r]
  exact (thzDistCCDF_pos net _).le

/-- Upper bound `rfAssocProbDisc net r ≤ 1` for `0 < r`. -/
theorem rfAssocProbDisc_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) : rfAssocProbDisc net r ≤ 1 := by
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  rw [rfAssocProbDisc_eq_thzDistCCDF net hpos r]
  exact thzDistCCDF_le_one net hpos (le_min (rR2T_pos net hpos hr).le hrC.le)

/-- Nonnegativity of `thzAssocProb net r` for all `r : ℝ`. -/
theorem thzAssocProb_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    0 ≤ thzAssocProb net r := by
  rw [thzAssocProb_eq_rfDistCCDF net hpos r]
  exact (rfDistCCDF_pos net _).le

/-- Upper bound `thzAssocProb net r ≤ 1` for `0 < r`. -/
theorem thzAssocProb_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) : thzAssocProb net r ≤ 1 := by
  rw [thzAssocProb_eq_rfDistCCDF net hpos r]
  exact rfDistCCDF_le_one net hpos (rT2R_pos net hpos hr).le

/-- Nonnegativity of `thzAssocProbDisc net r` for all `r : ℝ`. -/
theorem thzAssocProbDisc_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    0 ≤ thzAssocProbDisc net r := by
  rw [thzAssocProbDisc_eq_rfDistCCDF net hpos r]
  exact (rfDistCCDF_pos net _).le

/-- Upper bound `thzAssocProbDisc net r ≤ 1` for `0 < r`. -/
theorem thzAssocProbDisc_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 < r) : thzAssocProbDisc net r ≤ 1 := by
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  rw [thzAssocProbDisc_eq_rfDistCCDF net hpos r]
  exact rfDistCCDF_le_one net hpos (le_min (rT2R_pos net hpos hr).le hrC.le)

/-- Continuity of `rR2T net` on `(0, ∞)`. -/
theorem continuousOn_rR2T (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rR2T net) (Ioi 0) := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, hthz, _, _, _⟩
  have hβ : 0 < net.thz.beta := (THzParams.positive_iff net.thz).mp hthz |>.2.2.2.1
  intro r hr
  have hr_pos : 0 < r := hr
  have hin_cont : ContinuousAt (fun x : ℝ ↦
      ((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (x ^ net.rf.beta * net.rf.noise)) ^
        (net.rf.bw / net.thz.bw) - 1) *
        (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) r := by
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hnoise : 0 < net.rf.noise := (RFParams.positive_iff net.rf).mp hrf |>.2.2.2.2.2.1
    have hrpow : 0 < r ^ net.rf.beta := Real.rpow_pos_of_pos hr_pos _
    have hpow_ne : r ^ net.rf.beta * net.rf.noise ≠ 0 := (mul_pos hrpow hnoise).ne'
    have hbase_pos : 0 < 1 + net.rf.eps * net.rf.gain * net.rf.gamma /
        (r ^ net.rf.beta * net.rf.noise) := by
      rw [← rf_nominalSnr_eq_div net.rf hr_pos]
      linarith [net.rf.nominalSnr_pos hrf hr_pos]
    refine ContinuousAt.mul (ContinuousAt.sub ?_ continuousAt_const) continuousAt_const
    refine ContinuousAt.rpow_const ?_ (Or.inl hbase_pos.ne')
    refine continuousAt_const.add (continuousAt_const.div ?_ hpow_ne)
    exact ((continuous_id.continuousAt.rpow_const (Or.inl hr_ne)).mul continuousAt_const)
  have hin_pos : 0 < ((1 + net.rf.eps * net.rf.gain * net.rf.gamma /
      (r ^ net.rf.beta * net.rf.noise)) ^ (net.rf.bw / net.thz.bw) - 1) *
      (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma)) :=
    rR2T_inner_pos net hpos hr_pos
  have harg_cont : ContinuousAt (fun x : ℝ ↦ (net.thz.beta / 2) *
      (((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (x ^ net.rf.beta * net.rf.noise)) ^
        (net.rf.bw / net.thz.bw) - 1) *
        (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) ^ (-(1 / 2 : ℝ))) r :=
    continuousAt_const.mul (hin_cont.rpow_const (Or.inl hin_pos.ne'))
  have harg_pos : 0 < (net.thz.beta / 2) *
      (((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
        (net.rf.bw / net.thz.bw) - 1) *
        (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) ^ (-(1 / 2 : ℝ)) :=
    mul_pos (half_pos hβ) (Real.rpow_pos_of_pos hin_pos _)
  have hw_cont : ContinuousAt Real.lambertW
      ((net.thz.beta / 2) *
        (((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
          (net.rf.bw / net.thz.bw) - 1) *
          (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) ^ (-(1 / 2 : ℝ))) :=
    Real.continuousAt_lambertW (by linarith [Real.exp_pos (-1), harg_pos])
  have hcomp : ContinuousAt (rR2T net) r := by
    rw [funext (rR2T_def net)]
    exact continuousAt_const.mul (ContinuousAt.comp (g := Real.lambertW) hw_cont harg_cont)
  exact hcomp.continuousWithinAt

/-- Continuity of `rT2R net` on `(0, ∞)`. -/
theorem continuousOn_rT2R (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rT2R net) (Ioi 0) := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, _⟩
  rcases (THzParams.positive_iff net.thz).mp hthz with
    ⟨heps, hgain, _, _, _, _, _, hnoise, _⟩
  have hgam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
  intro r hr
  have hr_pos : 0 < r := hr
  have hin_cont : ContinuousAt (fun x : ℝ ↦
      ((1 + net.thz.eps * net.thz.gain * net.thz.gamma /
        (x ^ 2 * Real.exp (net.thz.beta * x) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) - 1) *
        (net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma))) r := by
    have hden_ne : r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise ≠ 0 := by positivity
    have hbase_pos : 0 < 1 + net.thz.eps * net.thz.gain * net.thz.gamma /
        (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise) := by positivity
    refine ContinuousAt.mul (ContinuousAt.sub ?_ continuousAt_const) continuousAt_const
    refine ContinuousAt.rpow_const ?_ (Or.inl hbase_pos.ne')
    refine continuousAt_const.add (continuousAt_const.div ?_ hden_ne)
    exact ((continuous_id.continuousAt.pow 2).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuous_id.continuousAt))).mul
      continuousAt_const
  have hin_pos := rT2R_inner_pos net hpos hr_pos
  have hcomp : ContinuousAt (rT2R net) r := by
    rw [funext (rT2R_def net)]
    exact hin_cont.rpow_const (Or.inl hin_pos.ne')
  exact hcomp.continuousWithinAt

/-- Continuity of `rfAssocProb net` on `(0, ∞)`. -/
theorem continuousOn_rfAssocProb (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rfAssocProb net) (Ioi 0) := by
  have heq : EqOn (rfAssocProb net) (fun r ↦ thzDistCCDF net (rR2T net r)) (Ioi 0) :=
    fun r _ ↦ rfAssocProb_eq_thzDistCCDF net hpos r
  exact ((continuous_thzDistCCDF net hpos).comp_continuousOn (continuousOn_rR2T net hpos)).congr heq

/-- Continuity of `rfAssocProbDisc net` on `(0, ∞)`. -/
theorem continuousOn_rfAssocProbDisc (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rfAssocProbDisc net) (Ioi 0) := by
  have heq : EqOn (rfAssocProbDisc net)
      (fun r ↦ thzDistCCDF net (min (rR2T net r) net.rC)) (Ioi 0) :=
    fun r _ ↦ rfAssocProbDisc_eq_thzDistCCDF net hpos r
  exact ((continuous_thzDistCCDF net hpos).comp_continuousOn
    (ContinuousOn.inf (continuousOn_rR2T net hpos) continuousOn_const)).congr heq

/-- Continuity of `thzAssocProb net` on `(0, ∞)`. -/
theorem continuousOn_thzAssocProb (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (thzAssocProb net) (Ioi 0) := by
  have heq : EqOn (thzAssocProb net) (fun r ↦ rfDistCCDF net (rT2R net r)) (Ioi 0) :=
    fun r _ ↦ thzAssocProb_eq_rfDistCCDF net hpos r
  exact ((continuous_rfDistCCDF net hpos).comp_continuousOn (continuousOn_rT2R net hpos)).congr heq

/-- Continuity of `thzAssocProbDisc net` on `(0, ∞)`. -/
theorem continuousOn_thzAssocProbDisc (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (thzAssocProbDisc net) (Ioi 0) := by
  have heq : EqOn (thzAssocProbDisc net)
      (fun r ↦ rfDistCCDF net (min (rT2R net r) net.rC)) (Ioi 0) :=
    fun r _ ↦ thzAssocProbDisc_eq_rfDistCCDF net hpos r
  exact ((continuous_rfDistCCDF net hpos).comp_continuousOn
    (ContinuousOn.inf (continuousOn_rT2R net hpos) continuousOn_const)).congr heq

end Papers.arxiv_2303_10021
