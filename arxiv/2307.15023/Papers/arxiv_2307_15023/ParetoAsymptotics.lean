module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import Papers.arxiv_2307_15023.Defs
public import Papers.arxiv_2307_15023.ExtremeDesigns
public import Papers.arxiv_2307_15023.ParetoDesign
public import Papers.arxiv_2307_15023.SubspaceTradeoff

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Pareto-Optimal Ergodic, Outage, and High-SNR Asymptotic Analysis (Section III-C)

Formalizes the ergodic/outage sandwich inequalities, endpoint identities, high-SNR asymptotic
characterization of the Pareto boundary (Corollary 2), and beamforming high-SNR impact summary
(Remark 10) from Ouyang, Liu, and Zhang, *Revealing the Impact of Beamforming in ISAC*
(`arXiv:2307.15023v1`), under standard Lean axioms.

## Main declarations

- `paretoErgodicCommRate_mem_Icc`, `paretoAvgSensingRate_mem_Icc`, `paretoOutageProb_mem_Icc`:
  ergodic communication rate, average sensing rate, and outage probability sandwich bounds between
  the C-C and S-C extreme designs.
- `paretoErgodicCommRate_zero`, `paretoAvgSensingRate_zero`, `paretoErgodicCommRate_one`,
  `paretoAvgSensingRate_one`, `paretoOutageProb_zero`, `paretoOutageProb_one`:
  endpoint identities at `α = 0` (C-C) and `α = 1` (S-C).
- `tendsto_paretoAvgSensingRate_div_logb`, `tendsto_paretoErgodicCommRate_div_logb`:
  exact high-SNR slopes `L⁻¹` and `1` along the entire Pareto boundary.
- `paretoAvgSensingRate_powerOffset_eventually_mem`,
  `paretoAvgSensingRate_powerOffset_liminf_limsup`,
  `paretoErgodicCommRate_powerOffset_eventually_mem`,
  `paretoErgodicCommRate_powerOffset_liminf_limsup`:
  high-SNR power-offset bounds `L_s^α ∈ [L_s^s, L_s^c]` and `L_c^α ∈ [L_c^c, L_c^s]`.
- `paretoOutageProb_diversityOrder_eventually_mem`,
  `paretoOutageProb_diversityOrder_liminf_limsup`, `paretoOutageProb_isBigO_inv`:
  outage probability diversity-order bounds `D_c^α ∈ [1, M]` and asymptotic power-law bounds.
- `beamforming_highSNRSlope_invariant_and_offset_diversity_bounded`:
  summary theorem uniting high-SNR slope invariance with power-offset and diversity-order bounds.

## Source correspondence

- `Manuscript.tex`, Section III-C (`Pareto Optimal Design`):
  ergodic/outage sandwich inequalities and endpoints, Corollary 2, and Remark 10.
-/

namespace Papers.arxiv_2307_15023

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

public section

/-! ### Auxiliary Asymptotic Sandwich Lemmas -/

private lemma eventually_mem_Icc_of_tendsto_bounds {f lo hi : ℝ → ℝ} {a b : ℝ}
    (hlo : Tendsto lo atTop (𝓝 a)) (hhi : Tendsto hi atTop (𝓝 b))
    (hle_lo : lo ≤ᶠ[atTop] f) (hle_hi : f ≤ᶠ[atTop] hi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, a - ε ≤ f p ∧ f p ≤ b + ε := by
  have ha : ∀ᶠ p in atTop, a - ε < lo p := hlo.eventually (Ioi_mem_nhds (by linarith))
  have hb : ∀ᶠ p in atTop, hi p < b + ε := hhi.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [ha, hb, hle_lo, hle_hi] with p hpa hpb h1 h2
  exact ⟨hpa.le.trans h1, h2.trans hpb.le⟩

private lemma liminf_limsup_of_eventually_bounds {f : ℝ → ℝ} {a b : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in atTop, a - ε ≤ f p ∧ f p ≤ b + ε) :
    a ≤ Filter.liminf f atTop ∧ Filter.limsup f atTop ≤ b := by
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨b + 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hev 1 zero_lt_one] with p hp
    exact hp.2
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨a - 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hev 1 zero_lt_one] with p hp
    exact hp.1
  constructor
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle : a - ε ≤ Filter.liminf f atTop :=
      Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge
        ((hev ε hε).mono fun _ h ↦ h.1)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact Filter.limsup_le_of_le hbdd_ge.isCoboundedUnder_le
      ((hev ε hε).mono fun _ h ↦ h.2)

private lemma tendsto_logb_sub_mul_ccAvgSensingRate {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs : ℝ} (hαc : 0 < αc) (hαs : 0 < αs)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Tendsto (fun p ↦ Real.logb 2 p - (L : ℝ) * ccAvgSensingRate N L p αc αs hs)
      atTop (𝓝 (ccSensingPowerOffset N L αs hs)) := by
  have h0 := tendsto_ccAvgSensingRate_sub_offset (M := M) (N := N) (L := L)
    (by omega) (by omega) (by omega) hαc hαs hs0
  have h1 : Tendsto
      (fun p ↦ ccSensingPowerOffset N L αs hs -
        (L : ℝ) * (ccAvgSensingRate N L p αc αs hs -
          (L : ℝ)⁻¹ * (Real.logb 2 p - ccSensingPowerOffset N L αs hs)))
      atTop (𝓝 (ccSensingPowerOffset N L αs hs)) := by
    simpa using tendsto_const_nhds.sub (h0.const_mul (L : ℝ))
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine h1.congr fun p ↦ ?_
  field_simp [hLne]
  ring

private lemma tendsto_logb_sub_mul_scSensingRate {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {αs : ℝ} (hαs : 0 < αs) {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Tendsto (fun p ↦ Real.logb 2 p - (L : ℝ) * scSensingRate N L p αs hs)
      atTop (𝓝 (scSensingPowerOffset N L αs hs)) := by
  have h0 := tendsto_scSensingRate_sub_offset (N := N) (L := L) (by omega) (by omega) hαs hs0
  have h1 : Tendsto
      (fun p ↦ scSensingPowerOffset N L αs hs -
        (L : ℝ) * (scSensingRate N L p αs hs -
          (L : ℝ)⁻¹ * (Real.logb 2 p - scSensingPowerOffset N L αs hs)))
      atTop (𝓝 (scSensingPowerOffset N L αs hs)) := by
    simpa using tendsto_const_nhds.sub (h0.const_mul (L : ℝ))
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine h1.congr fun p ↦ ?_
  field_simp [hLne]
  ring

private lemma tendsto_logb_sub_ccErgodicCommRate {M : ℕ} (hM : 1 ≤ M) {αc : ℝ} (hαc : 0 < αc) :
    Tendsto (fun p ↦ Real.logb 2 p - ccErgodicCommRate M p αc)
      atTop (𝓝 (ccCommPowerOffset M αc)) := by
  have h0 := tendsto_ccErgodicCommRate_sub_offset (M := M) (by omega) hαc
  have h1 : Tendsto
      (fun p ↦ ccCommPowerOffset M αc -
        (ccErgodicCommRate M p αc - (Real.logb 2 p - ccCommPowerOffset M αc)))
      atTop (𝓝 (ccCommPowerOffset M αc)) := by
    simpa using tendsto_const_nhds.sub h0
  refine h1.congr fun p ↦ ?_
  ring

private lemma tendsto_logb_sub_scErgodicCommRate {M : ℕ} {αc : ℝ} (hαc : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Tendsto (fun p ↦ Real.logb 2 p - scErgodicCommRate p αc hs)
      atTop (𝓝 (scCommPowerOffset αc)) := by
  have h0 := tendsto_scErgodicCommRate_sub_offset hαc hs0
  have h1 : Tendsto
      (fun p ↦ scCommPowerOffset αc -
        (scErgodicCommRate p αc hs - (Real.logb 2 p - scCommPowerOffset αc)))
      atTop (𝓝 (scCommPowerOffset αc)) := by
    simpa using tendsto_const_nhds.sub h0
  refine h1.congr fun p ↦ ?_
  ring

private lemma eventually_ccOutageProb_pos {M : ℕ} (hM : 1 ≤ M) {αc R0 : ℝ}
    (hαc : 0 < αc) (hR0 : 0 < R0) :
    ∀ᶠ p in atTop, 0 < ccOutageProb M p αc R0 := by
  have h2R0 : (0 : ℝ) < (2 : ℝ) ^ R0 - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR0)
  have hasymp := tendsto_ccOutageProb_asymp (M := M) (by omega) hαc hR0
  have hpos := hasymp.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with p hp hdiv
  have hden : 0 < (2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ)) := by positivity
  exact (div_pos_iff_of_pos_right hden).mp hdiv

/-! ### Ergodic & Outage Sandwich Inequalities and Endpoints -/

/-- The Pareto-optimal ergodic communication rate lies between the S-C and C-C ergodic
communication rates for every `α ∈ [0, 1]`. -/
theorem paretoErgodicCommRate_mem_Icc {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αc αs α : ℝ} (hp : 0 < p) (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    scErgodicCommRate p αc hs ≤ paretoErgodicCommRate N L p αc αs α hs ∧
      paretoErgodicCommRate N L p αc αs α hs ≤ ccErgodicCommRate M p αc := by
  have hint_sc := integrable_scInstCommRate hαc hp.le hs0
  have hint_par := integrable_paretoInstCommRate hM hN hL hp hαc hαs hα hs0
  have hint_cc := integrable_ccInstCommRate (M := M) (by omega) hαc hp.le
  rw [scErgodicCommRate_def, paretoErgodicCommRate_def, ccErgodicCommRate_def]
  constructor
  · refine integral_mono_ae hint_sc hint_par ?_
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
    exact scInstCommRate_le_paretoInstCommRate hN hL hp hαs hα hc0 hs0
  · refine integral_mono_ae hint_par hint_cc ?_
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
    exact paretoInstCommRate_le_ccInstCommRate hN hL hp hαs hα hc0 hs0

/-- The Pareto-optimal average sensing rate lies between the C-C average sensing rate and the S-C
sensing rate for every `α ∈ [0, 1]`. -/
theorem paretoAvgSensingRate_mem_Icc {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αc αs α : ℝ} (hp : 0 < p) (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    ccAvgSensingRate N L p αc αs hs ≤ paretoAvgSensingRate N L p αc αs α hs ∧
      paretoAvgSensingRate N L p αc αs α hs ≤ scSensingRate N L p αs hs := by
  have hint_cc := integrable_ccInstSensingRate (M := M) (by omega) N L hαc hp.le hαs.le hs
  have hint_par := integrable_paretoInstSensingRate hM hN hL hp hαc hαs hα hs0
  rw [ccAvgSensingRate_def, paretoAvgSensingRate_def]
  constructor
  · refine integral_mono_ae hint_cc hint_par ?_
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
    exact ccInstSensingRate_le_paretoInstSensingRate hN hL hp hαs hα hc0 hs0
  · have hconst : scSensingRate N L p αs hs =
        ∫ _hc : EuclideanSpace ℂ (Fin M), scSensingRate N L p αs hs
          ∂(rayleighChannelMeasure M αc) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono_ae hint_par (integrable_const _) ?_
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
    exact paretoInstSensingRate_le_scSensingRate hN hL hp hαs hα hc0 hs0

/-- The Pareto-optimal outage probability lies between the C-C and S-C outage probabilities for
every `α ∈ [0, 1]`. -/
theorem paretoOutageProb_mem_Icc {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αc αs α : ℝ} (hp : 0 < p) (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (R0 : ℝ) {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    ccOutageProb M p αc R0 ≤ paretoOutageProb N L p αc αs α R0 hs ∧
      paretoOutageProb N L p αc αs α R0 hs ≤ scOutageProb p αc R0 hs := by
  rw [ccOutageProb_def, paretoOutageProb_def, scOutageProb_def]
  constructor
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0 hlt
    exact (paretoInstCommRate_le_ccInstCommRate hN hL hp hαs hα hc0 hs0).trans_lt hlt
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0 hlt
    exact (scInstCommRate_le_paretoInstCommRate hN hL hp hαs hα hc0 hs0).trans_lt hlt

/-- At `α = 0`, the Pareto-optimal ergodic communication rate equals the C-C ergodic communication
rate. -/
theorem paretoErgodicCommRate_zero {M N L : ℕ} (p αc αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoErgodicCommRate N L p αc αs 0 hs = ccErgodicCommRate M p αc := by
  rw [paretoErgodicCommRate_def, ccErgodicCommRate_def]
  simp_rw [paretoInstCommRate_zero]

/-- At `α = 0`, the Pareto-optimal average sensing rate equals the C-C average sensing rate. -/
theorem paretoAvgSensingRate_zero {M N L : ℕ} (p αc αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoAvgSensingRate N L p αc αs 0 hs = ccAvgSensingRate N L p αc αs hs := by
  rw [paretoAvgSensingRate_def, ccAvgSensingRate_def]
  simp_rw [paretoInstSensingRate_zero]

/-- At `α = 1`, the Pareto-optimal ergodic communication rate equals the S-C ergodic communication
rate. -/
theorem paretoErgodicCommRate_one {M N L : ℕ} (p αc αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoErgodicCommRate N L p αc αs 1 hs = scErgodicCommRate p αc hs := by
  rw [paretoErgodicCommRate_def, scErgodicCommRate_def]
  simp_rw [paretoInstCommRate_one]

/-- At `α = 1`, the Pareto-optimal average sensing rate equals the S-C sensing rate. -/
theorem paretoAvgSensingRate_one {M N L : ℕ} (p αc αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoAvgSensingRate N L p αc αs 1 hs = scSensingRate N L p αs hs := by
  rw [paretoAvgSensingRate_def]
  simp_rw [paretoInstSensingRate_one]
  rw [integral_const, probReal_univ, one_smul]

/-- At `α = 0`, the Pareto-optimal outage probability equals the C-C outage probability. -/
theorem paretoOutageProb_zero {M N L : ℕ} (p αc αs R0 : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoOutageProb N L p αc αs 0 R0 hs = ccOutageProb M p αc R0 := by
  rw [paretoOutageProb_def, ccOutageProb_def]
  simp_rw [paretoInstCommRate_zero]

/-- At `α = 1`, the Pareto-optimal outage probability equals the S-C outage probability. -/
theorem paretoOutageProb_one {M N L : ℕ} (p αc αs R0 : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoOutageProb N L p αc αs 1 R0 hs = scOutageProb p αc R0 hs := by
  rw [paretoOutageProb_def, scOutageProb_def]
  simp_rw [paretoInstCommRate_one]

/-! ### High-SNR Asymptotic Characterization of the Pareto Boundary -/

/-- The high-SNR slope of the Pareto-optimal average sensing rate equals `L⁻¹` for every
`α ∈ [0, 1]`. -/
theorem tendsto_paretoAvgSensingRate_div_logb {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Tendsto (fun p ↦ paretoAvgSensingRate N L p αc αs α hs / Real.logb 2 p)
      atTop (𝓝 (L : ℝ)⁻¹) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ccAvgSensingRate_div_logb (M := M) (N := N) (L := L)
      (by omega) (by omega) (by omega) hαc hαs hs0)
    (tendsto_scSensingRate_div_logb (N := N) (L := L) (by omega) (by omega) hαs hs0) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hlogp : 0 < Real.logb 2 p := Real.logb_pos one_lt_two hp
    exact div_le_div_of_nonneg_right
      (paretoAvgSensingRate_mem_Icc hM hN hL (zero_lt_one.trans hp) hαc hαs hα hs0).1 hlogp.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hlogp : 0 < Real.logb 2 p := Real.logb_pos one_lt_two hp
    exact div_le_div_of_nonneg_right
      (paretoAvgSensingRate_mem_Icc hM hN hL (zero_lt_one.trans hp) hαc hαs hα hs0).2 hlogp.le

/-- The high-SNR slope of the Pareto-optimal ergodic communication rate equals `1` for every
`α ∈ [0, 1]`. -/
theorem tendsto_paretoErgodicCommRate_div_logb {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Tendsto (fun p ↦ paretoErgodicCommRate N L p αc αs α hs / Real.logb 2 p)
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_scErgodicCommRate_div_logb hαc hs0)
    (tendsto_ccErgodicCommRate_div_logb (M := M) (by omega) hαc) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hlogp : 0 < Real.logb 2 p := Real.logb_pos one_lt_two hp
    exact div_le_div_of_nonneg_right
      (paretoErgodicCommRate_mem_Icc hM hN hL (zero_lt_one.trans hp) hαc hαs hα hs0).1 hlogp.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hlogp : 0 < Real.logb 2 p := Real.logb_pos one_lt_two hp
    exact div_le_div_of_nonneg_right
      (paretoErgodicCommRate_mem_Icc hM hN hL (zero_lt_one.trans hp) hαc hαs hα hs0).2 hlogp.le

/-- For every `ε > 0`, the finite-SNR sensing power offset `log_2 p - L R_s^α` eventually lies in
`[L_s^s - ε, L_s^c + ε]`. -/
theorem paretoAvgSensingRate_powerOffset_eventually_mem {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop,
      scSensingPowerOffset N L αs hs - ε ≤
        Real.logb 2 p - (L : ℝ) * paretoAvgSensingRate N L p αc αs α hs ∧
      Real.logb 2 p - (L : ℝ) * paretoAvgSensingRate N L p αc αs α hs ≤
        ccSensingPowerOffset N L αs hs + ε := by
  refine eventually_mem_Icc_of_tendsto_bounds
    (tendsto_logb_sub_mul_scSensingRate hN hL hαs hs0)
    (tendsto_logb_sub_mul_ccAvgSensingRate hM hN hL hαc hαs hs0) ?_ ?_ hε
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hle := (paretoAvgSensingRate_mem_Icc hM hN hL hp hαc hαs hα hs0).2
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hle := (paretoAvgSensingRate_mem_Icc hM hN hL hp hαc hαs hα hs0).1
    nlinarith [Nat.cast_nonneg (α := ℝ) L]

/-- The high-SNR sensing power-offset `liminf` and `limsup` of the Pareto-optimal average sensing
rate lie in `[L_s^s, L_s^c]`. -/
theorem paretoAvgSensingRate_powerOffset_liminf_limsup {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    scSensingPowerOffset N L αs hs ≤
      Filter.liminf (fun p ↦ Real.logb 2 p - (L : ℝ) * paretoAvgSensingRate N L p αc αs α hs)
        atTop ∧
    Filter.limsup (fun p ↦ Real.logb 2 p - (L : ℝ) * paretoAvgSensingRate N L p αc αs α hs)
        atTop ≤
      ccSensingPowerOffset N L αs hs :=
  liminf_limsup_of_eventually_bounds fun _ hε ↦
    paretoAvgSensingRate_powerOffset_eventually_mem hM hN hL hαc hαs hα hs0 hε

/-- For every `ε > 0`, the finite-SNR communication power offset `log_2 p - R_c^α` eventually lies
in `[L_c^c - ε, L_c^s + ε]`. -/
theorem paretoErgodicCommRate_powerOffset_eventually_mem {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop,
      ccCommPowerOffset M αc - ε ≤
        Real.logb 2 p - paretoErgodicCommRate N L p αc αs α hs ∧
      Real.logb 2 p - paretoErgodicCommRate N L p αc αs α hs ≤
        scCommPowerOffset αc + ε := by
  refine eventually_mem_Icc_of_tendsto_bounds
    (tendsto_logb_sub_ccErgodicCommRate hM hαc)
    (tendsto_logb_sub_scErgodicCommRate hαc hs0) ?_ ?_ hε
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    linarith [(paretoErgodicCommRate_mem_Icc hM hN hL hp hαc hαs hα hs0).2]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    linarith [(paretoErgodicCommRate_mem_Icc hM hN hL hp hαc hαs hα hs0).1]

/-- The high-SNR communication power-offset `liminf` and `limsup` of the Pareto-optimal ergodic
communication rate lie in `[L_c^c, L_c^s]`. -/
theorem paretoErgodicCommRate_powerOffset_liminf_limsup {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    ccCommPowerOffset M αc ≤
      Filter.liminf (fun p ↦ Real.logb 2 p - paretoErgodicCommRate N L p αc αs α hs) atTop ∧
    Filter.limsup (fun p ↦ Real.logb 2 p - paretoErgodicCommRate N L p αc αs α hs) atTop ≤
      scCommPowerOffset αc :=
  liminf_limsup_of_eventually_bounds fun _ hε ↦
    paretoErgodicCommRate_powerOffset_eventually_mem hM hN hL hαc hαs hα hs0 hε

/-- For every `ε > 0`, the finite-SNR outage diversity ratio `-log P_c^α / log p` eventually lies
in `[1 - ε, M + ε]`. -/
theorem paretoOutageProb_diversityOrder_eventually_mem {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs α R0 : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hR0 : 0 < R0) {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop,
      1 - ε ≤ -Real.log (paretoOutageProb N L p αc αs α R0 hs) / Real.log p ∧
      -Real.log (paretoOutageProb N L p αc αs α R0 hs) / Real.log p ≤ (M : ℝ) + ε := by
  refine eventually_mem_Icc_of_tendsto_bounds
    (tendsto_scOutageProb_diversityOrder hαc hR0 hs0)
    (tendsto_ccOutageProb_diversityOrder (M := M) (by omega) hαc hR0) ?_ ?_ hε
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      eventually_ccOutageProb_pos hM hαc hR0] with p hp hcc_pos
    have hsand := paretoOutageProb_mem_Icc hM hN hL (zero_lt_one.trans hp) hαc hαs hα R0 hs0
    have hpar_pos : 0 < paretoOutageProb N L p αc αs α R0 hs := hcc_pos.trans_le hsand.1
    have hlogp : 0 < Real.log p := Real.log_pos hp
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log hpar_pos hsand.2)) hlogp.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      eventually_ccOutageProb_pos hM hαc hR0] with p hp hcc_pos
    have hsand := paretoOutageProb_mem_Icc hM hN hL (zero_lt_one.trans hp) hαc hαs hα R0 hs0
    have hlogp : 0 < Real.log p := Real.log_pos hp
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log hcc_pos hsand.1)) hlogp.le

/-- The outage diversity-order `liminf` and `limsup` of the Pareto-optimal design lie in
`[1, M]`. -/
theorem paretoOutageProb_diversityOrder_liminf_limsup {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : 1 ≤ L) {αc αs α R0 : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hR0 : 0 < R0) {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    (1 : ℝ) ≤
      Filter.liminf (fun p ↦ -Real.log (paretoOutageProb N L p αc αs α R0 hs) / Real.log p)
        atTop ∧
    Filter.limsup (fun p ↦ -Real.log (paretoOutageProb N L p αc αs α R0 hs) / Real.log p)
        atTop ≤
      (M : ℝ) :=
  liminf_limsup_of_eventually_bounds fun _ hε ↦
    paretoOutageProb_diversityOrder_eventually_mem hM hN hL hαc hαs hα hR0 hs0 hε

/-- Asymptotic power-law sandwich for the Pareto-optimal outage probability:
`P_c^α(p) = O(p⁻¹)` and `p^{-M} = O(P_c^α(p))` as `p → ∞`. -/
theorem paretoOutageProb_isBigO_inv {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {αc αs α R0 : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hR0 : 0 < R0)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    ((fun p ↦ paretoOutageProb N L p αc αs α R0 hs) =O[atTop] (fun p : ℝ ↦ p⁻¹)) ∧
      ((fun p : ℝ ↦ p ^ (-(M : ℝ))) =O[atTop]
        (fun p ↦ paretoOutageProb N L p αc αs α R0 hs)) := by
  have h2R0 : (0 : ℝ) < (2 : ℝ) ^ R0 - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR0)
  constructor
  · have hsc := (tendsto_scOutageProb_asymp hαc hR0 hs0).eventually
      (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    refine Asymptotics.IsBigO.of_bound (2 * ((2 ^ R0 - 1) / αc)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsc] with p hp hsc_lt
    have hden : 0 < (2 ^ R0 - 1) / (p * αc) := div_pos h2R0 (mul_pos hp hαc)
    have hsc_le : scOutageProb p αc R0 hs ≤ 2 * ((2 ^ R0 - 1) / αc) * p⁻¹ := by
      have h1 : scOutageProb p αc R0 hs ≤ 2 * ((2 ^ R0 - 1) / (p * αc)) :=
        ((div_lt_iff₀ hden).mp hsc_lt).le
      calc
        scOutageProb p αc R0 hs ≤ 2 * ((2 ^ R0 - 1) / (p * αc)) := h1
        _ = 2 * ((2 ^ R0 - 1) / αc) * p⁻¹ := by field_simp [hp.ne', hαc.ne']
    have hpar_nn : 0 ≤ paretoOutageProb N L p αc αs α R0 hs := by
      rw [paretoOutageProb_def]; exact measureReal_nonneg
    have hpar_le := (paretoOutageProb_mem_Icc hM hN hL hp hαc hαs hα R0 hs0).2.trans hsc_le
    rw [Real.norm_of_nonneg hpar_nn, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact hpar_le
  · have hcc := (tendsto_ccOutageProb_asymp (M := M) (by omega) hαc hR0).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    set c : ℝ := (2 ^ R0 - 1) ^ M / (αc ^ M * (M.factorial : ℝ))
    have hc_pos : 0 < c := by positivity
    refine Asymptotics.IsBigO.of_bound (2 / c) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hcc] with p hp hcc_gt
    have hden : 0 < (2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ)) := by positivity
    have hden_eq : (2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ)) =
        c * p ^ (-(M : ℝ)) := by
      rw [Real.rpow_neg hp.le, Real.rpow_natCast]
      simp only [c]
      field_simp [hp.ne', hαc.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)]
    have hcc_ge : (1 / 2 : ℝ) * (c * p ^ (-(M : ℝ))) ≤ ccOutageProb M p αc R0 := by
      rw [← hden_eq]
      exact ((lt_div_iff₀ hden).mp hcc_gt).le
    have hpar_ge : (1 / 2 : ℝ) * (c * p ^ (-(M : ℝ))) ≤
        paretoOutageProb N L p αc αs α R0 hs :=
      hcc_ge.trans (paretoOutageProb_mem_Icc hM hN hL hp hαc hαs hα R0 hs0).1
    have hrpow_nn : 0 ≤ p ^ (-(M : ℝ)) := Real.rpow_nonneg hp.le _
    have hpar_nn : 0 ≤ paretoOutageProb N L p αc αs α R0 hs := by
      rw [paretoOutageProb_def]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hrpow_nn, Real.norm_of_nonneg hpar_nn]
    have hmul : (2 / c) * ((1 / 2 : ℝ) * (c * p ^ (-(M : ℝ)))) = p ^ (-(M : ℝ)) := by
      field_simp [hc_pos.ne']
    calc
      p ^ (-(M : ℝ)) = (2 / c) * ((1 / 2 : ℝ) * (c * p ^ (-(M : ℝ)))) := hmul.symm
      _ ≤ (2 / c) * paretoOutageProb N L p αc αs α R0 hs :=
        mul_le_mul_of_nonneg_left hpar_ge (by positivity)

/-! ### High-SNR Impact of Beamforming Design -/

/-- The S-C sensing high-SNR power offset never exceeds the C-C sensing high-SNR power offset. -/
theorem scSensingPowerOffset_le_ccSensingPowerOffset {M : ℕ} (N L : ℕ) (αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    scSensingPowerOffset N L αs hs ≤ ccSensingPowerOffset N L αs hs := by
  have hdiff := ccSensingPowerOffset_sub_scSensingPowerOffset N L αs hs
  have hsum_nn :
      0 ≤ ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
  linarith

/-- The C-C communication high-SNR power offset never exceeds the S-C communication high-SNR
power offset for `M ≥ 1`. -/
theorem ccCommPowerOffset_le_scCommPowerOffset {M : ℕ} (hM : 1 ≤ M) (αc : ℝ) :
    ccCommPowerOffset M αc ≤ scCommPowerOffset αc := by
  have hdiff := scCommPowerOffset_sub_ccCommPowerOffset_eq_sum (by omega : 0 < M) αc
  have hsum_nn :
      0 ≤ ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
  linarith

/-- Summary of the high-SNR impact of ISAC beamforming: the communication high-SNR slope (`1`) and
sensing high-SNR slope (`L⁻¹`) are invariant across the C-C, S-C, and Pareto-optimal designs for
all `α ∈ [0, 1]`, while the sensing power offset lies in `[L_s^s, L_s^c]`, the communication power
offset lies in `[L_c^c, L_c^s]`, and the outage diversity order lies in `[1, M]`. -/
theorem beamforming_highSNRSlope_invariant_and_offset_diversity_bounded {M N L : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) {αc αs R0 : ℝ}
    (hαc : 0 < αc) (hαs : 0 < αs) (hR0 : 0 < R0)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    Tendsto (fun p ↦ ccErgodicCommRate M p αc / Real.logb 2 p) atTop (𝓝 1) ∧
    Tendsto (fun p ↦ scErgodicCommRate p αc hs / Real.logb 2 p) atTop (𝓝 1) ∧
    Tendsto (fun p ↦ ccAvgSensingRate N L p αc αs hs / Real.logb 2 p) atTop (𝓝 (L : ℝ)⁻¹) ∧
    Tendsto (fun p ↦ scSensingRate N L p αs hs / Real.logb 2 p) atTop (𝓝 (L : ℝ)⁻¹) ∧
    Tendsto (fun p ↦ -Real.log (ccOutageProb M p αc R0) / Real.log p) atTop (𝓝 (M : ℝ)) ∧
    Tendsto (fun p ↦ -Real.log (scOutageProb p αc R0 hs) / Real.log p) atTop (𝓝 1) ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun p ↦ paretoErgodicCommRate N L p αc αs α hs / Real.logb 2 p) atTop (𝓝 1) ∧
      Tendsto (fun p ↦ paretoAvgSensingRate N L p αc αs α hs / Real.logb 2 p)
        atTop (𝓝 (L : ℝ)⁻¹) ∧
      (scSensingPowerOffset N L αs hs ≤
        Filter.liminf (fun p ↦ Real.logb 2 p - (L : ℝ) * paretoAvgSensingRate N L p αc αs α hs)
          atTop ∧
        Filter.limsup (fun p ↦ Real.logb 2 p - (L : ℝ) * paretoAvgSensingRate N L p αc αs α hs)
          atTop ≤ ccSensingPowerOffset N L αs hs) ∧
      (ccCommPowerOffset M αc ≤
        Filter.liminf (fun p ↦ Real.logb 2 p - paretoErgodicCommRate N L p αc αs α hs) atTop ∧
        Filter.limsup (fun p ↦ Real.logb 2 p - paretoErgodicCommRate N L p αc αs α hs) atTop ≤
          scCommPowerOffset αc) ∧
      ((1 : ℝ) ≤
        Filter.liminf (fun p ↦ -Real.log (paretoOutageProb N L p αc αs α R0 hs) / Real.log p)
          atTop ∧
        Filter.limsup (fun p ↦ -Real.log (paretoOutageProb N L p αc αs α R0 hs) / Real.log p)
          atTop ≤ (M : ℝ)) :=
  ⟨tendsto_ccErgodicCommRate_div_logb (by omega) hαc,
   tendsto_scErgodicCommRate_div_logb hαc hs0,
   tendsto_ccAvgSensingRate_div_logb (by omega) (by omega) (by omega) hαc hαs hs0,
   tendsto_scSensingRate_div_logb (by omega) (by omega) hαs hs0,
   tendsto_ccOutageProb_diversityOrder (M := M) (by omega) hαc hR0,
   tendsto_scOutageProb_diversityOrder hαc hR0 hs0,
   fun _ hα ↦
    ⟨tendsto_paretoErgodicCommRate_div_logb hM hN hL hαc hαs hα hs0,
     tendsto_paretoAvgSensingRate_div_logb hM hN hL hαc hαs hα hs0,
     paretoAvgSensingRate_powerOffset_liminf_limsup hM hN hL hαc hαs hα hs0,
     paretoErgodicCommRate_powerOffset_liminf_limsup hM hN hL hαc hαs hα hs0,
     paretoOutageProb_diversityOrder_liminf_limsup hM hN hL hαc hαs hα hR0 hs0⟩⟩

end

end Papers.arxiv_2307_15023
