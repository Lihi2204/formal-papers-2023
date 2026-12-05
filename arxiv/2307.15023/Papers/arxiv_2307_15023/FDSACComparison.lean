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

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.AEMeasurableOrder

/-!
# Performance of FDSAC and Rate-Region Comparison (Section IV)

Formalizes the performance analysis of frequency-division sensing and communications (FDSAC) and
its comparison with ISAC from Section IV of Ouyang, Liu, and Zhang, *Revealing the Impact of
Beamforming in ISAC* (`arXiv:2307.15023v1`), under standard Lean axioms.

## Main declarations

- `fdsacErgodicCommRate_eq_mul_ccErgodicCommRate`, `fdsacOutageProb_eq_ccOutageProb`,
  `fdsacOutageProb_eq_regularizedGamma`, `fdsacSensingRate_eq_mul_scSensingRate`,
  `integrable_fdsacInstCommRate`: exact reductions of FDSAC metrics to C-C and S-C metrics.
- `tendsto_fdsacOutageProb_diversityOrder`, `tendsto_fdsacErgodicCommRate_div_logb`,
  `tendsto_fdsacSensingRate_div_logb`: diversity order `M` and high-SNR slopes `κ` and
  `(1 - κ) / L` of FDSAC.
- `ergodicFDSACRateRegion_nonempty`, `ergodicFDSACRateRegion_cc_endpoint`,
  `ergodicFDSACRateRegion_sc_endpoint`, `isac_highSNRSlope_gt_fdsac`,
  `isac_highSNRSlope_ge_fdsac`: FDSAC rate-region endpoints and ISAC vs. FDSAC high-SNR slope
  comparison.
- `fdsacMatchedBeamformer`, `instFDSACRateRegion_subset_instISACRateRegion`,
  `ergodicFDSACRateRegion_subset_ergodicISACAchievableRateRegion`: explicit measurable unit-norm
  ISAC beamforming policy covering the entire FDSAC rate region both instantaneously and
  ergodically.

## Source correspondence

- `Manuscript.tex`, Section IV (`Performance of FDSAC`):
  Corollaries 3 and 4, Remark 12 (Table I), Theorem 8, and Remark 13.
-/

namespace Papers.arxiv_2307_15023

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Topology

public section

/-! ### Exact FDSAC Reductions to C-C and S-C -/

/-- At `κ = 0`, the ergodic FDSAC communication rate vanishes. -/
theorem fdsacErgodicCommRate_zero_kappa (M : ℕ) (p αc μ : ℝ) :
    fdsacErgodicCommRate M p αc 0 μ = 0 := by
  rw [fdsacErgodicCommRate_def]
  simp [fdsacInstCommRate_def]

/-- For `κ > 0`, the ergodic FDSAC communication rate scales the C-C ergodic communication rate at
effective transmit power `(μ / κ) * p`. -/
theorem fdsacErgodicCommRate_eq_mul_ccErgodicCommRate (M : ℕ) (p αc : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (μ : ℝ) :
    fdsacErgodicCommRate M p αc κ μ = κ * ccErgodicCommRate M ((μ / κ) * p) αc := by
  rw [fdsacErgodicCommRate_def, ccErgodicCommRate_def, ← integral_const_mul]
  congr 1
  ext hc
  rw [fdsacInstCommRate_def, ccInstCommRate_def]
  simp [hκ.ne']

/-- For `κ > 0`, the FDSAC outage probability at target rate `R0` equals the C-C outage probability
at power `(μ / κ) * p` and target rate `R0 / κ`. -/
theorem fdsacOutageProb_eq_ccOutageProb (M : ℕ) (p αc : ℝ) {κ : ℝ} (hκ : 0 < κ) (μ R0 : ℝ) :
    fdsacOutageProb M p αc κ μ R0 = ccOutageProb M ((μ / κ) * p) αc (R0 / κ) := by
  rw [fdsacOutageProb_def, ccOutageProb_def]
  congr 1
  ext hc
  simp only [mem_ofPred_eq, fdsacInstCommRate_def, ccInstCommRate_def, hκ.ne', ↓reduceIte]
  exact ⟨fun h ↦ (lt_div_iff₀' hκ).mpr h, fun h ↦ (lt_div_iff₀' hκ).mp h⟩

/-- Closed-form regularized incomplete Gamma expression for the FDSAC outage probability. -/
theorem fdsacOutageProb_eq_regularizedGamma {M : ℕ} (hM : 0 < M) {p αc κ μ : ℝ}
    (hp : 0 < p) (hαc : 0 < αc) (hκ : 0 < κ) (hμ : 0 < μ) (R0 : ℝ) :
    fdsacOutageProb M p αc κ μ R0 =
      TauCeti.regularizedGamma (M : ℝ) ((2 ^ (R0 / κ) - 1) / ((μ / κ) * p * αc)) := by
  rw [fdsacOutageProb_eq_ccOutageProb M p αc hκ μ R0]
  exact ccOutageProb_eq_regularizedGamma hM (mul_pos (div_pos hμ hκ) hp) hαc (R0 / κ)

/-- At `κ = 1`, the FDSAC sensing rate vanishes. -/
theorem fdsacSensingRate_one_kappa {M : ℕ} (N L : ℕ) (p αs μ : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    fdsacSensingRate N L p αs 1 μ hs = 0 := by
  rw [fdsacSensingRate_def]
  simp

/-- For `κ ≠ 1` and nonzero sensing channel `hs`, the FDSAC sensing rate scales the S-C sensing
rate at effective transmit power `((1 - μ) / (1 - κ)) * p`. -/
theorem fdsacSensingRate_eq_mul_scSensingRate {M : ℕ} (N L : ℕ) (p αs : ℝ) {κ : ℝ} (hκ : κ ≠ 1)
    (μ : ℝ) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    fdsacSensingRate N L p αs κ μ hs =
      (1 - κ) * scSensingRate N L (((1 - μ) / (1 - κ)) * p) αs hs := by
  rw [fdsacSensingRate_def, scSensingRate_eq N L _ αs hhs]
  simp only [hκ, ↓reduceIte]
  ring

/-- The instantaneous FDSAC communication rate is integrable under the Rayleigh fading law. -/
theorem integrable_fdsacInstCommRate {M : ℕ} (hM : 0 < M) {p αc κ μ : ℝ}
    (hαc : 0 < αc) (hp : 0 ≤ p) (hκ : κ ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    Integrable (fdsacInstCommRate p κ μ) (rayleighChannelMeasure M αc) := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    have hzero : @fdsacInstCommRate M p 0 μ = fun _ ↦ (0 : ℝ) := by
      ext hc; rw [fdsacInstCommRate_def]; simp
    rw [hzero]
    exact integrable_zero _ _ _
  · have hκpos : 0 < κ := lt_of_le_of_ne hκ.1 (Ne.symm hκ0)
    have hp' : 0 ≤ (μ / κ) * p := mul_nonneg (div_nonneg hμ.1 hκpos.le) hp
    have heq : @fdsacInstCommRate M p κ μ =
        fun hc : EuclideanSpace ℂ (Fin M) ↦ κ * ccInstCommRate ((μ / κ) * p) hc := by
      ext hc
      rw [fdsacInstCommRate_def, ccInstCommRate_def]
      simp [hκ0]
    rw [heq]
    exact (integrable_ccInstCommRate hM hαc hp').const_mul κ

/-! ### High-SNR Asymptotics of FDSAC (Diversity Order and High-SNR Slopes) -/

private lemma tendsto_log_const_mul_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℝ ↦ Real.log (c * p) / Real.log p) atTop (𝓝 1) := by
  have hinv : Tendsto (fun p : ℝ ↦ Real.log c / Real.log p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)
  have hlim : Tendsto (fun p : ℝ ↦ 1 + Real.log c / Real.log p) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hlogp : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  rw [Real.log_mul hc.ne' hp_pos.ne']
  field_simp [hlogp]
  ring

private lemma tendsto_logb_const_mul_div_logb {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℝ ↦ Real.logb 2 (c * p) / Real.logb 2 p) atTop (𝓝 1) := by
  refine (tendsto_log_const_mul_div_log hc).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p _
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Real.logb]
  field_simp [hlog2]

/-- The diversity order of the FDSAC outage probability equals `M` (for `κ > 0`, `μ > 0`,
`R0 > 0`). -/
theorem tendsto_fdsacOutageProb_diversityOrder {M : ℕ} (hM : 0 < M) {αc κ μ R0 : ℝ}
    (hαc : 0 < αc) (hκ : 0 < κ) (hμ : 0 < μ) (hR0 : 0 < R0) :
    Tendsto (fun p ↦ -Real.log (fdsacOutageProb M p αc κ μ R0) / Real.log p)
      atTop (𝓝 (M : ℝ)) := by
  set c : ℝ := μ / κ
  have hc : 0 < c := div_pos hμ hκ
  have hscale : Tendsto (fun p : ℝ ↦ c * p) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hcc : Tendsto (fun p : ℝ ↦ -Real.log (ccOutageProb M (c * p) αc (R0 / κ)) /
      Real.log (c * p)) atTop (𝓝 (M : ℝ)) :=
    (tendsto_ccOutageProb_diversityOrder hM hαc (div_pos hR0 hκ)).comp hscale
  have hprod : Tendsto
      (fun p : ℝ ↦ (-Real.log (ccOutageProb M (c * p) αc (R0 / κ)) / Real.log (c * p)) *
        (Real.log (c * p) / Real.log p)) atTop (𝓝 (M : ℝ)) := by
    simpa using hcc.mul (tendsto_log_const_mul_div_log hc)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hscale.eventually (eventually_gt_atTop (1 : ℝ))]
    with p _ hcp
  have hlog_cp : Real.log (c * p) ≠ 0 := (Real.log_pos hcp).ne'
  rw [fdsacOutageProb_eq_ccOutageProb M p αc hκ μ R0, div_mul_div_cancel₀ hlog_cp]

/-- The high-SNR slope of the ergodic FDSAC communication rate equals `κ` (for `κ ∈ (0, 1]`,
`μ > 0`). -/
theorem tendsto_fdsacErgodicCommRate_div_logb {M : ℕ} (hM : 0 < M) {αc κ μ : ℝ}
    (hαc : 0 < αc) (hκ : κ ∈ Ioc (0 : ℝ) 1) (hμ : 0 < μ) :
    Tendsto (fun p ↦ fdsacErgodicCommRate M p αc κ μ / Real.logb 2 p) atTop (𝓝 κ) := by
  set c : ℝ := μ / κ
  have hc : 0 < c := div_pos hμ hκ.1
  have hscale : Tendsto (fun p : ℝ ↦ c * p) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hcc : Tendsto (fun p : ℝ ↦ ccErgodicCommRate M (c * p) αc / Real.logb 2 (c * p))
      atTop (𝓝 1) :=
    (tendsto_ccErgodicCommRate_div_logb hM hαc).comp hscale
  have hprod : Tendsto
      (fun p : ℝ ↦ κ * ((ccErgodicCommRate M (c * p) αc / Real.logb 2 (c * p)) *
        (Real.logb 2 (c * p) / Real.logb 2 p))) atTop (𝓝 κ) := by
    simpa using (hcc.mul (tendsto_logb_const_mul_div_logb hc)).const_mul κ
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hscale.eventually (eventually_gt_atTop (1 : ℝ))]
    with p _ hcp
  have hlog_cp : Real.logb 2 (c * p) ≠ 0 := (Real.logb_pos one_lt_two hcp).ne'
  rw [fdsacErgodicCommRate_eq_mul_ccErgodicCommRate M p αc hκ.1 μ,
    div_mul_div_cancel₀ hlog_cp, mul_div_assoc]

/-- At `κ = 0`, the high-SNR slope of the ergodic FDSAC communication rate equals `0`. -/
theorem tendsto_fdsacErgodicCommRate_div_logb_zero (M : ℕ) (αc μ : ℝ) :
    Tendsto (fun p ↦ fdsacErgodicCommRate M p αc 0 μ / Real.logb 2 p) atTop (𝓝 0) := by
  simp [fdsacErgodicCommRate_zero_kappa]

/-- The high-SNR slope of the FDSAC sensing rate equals `(1 - κ) / L` (for `κ ∈ [0, 1)`,
`μ < 1`). -/
theorem tendsto_fdsacSensingRate_div_logb {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {αs κ μ : ℝ} (hαs : 0 < αs) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0)
    (hκ : κ ∈ Ico (0 : ℝ) 1) (hμ : μ < 1) :
    Tendsto (fun p ↦ fdsacSensingRate N L p αs κ μ hs / Real.logb 2 p)
      atTop (𝓝 ((1 - κ) / (L : ℝ))) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ.2
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ
  set c : ℝ := (1 - μ) / (1 - κ)
  have hc : 0 < c := div_pos h1μ h1κ
  have hscale : Tendsto (fun p : ℝ ↦ c * p) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hsc : Tendsto (fun p : ℝ ↦ scSensingRate N L (c * p) αs hs / Real.logb 2 (c * p))
      atTop (𝓝 (L : ℝ)⁻¹) :=
    (tendsto_scSensingRate_div_logb hN hL hαs hhs).comp hscale
  have hprod : Tendsto
      (fun p : ℝ ↦ (1 - κ) * ((scSensingRate N L (c * p) αs hs / Real.logb 2 (c * p)) *
        (Real.logb 2 (c * p) / Real.logb 2 p))) atTop (𝓝 ((1 - κ) / (L : ℝ))) := by
    simpa [div_eq_mul_inv] using (hsc.mul (tendsto_logb_const_mul_div_logb hc)).const_mul (1 - κ)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hscale.eventually (eventually_gt_atTop (1 : ℝ))]
    with p _ hcp
  have hlog_cp : Real.logb 2 (c * p) ≠ 0 := (Real.logb_pos one_lt_two hcp).ne'
  rw [fdsacSensingRate_eq_mul_scSensingRate N L p αs hκ.2.ne μ hhs,
    div_mul_div_cancel₀ hlog_cp, mul_div_assoc]

/-- At `κ = 1`, the high-SNR slope of the FDSAC sensing rate equals `0`. -/
theorem tendsto_fdsacSensingRate_div_logb_one {M : ℕ} (N L : ℕ) (αs μ : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    Tendsto (fun p ↦ fdsacSensingRate N L p αs 1 μ hs / Real.logb 2 p) atTop (𝓝 0) := by
  simp [fdsacSensingRate_one_kappa]

/-! ### FDSAC Rate Region Endpoints and High-SNR Slope Comparison -/

/-- The origin `(0, 0)` always lies in the ergodic FDSAC rate region. -/
theorem ergodicFDSACRateRegion_nonempty {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    (0, 0) ∈ ergodicFDSACRateRegion N L p αc αs hs := by
  rw [mem_ergodicFDSACRateRegion_iff]
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp [fdsacSensingRate_one_kappa]
  · have hzero : fdsacErgodicCommRate M p αc 1 0 = 0 := by
      rw [fdsacErgodicCommRate_def]
      simp [fdsacInstCommRate_def]
    simp [hzero]

/-- The C-C endpoint `(0, R_c^c)` lies in the ergodic FDSAC rate region (attained at
`κ = 1, μ = 1`). -/
theorem ergodicFDSACRateRegion_cc_endpoint {M : ℕ} (N L : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (αc αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    (0, ccErgodicCommRate M p αc) ∈ ergodicFDSACRateRegion N L p αc αs hs := by
  rw [mem_ergodicFDSACRateRegion_iff]
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · simp [fdsacSensingRate_one_kappa]
  · rw [fdsacErgodicCommRate_eq_mul_ccErgodicCommRate M p αc zero_lt_one 1]
    have hnn : 0 ≤ ccErgodicCommRate M p αc := by
      rw [ccErgodicCommRate_def]
      refine integral_nonneg fun hc ↦ ?_
      rw [ccInstCommRate_def]
      exact Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg ‖hc‖])
    simp [hnn]

/-- The S-C endpoint `(R_s^s, 0)` lies in the ergodic FDSAC rate region (attained at
`κ = 0, μ = 0`). -/
theorem ergodicFDSACRateRegion_sc_endpoint {M : ℕ} (N L : ℕ) {p αs : ℝ} (hp : 0 ≤ p)
    (hαs : 0 ≤ αs) (αc : ℝ) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    (scSensingRate N L p αs hs, 0) ∈ ergodicFDSACRateRegion N L p αc αs hs := by
  rw [mem_ergodicFDSACRateRegion_iff]
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · rw [fdsacSensingRate_eq_mul_scSensingRate N L p αs zero_ne_one 0 hhs]
    have hnn : 0 ≤ scSensingRate N L p αs hs := by
      rw [scSensingRate_eq N L p αs hhs]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) ?_
      exact Real.logb_nonneg one_lt_two (by
        have : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2 := by positivity
        linarith)
    simp [hnn]
  · simp [fdsacErgodicCommRate_zero_kappa]

/-- Strict interior high-SNR slope superiority of ISAC over FDSAC: for `κ ∈ (0, 1)` and `L > 0`,
ISAC strictly dominates FDSAC in both communication slope (`1 > κ`) and sensing slope
(`L⁻¹ > (1 - κ) / L`). -/
theorem isac_highSNRSlope_gt_fdsac {L : ℕ} (hL : 0 < L) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    κ < 1 ∧ (1 - κ) / (L : ℝ) < (L : ℝ)⁻¹ := by
  refine ⟨hκ.2, ?_⟩
  rw [div_eq_mul_inv]
  have hLinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hL)
  nlinarith [hκ.1]

/-- Closed-interval high-SNR slope comparison between ISAC and FDSAC: for `κ ∈ [0, 1]` and `L > 0`,
ISAC dominates FDSAC weakly in each component and strictly in total normalized degrees of
freedom (`κ + (1 - κ) < 1 + 1`). -/
theorem isac_highSNRSlope_ge_fdsac {L : ℕ} (hL : 0 < L) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) :
    κ ≤ 1 ∧ (1 - κ) / (L : ℝ) ≤ (L : ℝ)⁻¹ ∧ κ + (1 - κ) < 1 + 1 := by
  refine ⟨hκ.2, ?_, by linarith⟩
  rw [div_eq_mul_inv]
  have hLinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hL)
  nlinarith [hκ.1]

/-! ### Rate-Region Inclusion: Explicit Beamforming Policy and Theorem 8 -/

/-- Weighted-AM-GM / Bernoulli inequality for base-2 logarithms: for `κ ∈ (0, 1]` and `y ≥ 0`,
`κ log_2(1 + y / κ) ≤ log_2(1 + y)`. -/
theorem mul_logb_one_add_div_le {κ y : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) (hy : 0 ≤ y) :
    κ * Real.logb 2 (1 + y / κ) ≤ Real.logb 2 (1 + y) := by
  have hκpos : 0 < κ := hκ.1
  have h1yκ : 0 < 1 + y / κ := by positivity
  have h1y : 0 < 1 + y := by linarith
  have hamgm : (1 + y / κ) ^ κ * (1 : ℝ) ^ (1 - κ) ≤ κ * (1 + y / κ) + (1 - κ) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted hκpos.le (sub_nonneg.mpr hκ.2) h1yκ.le zero_le_one
      (by ring)
  have hrpow : (1 + y / κ) ^ κ ≤ 1 + y := by
    have hrhs : κ * (1 + y / κ) + (1 - κ) * 1 = 1 + y := by
      field_simp [hκpos.ne']
      ring
    rw [Real.one_rpow, mul_one, hrhs] at hamgm
    exact hamgm
  have hlog : Real.log ((1 + y / κ) ^ κ) ≤ Real.log (1 + y) :=
    Real.log_le_log (Real.rpow_pos_of_pos h1yκ κ) hrpow
  rw [Real.log_rpow h1yκ] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Real.logb]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hlog hlog2.le

/-- Explicit measurable unit-norm ISAC beamforming policy matching the FDSAC power split `μ`:
a normalized phase-aligned combination of `ccBeamformer hc` (weight `√μ`) and `scBeamformer hs`
(weight `√(1 - μ)`). -/
noncomputable def fdsacMatchedBeamformer {M : ℕ} (N L : ℕ) (p αs μ : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  let v := (Real.sqrt μ : ℂ) • ccBeamformer hc +
    (Real.sqrt (1 - μ) : ℂ) • (phaseAlign N L p αs hc hs • scBeamformer hs)
  (‖v‖⁻¹ : ℝ) • v

lemma fdsacMatchedBeamformer_def {M : ℕ} (N L : ℕ) (p αs μ : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    fdsacMatchedBeamformer N L p αs μ hs hc =
      let v := (Real.sqrt μ : ℂ) • ccBeamformer hc +
        (Real.sqrt (1 - μ) : ℂ) • (phaseAlign N L p αs hc hs • scBeamformer hs)
      (‖v‖⁻¹ : ℝ) • v := by
  rfl

private lemma norm_phaseAlign {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    ‖phaseAlign N L p αs hc hs‖ = 1 := by
  rw [phaseAlign_def]
  have heq : -(Complex.I * (Complex.arg (paretoAlpha12 N L p αs hc hs) : ℂ)) =
      ((-Complex.arg (paretoAlpha12 N L p αs hc hs) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phaseAlign_mul_inner_hc_hs {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hc hs : EuclideanSpace ℂ (Fin M)) :
    phaseAlign N L p αs hc hs * inner ℂ hc hs = (‖inner ℂ hc hs‖ : ℂ) := by
  set c : ℝ := p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs)
  have hc_pos : 0 < c := by
    have hNL : (0 : ℝ) < (N : ℝ) * (L : ℝ) * αs := by positivity
    exact mul_pos hp (Real.sqrt_pos.mpr hNL)
  set z : ℂ := paretoAlpha12 N L p αs hc hs
  have hz_eq : z = (c : ℂ) * inner ℂ hc hs := by
    dsimp only [z, c]
    rw [paretoAlpha12_def, Complex.ofReal_mul]
  have hpol : phaseAlign N L p αs hc hs * z = (‖z‖ : ℂ) := by
    rw [phaseAlign_def]
    conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    calc Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) *
          ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I))
        = (‖z‖ : ℂ) * (Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp (-(Complex.I * (Complex.arg z : ℂ)) +
            (Complex.arg z : ℂ) * Complex.I) := by rw [← Complex.exp_add]
      _ = (‖z‖ : ℂ) := by
            have h0 : -(Complex.I * (Complex.arg z : ℂ)) + (Complex.arg z : ℂ) * Complex.I = 0 := by
              ring
            rw [h0, Complex.exp_zero, mul_one]
  have hnorm_z : ‖z‖ = c * ‖inner ℂ hc hs‖ := by
    rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hmul : (c : ℂ) * (phaseAlign N L p αs hc hs * inner ℂ hc hs) =
      (c : ℂ) * (‖inner ℂ hc hs‖ : ℂ) := by
    calc (c : ℂ) * (phaseAlign N L p αs hc hs * inner ℂ hc hs)
        = phaseAlign N L p αs hc hs * ((c : ℂ) * inner ℂ hc hs) := by ring
      _ = phaseAlign N L p αs hc hs * z := by rw [hz_eq]
      _ = (‖z‖ : ℂ) := hpol
      _ = ((c * ‖inner ℂ hc hs‖ : ℝ) : ℂ) := by rw [hnorm_z]
      _ = (c : ℂ) * (‖inner ℂ hc hs‖ : ℂ) := by push_cast; ring
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne') hmul

private lemma fdsacMatchedBeamformer_algebra {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs μ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    let u1 := ccBeamformer hc
    let u2 := phaseAlign N L p αs hc hs • scBeamformer hs
    let a := Real.sqrt μ
    let b := Real.sqrt (1 - μ)
    let c0 := ‖inner ℂ hc hs‖ / (‖hc‖ * ‖hs‖)
    let v := (a : ℂ) • u1 + (b : ℂ) • u2
    inner ℂ u1 v = ((a + b * c0 : ℝ) : ℂ) ∧
      inner ℂ u2 v = ((a * c0 + b : ℝ) : ℂ) ∧
      ‖v‖ ^ 2 = 1 + 2 * a * b * c0 := by
  intro u1 u2 a b c0 v
  have hhc_pos : 0 < ‖hc‖ := norm_pos_iff.mpr hhc
  have hhs_pos : 0 < ‖hs‖ := norm_pos_iff.mpr hhs
  have hu1_norm : ‖u1‖ = 1 := ccBeamformer_norm_eq_one hhc
  have hu2_norm : ‖u2‖ = 1 := by
    dsimp only [u2]
    rw [norm_smul, norm_phaseAlign, scBeamformer_norm_eq_one hhs, one_mul]
  have hu11 : inner ℂ u1 u1 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu1_norm]; norm_num
  have hu22 : inner ℂ u2 u2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu2_norm]; norm_num
  have hu12 : inner ℂ u1 u2 = (c0 : ℂ) := by
    dsimp only [u1, u2, c0]
    rw [ccBeamformer_def, scBeamformer_def, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [Complex.conj_ofReal]
    have hpa := phaseAlign_mul_inner_hc_hs hN hL hp hαs hc hs
    calc ((‖hc‖⁻¹ : ℝ) : ℂ) * (phaseAlign N L p αs hc hs *
          (((‖hs‖⁻¹ : ℝ) : ℂ) * inner ℂ hc hs))
        = ((‖hc‖⁻¹ * ‖hs‖⁻¹ : ℝ) : ℂ) * (phaseAlign N L p αs hc hs * inner ℂ hc hs) := by
            push_cast; ring
      _ = ((‖hc‖⁻¹ * ‖hs‖⁻¹ : ℝ) : ℂ) * (‖inner ℂ hc hs‖ : ℂ) := by rw [hpa]
      _ = ((‖inner ℂ hc hs‖ / (‖hc‖ * ‖hs‖) : ℝ) : ℂ) := by
            push_cast; field_simp [hhc_pos.ne', hhs_pos.ne']
  have hu21 : inner ℂ u2 u1 = (c0 : ℂ) := by
    rw [← inner_conj_symm, hu12, Complex.conj_ofReal]
  have hiv1 : inner ℂ u1 v = ((a + b * c0 : ℝ) : ℂ) := by
    dsimp only [v]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hu11, hu12]
    push_cast
    ring
  have hiv2 : inner ℂ u2 v = ((a * c0 + b : ℝ) : ℂ) := by
    dsimp only [v]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hu21, hu22]
    push_cast
    ring
  have hvv : inner ℂ v v = ((1 + 2 * a * b * c0 : ℝ) : ℂ) := by
    change inner ℂ ((a : ℂ) • u1 + (b : ℂ) • u2) v = _
    rw [inner_add_left, inner_smul_left, inner_smul_left, hiv1, hiv2]
    simp only [Complex.conj_ofReal]
    have ha2 : a ^ 2 = μ := Real.sq_sqrt hμ.1
    have hb2 : b ^ 2 = 1 - μ := Real.sq_sqrt (sub_nonneg.mpr hμ.2)
    norm_cast
    nlinarith [ha2, hb2]
  have hnorm_sq : ‖v‖ ^ 2 = 1 + 2 * a * b * c0 := by
    rw [inner_self_eq_norm_sq_to_K] at hvv
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hvv)
  exact ⟨hiv1, hiv2, hnorm_sq⟩

/-- The explicit FDSAC-matched beamforming policy has unit norm for nonzero channels `hc, hs`. -/
theorem fdsacMatchedBeamformer_norm_eq_one {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs μ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    ‖fdsacMatchedBeamformer N L p αs μ hs hc‖ = 1 := by
  have halg := fdsacMatchedBeamformer_algebra hN hL hp hαs hμ hhc hhs
  set v := (Real.sqrt μ : ℂ) • ccBeamformer hc +
    (Real.sqrt (1 - μ) : ℂ) • (phaseAlign N L p αs hc hs • scBeamformer hs)
  have hv_sq : 1 ≤ ‖v‖ ^ 2 := by
    have hnn : 0 ≤ 2 * Real.sqrt μ * Real.sqrt (1 - μ) * (‖inner ℂ hc hs‖ / (‖hc‖ * ‖hs‖)) := by
      positivity
    linarith [halg.2.2]
  have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  rw [fdsacMatchedBeamformer_def]
  change ‖(‖v‖⁻¹ : ℝ) • v‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']

/-- The communication channel gain of `fdsacMatchedBeamformer` dominates `μ ‖h_c‖^2`. -/
theorem norm_inner_fdsacMatchedBeamformer_hc_sq_ge {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs μ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    μ * ‖hc‖ ^ 2 ≤ ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hc‖ ^ 2 := by
  have halg := fdsacMatchedBeamformer_algebra hN hL hp hαs hμ hhc hhs
  set a := Real.sqrt μ
  set b := Real.sqrt (1 - μ)
  set c0 := ‖inner ℂ hc hs‖ / (‖hc‖ * ‖hs‖)
  set v := (a : ℂ) • ccBeamformer hc +
    (b : ℂ) • (phaseAlign N L p αs hc hs • scBeamformer hs)
  have hhc_pos : 0 < ‖hc‖ := norm_pos_iff.mpr hhc
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := by
    have hnn : 0 ≤ 2 * a * b * c0 := by positivity
    linarith [halg.2.2]
  have hhc_eq : hc = (‖hc‖ : ℝ) • ccBeamformer hc := by
    rw [ccBeamformer_def, smul_smul, mul_inv_cancel₀ hhc_pos.ne', one_smul]
  have hinner_v : inner ℂ v (ccBeamformer hc) = ((a + b * c0 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, halg.1, Complex.conj_ofReal]
  have hinner_w : inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hc =
      ((‖v‖⁻¹ * ‖hc‖ * (a + b * c0) : ℝ) : ℂ) := by
    rw [fdsacMatchedBeamformer_def]
    change inner ℂ ((‖v‖⁻¹ : ℝ) • v) hc = _
    conv_lhs => rhs; rw [hhc_eq]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, hinner_v]
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  rw [hinner_w, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : (‖v‖⁻¹ * ‖hc‖ * (a + b * c0)) ^ 2 = (a + b * c0) ^ 2 / ‖v‖ ^ 2 * ‖hc‖ ^ 2 := by
    field_simp [hv_sq_pos.ne']
  rw [hsq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖hc‖)
  rw [le_div_iff₀ hv_sq_pos, halg.2.2]
  have ha2 : a ^ 2 = μ := Real.sq_sqrt hμ.1
  have hb2 : b ^ 2 = 1 - μ := Real.sq_sqrt (sub_nonneg.mpr hμ.2)
  have hterm1 : 0 ≤ 2 * a * b * c0 * b ^ 2 := by positivity
  have hterm2 : 0 ≤ (b * c0) ^ 2 := sq_nonneg _
  nlinarith [ha2, hb2, hterm1, hterm2]

/-- The sensing channel gain of `fdsacMatchedBeamformer` dominates `(1 - μ) ‖h_s‖^2`. -/
theorem norm_inner_fdsacMatchedBeamformer_hs_sq_ge {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs μ : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    (1 - μ) * ‖hs‖ ^ 2 ≤ ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hs‖ ^ 2 := by
  have halg := fdsacMatchedBeamformer_algebra hN hL hp hαs hμ hhc hhs
  set a := Real.sqrt μ
  set b := Real.sqrt (1 - μ)
  set c0 := ‖inner ℂ hc hs‖ / (‖hc‖ * ‖hs‖)
  set u2 := phaseAlign N L p αs hc hs • scBeamformer hs
  set v := (a : ℂ) • ccBeamformer hc + (b : ℂ) • u2
  have hhs_pos : 0 < ‖hs‖ := norm_pos_iff.mpr hhs
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := by
    have hnn : 0 ≤ 2 * a * b * c0 := by positivity
    linarith [halg.2.2]
  have hhs_eq : phaseAlign N L p αs hc hs • hs = (‖hs‖ : ℝ) • u2 := by
    dsimp only [u2]
    rw [scBeamformer_def, smul_comm, smul_smul, mul_inv_cancel₀ hhs_pos.ne', one_smul]
  have hinner_v : inner ℂ v u2 = ((a * c0 + b : ℝ) : ℂ) := by
    rw [← inner_conj_symm, halg.2.1, Complex.conj_ofReal]
  have hnorm_inner : ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hs‖ =
      ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) (phaseAlign N L p αs hc hs • hs)‖ := by
    rw [inner_smul_right, norm_mul, norm_phaseAlign, one_mul]
  have hinner_w : inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc)
      (phaseAlign N L p αs hc hs • hs) = ((‖v‖⁻¹ * ‖hs‖ * (a * c0 + b) : ℝ) : ℂ) := by
    rw [fdsacMatchedBeamformer_def]
    change inner ℂ ((‖v‖⁻¹ : ℝ) • v) (phaseAlign N L p αs hc hs • hs) = _
    rw [hhs_eq, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      hinner_v]
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  rw [hnorm_inner, hinner_w, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : (‖v‖⁻¹ * ‖hs‖ * (a * c0 + b)) ^ 2 = (a * c0 + b) ^ 2 / ‖v‖ ^ 2 * ‖hs‖ ^ 2 := by
    field_simp [hv_sq_pos.ne']
  rw [hsq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖hs‖)
  rw [le_div_iff₀ hv_sq_pos, halg.2.2]
  have ha2 : a ^ 2 = μ := Real.sq_sqrt hμ.1
  have hb2 : b ^ 2 = 1 - μ := Real.sq_sqrt (sub_nonneg.mpr hμ.2)
  have hterm1 : 0 ≤ 2 * a * b * c0 * a ^ 2 := by positivity
  have hterm2 : 0 ≤ (a * c0) ^ 2 := sq_nonneg _
  nlinarith [ha2, hb2, hterm1, hterm2]

/-- Pointwise communication-rate domination: the FDSAC instantaneous communication rate never
exceeds the ISAC communication rate achieved by `fdsacMatchedBeamformer`. -/
theorem fdsacInstCommRate_le_commRate_fdsacMatchedBeamformer {M : ℕ} {N L : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) {p αs κ μ : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    (hκ : κ ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    fdsacInstCommRate p κ μ hc ≤
      commRate p hc (fdsacMatchedBeamformer N L p αs μ hs hc) := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    rw [fdsacInstCommRate_def, commRate_def]
    simp only [↓reduceIte]
    exact Real.logb_nonneg one_lt_two (by
      have : 0 ≤ p * ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hc‖ ^ 2 := by positivity
      linarith)
  · have hκpos : 0 < κ := lt_of_le_of_ne hκ.1 (Ne.symm hκ0)
    rw [fdsacInstCommRate_def, commRate_def]
    simp only [hκ0, ↓reduceIte]
    have hdiv : (μ / κ) * p * ‖hc‖ ^ 2 = (μ * p * ‖hc‖ ^ 2) / κ := by ring
    rw [hdiv]
    have hμ0 : 0 ≤ μ := hμ.1
    have h1 := mul_logb_one_add_div_le ⟨hκpos, hκ.2⟩ (by positivity : 0 ≤ μ * p * ‖hc‖ ^ 2)
    have hgain := norm_inner_fdsacMatchedBeamformer_hc_sq_ge hN hL hp hαs hμ hhc hhs
    have h2 : Real.logb 2 (1 + μ * p * ‖hc‖ ^ 2) ≤
        Real.logb 2 (1 + p * ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hc‖ ^ 2) := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      have : μ * p * ‖hc‖ ^ 2 = p * (μ * ‖hc‖ ^ 2) := by ring
      linarith [mul_le_mul_of_nonneg_left hgain hp.le]
    exact h1.trans h2

/-- Pointwise sensing-rate domination: the FDSAC sensing rate never exceeds the ISAC sensing rate
achieved by `fdsacMatchedBeamformer`. -/
theorem fdsacSensingRate_le_sensingRate_fdsacMatchedBeamformer {M : ℕ} {N L : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) {p αs κ μ : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    (hκ : κ ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    fdsacSensingRate N L p αs κ μ hs ≤
      sensingRate N L p αs hs (fdsacMatchedBeamformer N L p αs μ hs hc) := by
  by_cases hκ1 : κ = 1
  · subst hκ1
    rw [fdsacSensingRate_one_kappa, sensingRate_def]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) ?_
    exact Real.logb_nonneg one_lt_two (by
      have : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs *
          ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hs‖ ^ 2 := by positivity
      linarith)
  · have h1κpos : 0 < 1 - κ := sub_pos.mpr (lt_of_le_of_ne hκ.2 hκ1)
    have h1κle : 1 - κ ≤ 1 := by linarith [hκ.1]
    rw [fdsacSensingRate_def, sensingRate_def]
    simp only [hκ1, ↓reduceIte]
    have hdiv : ((1 - μ) / (1 - κ)) * p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2 =
        ((1 - μ) * (p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2)) / (1 - κ) := by ring
    rw [hdiv, div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hy : 0 ≤ (1 - μ) * (p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2) := by
      have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
      positivity
    have h1 := mul_logb_one_add_div_le ⟨h1κpos, h1κle⟩ hy
    have hgain := norm_inner_fdsacMatchedBeamformer_hs_sq_ge hN hL hp hαs hμ hhc hhs
    have hcoeff : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
    have h2 : Real.logb 2 (1 + (1 - μ) * (p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2)) ≤
        Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs *
          ‖inner ℂ (fdsacMatchedBeamformer N L p αs μ hs hc) hs‖ ^ 2) := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      have heq : (1 - μ) * (p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2) =
          (p * (N : ℝ) * (L : ℝ) * αs) * ((1 - μ) * ‖hs‖ ^ 2) := by ring
      linarith [mul_le_mul_of_nonneg_left hgain hcoeff]
    exact h1.trans h2

/-- The explicit FDSAC-matched beamforming policy `hc ↦ fdsacMatchedBeamformer N L p αs μ hs hc`
is measurable. -/
theorem measurable_fdsacMatchedBeamformer {M : ℕ} (N L : ℕ) (p αs μ : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    Measurable (fdsacMatchedBeamformer N L p αs μ hs) := by
  have hcc : Measurable (ccBeamformer : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)) := by
    have : (ccBeamformer : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)) =
        fun hc ↦ (‖hc‖⁻¹ : ℝ) • hc := by
      ext hc; rw [ccBeamformer_def]
    rw [this]
    exact continuous_norm.measurable.inv.smul measurable_id
  have halpha12 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      paretoAlpha12 N L p αs hc hs) := by
    have : (fun hc : EuclideanSpace ℂ (Fin M) ↦ paretoAlpha12 N L p αs hc hs) =
        fun hc ↦ ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs)) : ℂ) * inner ℂ hc hs := by
      ext hc; rw [paretoAlpha12_def]
    rw [this]
    exact measurable_const.mul (continuous_id.inner continuous_const).measurable
  have hphase : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      phaseAlign N L p αs hc hs) := by
    have : (fun hc : EuclideanSpace ℂ (Fin M) ↦ phaseAlign N L p αs hc hs) =
        fun hc ↦ Complex.exp (-(Complex.I *
          (Complex.arg (paretoAlpha12 N L p αs hc hs) : ℂ))) := by
      ext hc; rw [phaseAlign_def]
    rw [this]
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (Complex.measurable_arg.comp halpha12))).neg)
  have hv : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      (Real.sqrt μ : ℂ) • ccBeamformer hc +
        (Real.sqrt (1 - μ) : ℂ) • (phaseAlign N L p αs hc hs • scBeamformer hs)) :=
    (hcc.const_smul (Real.sqrt μ : ℂ)).add
      ((hphase.smul_const (scBeamformer hs)).const_smul (Real.sqrt (1 - μ) : ℂ))
  have hdef : fdsacMatchedBeamformer N L p αs μ hs =
      fun hc ↦
        let v := (Real.sqrt μ : ℂ) • ccBeamformer hc +
          (Real.sqrt (1 - μ) : ℂ) • (phaseAlign N L p αs hc hs • scBeamformer hs)
        (‖v‖⁻¹ : ℝ) • v := by
    ext hc; rw [fdsacMatchedBeamformer_def]
  rw [hdef]
  exact ((continuous_norm.measurable.comp hv).inv).smul hv

/-- Instantaneous rate-region inclusion: for every nonzero channel realization `(hc, hs)`,
the instantaneous FDSAC rate region is entirely contained in the instantaneous ISAC rate region. -/
theorem instFDSACRateRegion_subset_instISACRateRegion {M : ℕ} {N L : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) (hhs : hs ≠ 0) :
    instFDSACRateRegion N L p αs hc hs ⊆ instISACRateRegion N L p αs hc hs := by
  intro q hq
  rw [mem_instFDSACRateRegion_iff] at hq
  rcases hq with ⟨κ, hκ, μ, hμ, hq1, hq2⟩
  rw [mem_instISACRateRegion_iff]
  refine ⟨fdsacMatchedBeamformer N L p αs μ hs hc,
    fdsacMatchedBeamformer_norm_eq_one hN hL hp hαs hμ hhc hhs, ?_, ?_⟩
  · exact ⟨hq1.1, hq1.2.trans
      (fdsacSensingRate_le_sensingRate_fdsacMatchedBeamformer hN hL hp hαs hκ hμ hhc hhs)⟩
  · exact ⟨hq2.1, hq2.2.trans
      (fdsacInstCommRate_le_commRate_fdsacMatchedBeamformer hN hL hp hαs hκ hμ hhc hhs)⟩

/-- Ergodic achievable rate-region inclusion: the ergodic FDSAC rate region `C_f` is entirely
contained in the ergodic achievable ISAC rate region over measurable unit-norm beamforming
policies (Theorem 8 / Remark 13). -/
theorem ergodicFDSACRateRegion_subset_ergodicISACAchievableRateRegion {M : ℕ} (hM : 0 < M)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {p αc αs : ℝ} (hp : 0 < p) (hαc : 0 < αc)
    (hαs : 0 < αs) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    ergodicFDSACRateRegion N L p αc αs hs ⊆
      ergodicISACAchievableRateRegion N L p αc αs hs := by
  intro q hq
  rw [mem_ergodicFDSACRateRegion_iff] at hq
  rcases hq with ⟨κ, hκ, μ, hμ, hq1, hq2⟩
  rw [mem_ergodicISACAchievableRateRegion_iff]
  set w : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) :=
    fdsacMatchedBeamformer N L p αs μ hs
  have hw_meas : Measurable w := measurable_fdsacMatchedBeamformer N L p αs μ hs
  have hw_norm : ∀ hc, hc ≠ 0 → ‖w hc‖ = 1 :=
    fun hc hhc ↦ fdsacMatchedBeamformer_norm_eq_one hN hL hp hαs hμ hhc hhs
  have hae : ∀ᵐ hc ∂(rayleighChannelMeasure M αc), hc ≠ 0 :=
    ae_ne_zero_rayleighChannel hM hαc
  have hmeas_sr : Measurable (fun hc ↦ sensingRate N L p αs hs (w hc)) := by
    have : (fun hc ↦ sensingRate N L p αs hs (w hc)) =
        fun hc ↦ ((L : ℝ)⁻¹) *
          Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ (w hc) hs‖ ^ 2) := by
      ext hc; rw [sensingRate_def]
    rw [this]
    have hinner : Measurable (fun hc ↦ inner ℂ (w hc) hs) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp hw_meas
    have hlog : Measurable (fun x : ℝ ↦ Real.logb 2 x) :=
      Real.measurable_log.div_const (Real.log 2)
    exact measurable_const.mul
      (hlog.comp (measurable_const.add
        (measurable_const.mul ((continuous_norm.pow 2).measurable.comp hinner))))
  have hmeas_cr : Measurable (fun hc ↦ commRate p hc (w hc)) := by
    have : (fun hc ↦ commRate p hc (w hc)) =
        fun hc ↦ Real.logb 2 (1 + p * ‖inner ℂ (w hc) hc‖ ^ 2) := by
      ext hc; rw [commRate_def]
    rw [this]
    have hinner : Measurable (fun hc ↦ inner ℂ (w hc) hc) :=
      continuous_inner.measurable.comp (hw_meas.prodMk measurable_id)
    have hlog : Measurable (fun x : ℝ ↦ Real.logb 2 x) :=
      Real.measurable_log.div_const (Real.log 2)
    exact hlog.comp (measurable_const.add
      (measurable_const.mul ((continuous_norm.pow 2).measurable.comp hinner)))
  have hint_sr : Integrable (fun hc ↦ sensingRate N L p αs hs (w hc))
      (rayleighChannelMeasure M αc) := by
    refine (integrable_const (scSensingRate N L p αs hs)).mono' hmeas_sr.aestronglyMeasurable ?_
    filter_upwards [hae] with hc hhc
    have hnn : 0 ≤ sensingRate N L p αs hs (w hc) := by
      rw [sensingRate_def]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) ?_
      exact Real.logb_nonneg one_lt_two (by
        have : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ (w hc) hs‖ ^ 2 := by positivity
        linarith)
    rw [Real.norm_of_nonneg hnn]
    exact sensingRate_le_scSensingRate N L hp.le hαs.le hhs (hw_norm hc hhc)
  have hint_cr : Integrable (fun hc ↦ commRate p hc (w hc))
      (rayleighChannelMeasure M αc) := by
    refine (integrable_ccInstCommRate hM hαc hp.le).mono' hmeas_cr.aestronglyMeasurable ?_
    filter_upwards [hae] with hc hhc
    have hnn : 0 ≤ commRate p hc (w hc) := by
      rw [commRate_def]
      exact Real.logb_nonneg one_lt_two (by
        have : 0 ≤ p * ‖inner ℂ (w hc) hc‖ ^ 2 := by positivity
        linarith)
    rw [Real.norm_of_nonneg hnn]
    exact commRate_le_ccInstCommRate hp.le hc (hw_norm hc hhc)
  have hsr_le : fdsacSensingRate N L p αs κ μ hs ≤
      ∫ hc, sensingRate N L p αs hs (w hc) ∂(rayleighChannelMeasure M αc) := by
    have hconst : fdsacSensingRate N L p αs κ μ hs =
        ∫ _hc, fdsacSensingRate N L p αs κ μ hs ∂(rayleighChannelMeasure M αc) := by
      simp
    rw [hconst]
    refine integral_mono_ae (integrable_const _) hint_sr ?_
    filter_upwards [hae] with hc hhc
    exact fdsacSensingRate_le_sensingRate_fdsacMatchedBeamformer hN hL hp hαs hκ hμ hhc hhs
  have hcr_le : fdsacErgodicCommRate M p αc κ μ ≤
      ∫ hc, commRate p hc (w hc) ∂(rayleighChannelMeasure M αc) := by
    rw [fdsacErgodicCommRate_def]
    refine integral_mono_ae (integrable_fdsacInstCommRate hM hαc hp.le hκ hμ) hint_cr ?_
    filter_upwards [hae] with hc hhc
    exact fdsacInstCommRate_le_commRate_fdsacMatchedBeamformer hN hL hp hαs hκ hμ hhc hhs
  exact ⟨w, hw_meas, hw_norm, ⟨hq1.1, hq1.2.trans hsr_le⟩, ⟨hq2.1, hq2.2.trans hcr_le⟩⟩

end

end Papers.arxiv_2307_15023
