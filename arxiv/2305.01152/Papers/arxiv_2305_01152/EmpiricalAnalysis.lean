module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaedon Park, Hong-Bae Jeon, Jungho Cho,
   Chan-Byoung Chae, "Measurement-based Close-in Path Loss Modeling with Diffraction for Rural
   Long-distance Communications", arXiv:2305.01152 (v1), https://arxiv.org/abs/2305.01152.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01152.Defs
public import Papers.arxiv_2305_01152.LeastSquaresRegression
public import Papers.arxiv_2305_01152.PathLossModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rural Measurement System and Empirical Close-In Path Loss Analysis

Formalization of Sections IV–V, Tables I–II, and Figures 1–5 of `arXiv:2305.01152v1` for the rural
macrocell (RMa) channel sounding link budget and system parameters, receiver campaign position
counts, fitted close-in (CI) path loss equations with and without diffraction at $1.4\text{ GHz}$
and $2.25\text{ GHz}$, $28\text{ GHz}$ and $73\text{ GHz}$ reference models, shadow-fading
standard deviation (STD) and Gaussian variance reductions, path loss exponent (PLE) convergence
toward free space ($2.00$) and cross-frequency invariance bounds, and intended-domain multi-distance
regression witnesses, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01152».rural_maxMeasurablePathLoss`,
  `Papers.«arxiv-2305.01152».rural_rxAfterLnaDbm_ge_iff`,
  `Papers.«arxiv-2305.01152».rural_effectiveRx_above_noise`,
  `Papers.«arxiv-2305.01152».rural_receivedPower_dynamicSpan`,
  `Papers.«arxiv-2305.01152».rural_los_12500m_within_budget`,
  `Papers.«arxiv-2305.01152».rural_nlos_12500m_within_budget`,
  `Papers.«arxiv-2305.01152».rural_measuredRx_within_budget`,
  `Papers.«arxiv-2305.01152».table1_measurement_system_params`: channel sounding hardware link
  budget ($176\text{ dB}$ maximum measurable path loss), $10\text{ dB}$ effective reception margin
  above the $-110\text{ dBm}$ noise floor, $70\text{ dB}$ received power dynamic span
  ($-130\text{ dBm}$ to $-60\text{ dBm}$), complete measurement system parameters ($1400\text{ MHz}$
  and $2250\text{ MHz}$ center frequencies, $36\text{ dBm}$ TX power, $1\text{ kHz}$ SA bandwidth,
  $40\text{ dB}$ LNA gain, $15\text{ m}$ TX and $2\text{ m}$ RX heights), and 2D/3D slant-range
  link-budget compliance up to $12.5\text{ km}$.
- `Papers.«arxiv-2305.01152».campaign_1400MHz_positions`,
  `Papers.«arxiv-2305.01152».campaign_2250MHz_positions`,
  `Papers.«arxiv-2305.01152».campaign_total_positions`,
  `Papers.«arxiv-2305.01152».campaign_73GHz_reference_positions`: LOS and NLOS receiver measurement
  position counts ($3,858$ at $1.4\text{ GHz}$, $4,957$ at $2.25\text{ GHz}$, $8,815$ rural total,
  and $31$ reference positions at $73\text{ GHz}$).
- `Papers.«arxiv-2305.01152».eq1400_los_formula`,
  `Papers.«arxiv-2305.01152».eq1400_nlos_formula`,
  `Papers.«arxiv-2305.01152».eq1400_nlos_ske_unit_formula`,
  `Papers.«arxiv-2305.01152».eq1400_nlos_db_unit_formula`,
  `Papers.«arxiv-2305.01152».eq1400_nlos_ske_reg_formula`,
  `Papers.«arxiv-2305.01152».eq1400_nlos_db_reg_formula`,
  `Papers.«arxiv-2305.01152».table2_2250_los_formula`,
  `Papers.«arxiv-2305.01152».table2_2250_nlos_formula`,
  `Papers.«arxiv-2305.01152».eq2250_nlos_ske_unit_formula`,
  `Papers.«arxiv-2305.01152».eq2250_nlos_db_unit_formula`,
  `Papers.«arxiv-2305.01152».eq2250_nlos_ske_reg_formula`,
  `Papers.«arxiv-2305.01152».eq2250_nlos_db_reg_formula`,
  `Papers.«arxiv-2305.01152».table2_mmwave_reference_models`,
  `Papers.«arxiv-2305.01152».table2_1400_gaussian_laws`,
  `Papers.«arxiv-2305.01152».table2_2250_gaussian_laws`: explicit empirical CI path loss
  formulas and Gaussian shadow-fading means and STDs at $1.4\text{ GHz}$, $2.25\text{ GHz}$,
  $28\text{ GHz}$, and $73\text{ GHz}$.
- `Papers.«arxiv-2305.01152».std_reduction_1400_nlos`,
  `Papers.«arxiv-2305.01152».gaussian_variance_reduction_1400_nlos`,
  `Papers.«arxiv-2305.01152».std_reduction_2250_nlos`,
  `Papers.«arxiv-2305.01152».gaussian_variance_reduction_2250_nlos`,
  `Papers.«arxiv-2305.01152».std_reduction_vs_mmwave_refs`,
  `Papers.«arxiv-2305.01152».los_vs_nlos_1400_2250`: shadow-fading STD and Gaussian law
  variance orderings and reductions across $1.4\text{ GHz}$, $2.25\text{ GHz}$, $28\text{ GHz}$,
  and $73\text{ GHz}$, plus LOS vs. NLOS path loss, STD, and variance comparisons.
- `Papers.«arxiv-2305.01152».ple_closer_to_freeSpace_1400`,
  `Papers.«arxiv-2305.01152».ple_closer_to_freeSpace_2250`,
  `Papers.«arxiv-2305.01152».los_ple_frequency_invariance`,
  `Papers.«arxiv-2305.01152».nlos_diffraction_ple_diff_bound`,
  `Papers.«arxiv-2305.01152».nlos_ple_cross_frequency_bound`: convergence of NLOS path loss
  toward free space ($2.00$) under diffraction and cross-frequency excess path loss and PLE
  invariance bounds.
- `Papers.«arxiv-2305.01152».rural_campaign_intended_domain_witness`,
  `Papers.«arxiv-2305.01152».rural_campaign_noisy_residual_witness`: concrete `Fin 4` rural
  campaign witnesses verifying full-rank Gram determinant, exact parameter recovery, residual MSE
  and `ProbabilityTheory.sampleStdDev` bounds, unique global minimality, strict MSE and PLE
  improvement over zero-diffraction OLS, link budget compliance, and Gaussian shadow-fading
  variance.

## Source correspondence

From `Chae_WCL1.tex` (`arXiv:2305.01152v1`, Sections IV and V,
Tables I–II, Figs. 1–5):

- Fig. 1 (`\label{MeasureSys}`), Table I (`\label{tb11}`), Section IV.A:
  `rural_maxMeasurablePathLoss`, `rural_rxAfterLnaDbm_ge_iff`, `rural_effectiveRx_above_noise`,
  `rural_receivedPower_dynamicSpan`, `rural_los_12500m_within_budget`,
  `rural_nlos_12500m_within_budget`, `rural_measuredRx_within_budget`,
  `table1_measurement_system_params`.
- Fig. 2 (`\label{IksanMeasureMap}`): `table1_measurement_system_params`,
  `campaign_1400MHz_positions`, `campaign_2250MHz_positions`, `campaign_total_positions`,
  `rural_nlos_12500m_within_budget`, `rural_measuredRx_within_budget`.
- Fig. 3 (`\label{figpathlossCI1400IksanSpr}`), Equations (7)–(12)
  (`\label{eq:eq_1400CIpathlossOutLOS}`, `\label{eq:eq_1400CIpathlossOutNLOS}`,
  `\label{eq:eq_1400CIpathlossOutsKEDiffull}`, `\label{eq:eq_1400CIpathlossOutDBDiffull}`,
  `\label{eq:eq_1400CIpathlossOutsKEDiff}`, `\label{eq:eq_1400CIpathlossOutDBDiff}`):
  `eq1400_los_formula`, `eq1400_nlos_formula`, `eq1400_nlos_ske_unit_formula`,
  `eq1400_nlos_db_unit_formula`, `eq1400_nlos_ske_reg_formula`, `eq1400_nlos_db_reg_formula`,
  `table2_1400_gaussian_laws`.
- Fig. 4 (`\label{figpathlossCI2250IksanSpr}`), Equations (13)–(16)
  (`\label{eq:eq_2250CIpathlossOutsKEDiffull}`, `\label{eq:eq_2250CIpathlossOutDBDiffull}`,
  `\label{eq:eq_2250CIpathlossOutsKEDiff}`, `\label{eq:eq_2250CIpathlossOutDBDiff}`):
  `table2_2250_los_formula`, `table2_2250_nlos_formula`, `eq2250_nlos_ske_unit_formula`,
  `eq2250_nlos_db_unit_formula`, `eq2250_nlos_ske_reg_formula`, `eq2250_nlos_db_reg_formula`,
  `table2_2250_gaussian_laws`.
- Table II (`\label{CIcompareIksan14002250Spring}`, all 16 rows):
  `campaign_73GHz_reference_positions`, `table2_mmwave_reference_models`,
  `table2_1400_gaussian_laws`, `table2_2250_gaussian_laws`, `std_reduction_1400_nlos`,
  `gaussian_variance_reduction_1400_nlos`, `std_reduction_2250_nlos`,
  `gaussian_variance_reduction_2250_nlos`, `std_reduction_vs_mmwave_refs`,
  `los_vs_nlos_1400_2250`, `ple_closer_to_freeSpace_1400`, `ple_closer_to_freeSpace_2250`.
- Fig. 5 (`\label{cidiff}`): `los_ple_frequency_invariance`, `nlos_diffraction_ple_diff_bound`,
  `nlos_ple_cross_frequency_bound`.
- Regression campaign witnesses: `rural_campaign_intended_domain_witness`,
  `rural_campaign_noisy_residual_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01152

open PaperLib
open scoped Matrix

/-! ### Channel Sounding Link Budget, System Parameters, and Dynamic Range -/

/-- With a $36\text{ dBm}$ CW transmitter, $40\text{ dB}$ LNA gain, and $-100\text{ dBm}$
effective reception level, the maximum measurable path loss budget is $176\text{ dB}$. -/
theorem rural_maxMeasurablePathLoss :
    maxMeasurablePathLossDb 36 40 (-100) = 176 := by
  change RadioPropagation.maxMeasurablePathLossDB 36 40 (-100) = 176
  rw [RadioPropagation.maxMeasurablePathLossDB_apply]
  norm_num

/-- For the rural channel sounding configuration ($36\text{ dBm}$ TX power and $40\text{ dB}$ LNA
gain), the post-LNA received power meets the $-100\text{ dBm}$ effective reception threshold if and
only if the path loss is at most $176\text{ dB}$. -/
theorem rural_rxAfterLnaDbm_ge_iff (pl : ℝ) :
    -100 ≤ rxAfterLnaDbm 36 40 pl ↔ pl ≤ 176 := by
  rw [RadioPropagation.rxAfterLnaDBm_le_iff]
  change pl ≤ maxMeasurablePathLossDb 36 40 (-100) ↔ pl ≤ 176
  rw [rural_maxMeasurablePathLoss]

/-- The $-100\text{ dBm}$ effective reception threshold sits $10\text{ dB}$ ($10\times$ in linear
watts) above the $-110\text{ dBm}$ spectrum analyzer noise floor. -/
theorem rural_effectiveRx_above_noise :
    (-100 : ℝ) - (-110) = 10 ∧
      RadioPropagation.dBmToWatts (-100) / RadioPropagation.dBmToWatts (-110) = 10 := by
  refine ⟨by norm_num, ?_⟩
  rw [RadioPropagation.dBmToWatts_eq_fromDecibel_sub,
    RadioPropagation.dBmToWatts_eq_fromDecibel_sub, ← RadioPropagation.fromDecibel_sub]
  have h10 : (-100 : ℝ) - 30 - (-110 - 30) = 10 := by norm_num
  rw [h10, RadioPropagation.fromDecibel_ten]

/-- The measured received power range from $-130\text{ dBm}$ to $-60\text{ dBm}$ spans
$70\text{ dB}$, corresponding to a $10^7$ linear power ratio. -/
theorem rural_receivedPower_dynamicSpan :
    (-60 : ℝ) - (-130) = 70 ∧
      RadioPropagation.dBmToWatts (-60) / RadioPropagation.dBmToWatts (-130) = 10 ^ 7 := by
  refine ⟨by norm_num, ?_⟩
  rw [RadioPropagation.dBmToWatts_eq_fromDecibel_sub,
    RadioPropagation.dBmToWatts_eq_fromDecibel_sub, ← RadioPropagation.fromDecibel_sub]
  have h70 : (-60 : ℝ) - 30 - (-130 - 30) = 70 := by norm_num
  rw [h70, RadioPropagation.fromDecibel_def]
  have h7 : (70 : ℝ) / 10 = (7 : ℕ) := by norm_num
  rw [h7, Real.rpow_natCast]

private lemma logb_ten_lt_half {x : ℝ} (hx : 0 < x) (hx2 : x ^ 2 < 10) :
    Real.logb 10 x < 1 / 2 := by
  have h : 2 * Real.logb 10 x < 1 := by
    calc 2 * Real.logb 10 x
        = Real.logb 10 (x ^ (2 : ℕ)) := by rw [Real.logb_pow]; ring
      _ < Real.logb 10 10 := Real.logb_lt_logb (by norm_num) (pow_pos hx 2) hx2
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  linarith

private lemma logb_ten_lt_five {x : ℝ} (hx : 0 < x) (hx5 : x < 10 ^ 5) :
    Real.logb 10 x < 5 := by
  calc Real.logb 10 x
      < Real.logb 10 ((10 : ℝ) ^ (5 : ℕ)) := Real.logb_lt_logb (by norm_num) hx hx5
    _ = 5 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num

/-- At the maximum campaign distance $d = 12,500\text{ m}$ ($12.5\text{ km}$), the zero-fading
rural LOS close-in path loss at both $1.4\text{ GHz}$ and $2.25\text{ GHz}$ lies strictly within
the $176\text{ dB}$ measurable link budget. -/
theorem rural_los_12500m_within_budget :
    ciPathLoss 1.4 12500 2.16 0 < 176 ∧ ciPathLoss 2.25 12500 2.16 0 < 176 := by
  have h14 : Real.logb 10 1.4 < 1 / 2 := logb_ten_lt_half (by norm_num) (by norm_num)
  have h225 : Real.logb 10 2.25 < 1 / 2 := logb_ten_lt_half (by norm_num) (by norm_num)
  have h12500 : Real.logb 10 12500 < 5 := logb_ten_lt_five (by norm_num) (by norm_num)
  simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def, add_zero]
  constructor <;> linarith

/-- At the maximum campaign distance $d = 12,500\text{ m}$ ($12.5\text{ km}$), the zero-fading
rural NLOS close-in path loss at both $1.4\text{ GHz}$ ($\mathrm{PLE} = 2.56$) and
$2.25\text{ GHz}$ ($\mathrm{PLE} = 2.67$) lies strictly within the $176\text{ dB}$ measurable
link budget. -/
theorem rural_nlos_12500m_within_budget :
    ciPathLoss 1.4 12500 2.56 0 < 176 ∧ ciPathLoss 2.25 12500 2.67 0 < 176 := by
  have h14 : Real.logb 10 1.4 < 1 / 2 := logb_ten_lt_half (by norm_num) (by norm_num)
  have h225 : Real.logb 10 2.25 < 1 / 2 := logb_ten_lt_half (by norm_num) (by norm_num)
  have h12500 : Real.logb 10 12500 < 5 := logb_ten_lt_five (by norm_num) (by norm_num)
  simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def, add_zero]
  constructor <;> linarith

/-- Across the measured received power range $[-130, -60]\text{ dBm}$ with $36\text{ dBm}$
transmit power and $40\text{ dB}$ LNA gain, the implied path loss lies in $[96, 166]\text{ dB}$
and the post-LNA received power stays above both the $-100\text{ dBm}$ effective reception
threshold and the $-110\text{ dBm}$ noise floor. -/
theorem rural_measuredRx_within_budget {rx : ℝ} (hlo : -130 ≤ rx) (hhi : rx ≤ -60) :
    96 ≤ 36 - rx ∧ 36 - rx ≤ 166 ∧
      -100 ≤ rxAfterLnaDbm 36 40 (36 - rx) ∧ -110 < rxAfterLnaDbm 36 40 (36 - rx) := by
  have hpl_lo : 96 ≤ 36 - rx := by linarith
  have hpl_hi : 36 - rx ≤ 166 := by linarith
  refine ⟨hpl_lo, hpl_hi, (rural_rxAfterLnaDbm_ge_iff (36 - rx)).mpr (by linarith), ?_⟩
  rw [RadioPropagation.rxAfterLnaDBm_lt_iff, RadioPropagation.maxMeasurablePathLossDB_apply]
  linarith

/-- Measurement system and rural campaign geometry verification: MHz-to-GHz reference intercepts
at $1400\text{ MHz}$ and $2250\text{ MHz}$, $30\text{ dB}\cdot\text{Hz}$ spectrum-analyzer
bandwidth ($1\text{ kHz}$), $10^4\times$ linear LNA gain ($40\text{ dB}$), exact reception
threshold attainment for the $36\text{ dBm}$ CW transmitter and $-100\text{ dBm}$ effective
reception level above the $-110\text{ dBm}$ noise floor, $15\text{ m}$ TX and $2\text{ m}$ RX
antenna heights with 3D slant-range LOS and NLOS link-budget compliance at $12.5\text{ km}$, and
reception compliance across $[-130, -60]\text{ dBm}$. -/
theorem table1_measurement_system_params :
    let f₁MHz : ℝ := 1400
    let f₂MHz : ℝ := 2250
    let txDbm : ℝ := 36
    let saBwHz : ℝ := 1000
    let lnaDb : ℝ := 40
    let noiseDbm : ℝ := -110
    let effRxDbm : ℝ := -100
    let hTx : ℝ := 15
    let hRx : ℝ := 2
    let dMax : ℝ := 12500
    let dSlant : ℝ := √(dMax ^ 2 + (hTx - hRx) ^ 2)
    ciBaseIntercept (f₁MHz / 1000) =
        ciBaselineConst - 60 + RadioPropagation.amplitudeToDecibel f₁MHz ∧
      ciBaseIntercept (f₂MHz / 1000) =
        ciBaselineConst - 60 + RadioPropagation.amplitudeToDecibel f₂MHz ∧
      RadioPropagation.toDecibel saBwHz = 30 ∧
      RadioPropagation.fromDecibel lnaDb = 10 ^ 4 ∧
      rxAfterLnaDbm txDbm lnaDb (maxMeasurablePathLossDb txDbm lnaDb effRxDbm) = effRxDbm ∧
      noiseDbm < effRxDbm ∧
      hRx < hTx ∧
      dMax < dSlant ∧
      dSlant < 12501 ∧
      ciPathLoss (f₁MHz / 1000) dSlant 2.16 0 <
        maxMeasurablePathLossDb txDbm lnaDb effRxDbm ∧
      ciPathLoss (f₂MHz / 1000) dSlant 2.16 0 <
        maxMeasurablePathLossDb txDbm lnaDb effRxDbm ∧
      ciPathLoss (f₁MHz / 1000) dSlant 2.56 0 <
        maxMeasurablePathLossDb txDbm lnaDb effRxDbm ∧
      ciPathLoss (f₂MHz / 1000) dSlant 2.67 0 <
        maxMeasurablePathLossDb txDbm lnaDb effRxDbm ∧
      (∀ rx ∈ Set.Icc (-130 : ℝ) (-60),
        effRxDbm ≤ rxAfterLnaDbm txDbm lnaDb (txDbm - rx) ∧
          noiseDbm < rxAfterLnaDbm txDbm lnaDb (txDbm - rx)) := by
  intro f₁MHz f₂MHz txDbm saBwHz lnaDb noiseDbm effRxDbm hTx hRx dMax dSlant
  have hbw : RadioPropagation.toDecibel saBwHz = 30 := by
    have hpow : saBwHz = (10 : ℝ) ^ (3 : ℕ) := by norm_num [saBwHz]
    rw [hpow, RadioPropagation.toDecibel_pow (by norm_num), RadioPropagation.toDecibel_ten]
    norm_num
  have hlna : RadioPropagation.fromDecibel lnaDb = 10 ^ 4 := by
    rw [RadioPropagation.fromDecibel_def]
    have h4 : lnaDb / 10 = (4 : ℕ) := by norm_num [lnaDb]
    rw [h4, Real.rpow_natCast]
  have hdSlant_gt : dMax < dSlant := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num [dMax] : (0 : ℝ) ≤ dMax)]
    dsimp [dSlant]
    exact Real.sqrt_lt_sqrt (by norm_num [dMax]) (by norm_num [dMax, hTx, hRx])
  have hdSlant_lt : dSlant < 12501 := by
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12501)]
    dsimp [dSlant]
    exact Real.sqrt_lt_sqrt (by norm_num [dMax, hTx, hRx]) (by norm_num [dMax, hTx, hRx])
  have hdSlant_pos : 0 < dSlant := by linarith [show (0 : ℝ) < dMax by norm_num [dMax]]
  have h14 : Real.logb 10 (f₁MHz / 1000) < 1 / 2 :=
    logb_ten_lt_half (by norm_num [f₁MHz]) (by norm_num [f₁MHz])
  have h225 : Real.logb 10 (f₂MHz / 1000) < 1 / 2 :=
    logb_ten_lt_half (by norm_num [f₂MHz]) (by norm_num [f₂MHz])
  have h12501 : Real.logb 10 12501 < 5 := logb_ten_lt_five (by norm_num) (by norm_num)
  have hmax : maxMeasurablePathLossDb txDbm lnaDb effRxDbm = 176 := rural_maxMeasurablePathLoss
  refine ⟨RadioPropagation.ciBaseInterceptDB_mhz (by norm_num [f₁MHz]),
    RadioPropagation.ciBaseInterceptDB_mhz (by norm_num [f₂MHz]),
    hbw, hlna,
    RadioPropagation.rxAfterLnaDBm_at_maxMeasurablePathLossDB txDbm lnaDb effRxDbm,
    by norm_num [noiseDbm, effRxDbm], by norm_num [hRx, hTx], hdSlant_gt, hdSlant_lt,
    ?_, ?_, ?_, ?_, fun rx hrx ↦ ?_⟩
  · have hm := ciPathLoss_strictMono_dist (fc := f₁MHz / 1000) (nCI := 2.16) (χ := 0)
      (by norm_num) hdSlant_pos hdSlant_lt
    rw [hmax]
    simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def, add_zero] at hm ⊢
    linarith
  · have hm := ciPathLoss_strictMono_dist (fc := f₂MHz / 1000) (nCI := 2.16) (χ := 0)
      (by norm_num) hdSlant_pos hdSlant_lt
    rw [hmax]
    simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def, add_zero] at hm ⊢
    linarith
  · have hm := ciPathLoss_strictMono_dist (fc := f₁MHz / 1000) (nCI := 2.56) (χ := 0)
      (by norm_num) hdSlant_pos hdSlant_lt
    rw [hmax]
    simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def, add_zero] at hm ⊢
    linarith
  · have hm := ciPathLoss_strictMono_dist (fc := f₂MHz / 1000) (nCI := 2.67) (χ := 0)
      (by norm_num) hdSlant_pos hdSlant_lt
    rw [hmax]
    simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def, add_zero] at hm ⊢
    linarith
  · have hrx' := rural_measuredRx_within_budget hrx.1 hrx.2
    exact ⟨hrx'.2.2.1, hrx'.2.2.2⟩

/-! ### Rural Campaign and Reference Position Counts -/

/-- At $1400\text{ MHz}$, the measurement campaign comprises $1,262$ LOS and $2,596$ NLOS
receiver positions, totaling $3,858$ positions. -/
theorem campaign_1400MHz_positions :
    (1262 : ℕ) + 2596 = 3858 ∧ Fintype.card (Fin 1262 ⊕ Fin 2596) = 3858 := by
  simp

/-- At $2250\text{ MHz}$, the measurement campaign comprises $1,427$ LOS and $3,530$ NLOS
receiver positions, totaling $4,957$ positions. -/
theorem campaign_2250MHz_positions :
    (1427 : ℕ) + 3530 = 4957 ∧ Fintype.card (Fin 1427 ⊕ Fin 3530) = 4957 := by
  simp

/-- Across both carrier frequencies ($1400\text{ MHz}$ and $2250\text{ MHz}$), the rural campaign
comprises $8,815$ total receiver positions ($2,689$ LOS and $6,126$ NLOS). -/
theorem campaign_total_positions :
    (3858 : ℕ) + 4957 = 8815 ∧ (1262 : ℕ) + 1427 = 2689 ∧ (2596 : ℕ) + 3530 = 6126 ∧
      Fintype.card ((Fin 1262 ⊕ Fin 2596) ⊕ (Fin 1427 ⊕ Fin 3530)) = 8815 := by
  simp

/-- In the $73\text{ GHz}$ rural reference campaign, $14$ LOS and $17$ NLOS positions total
$31$ reference positions. -/
theorem campaign_73GHz_reference_positions :
    (14 : ℕ) + 17 = 31 ∧ Fintype.card (Fin 14 ⊕ Fin 17) = 31 := by
  simp

/-! ### Explicit Empirical CI Path Loss Formulas and Gaussian Shadow-Fading Laws -/

/-- Explicit fitted $1.4\text{ GHz}$ rural LOS close-in path loss formula ($\mathrm{PLE} = 2.16$).
-/
theorem eq1400_los_formula (fc d χ : ℝ) :
    ciPathLoss fc d 2.16 χ = 32.4 + 20 * Real.logb 10 fc + 21.6 * Real.logb 10 d + χ := by
  simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $1.4\text{ GHz}$ rural NLOS close-in path loss formula without diffraction
($\mathrm{PLE} = 2.56$). -/
theorem eq1400_nlos_formula (fc d χ : ℝ) :
    ciPathLoss fc d 2.56 χ = 32.4 + 20 * Real.logb 10 fc + 25.6 * Real.logb 10 d + χ := by
  simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $1.4\text{ GHz}$ rural NLOS close-in path loss formula with unit-weight
single knife-edge diffraction ($\mathrm{PLE} = 2.24$, $\alpha = 1.00$). -/
theorem eq1400_nlos_ske_unit_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.24 1.00 φ χ =
      32.4 + 20 * Real.logb 10 fc + 22.4 * Real.logb 10 d + 1.00 * φ + χ := by
  have h1 : (1.00 : ℝ) = 1 := by norm_num
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def, h1]
  ring

/-- Explicit fitted $1.4\text{ GHz}$ rural NLOS close-in path loss formula with unit-weight
delta-Bullington diffraction ($\mathrm{PLE} = 2.08$, $\alpha = 1.00$). -/
theorem eq1400_nlos_db_unit_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.08 1.00 φ χ =
      32.4 + 20 * Real.logb 10 fc + 20.8 * Real.logb 10 d + 1.00 * φ + χ := by
  have h1 : (1.00 : ℝ) = 1 := by norm_num
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def, h1]
  ring

/-- Explicit fitted $1.4\text{ GHz}$ rural NLOS close-in path loss formula with regressed
single knife-edge diffraction ($\mathrm{PLE} = 2.28$, $\alpha = 0.87$). -/
theorem eq1400_nlos_ske_reg_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.28 0.87 φ χ =
      32.4 + 20 * Real.logb 10 fc + 22.8 * Real.logb 10 d + 0.87 * φ + χ := by
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $1.4\text{ GHz}$ rural NLOS close-in path loss formula with regressed
delta-Bullington diffraction ($\mathrm{PLE} = 2.22$, $\alpha = 0.71$). -/
theorem eq1400_nlos_db_reg_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.22 0.71 φ χ =
      32.4 + 20 * Real.logb 10 fc + 22.2 * Real.logb 10 d + 0.71 * φ + χ := by
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $2.25\text{ GHz}$ rural LOS close-in path loss formula ($\mathrm{PLE} = 2.16$).
-/
theorem table2_2250_los_formula (fc d χ : ℝ) :
    ciPathLoss fc d 2.16 χ = 32.4 + 20 * Real.logb 10 fc + 21.6 * Real.logb 10 d + χ := by
  simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $2.25\text{ GHz}$ rural NLOS close-in path loss formula without diffraction
($\mathrm{PLE} = 2.67$). -/
theorem table2_2250_nlos_formula (fc d χ : ℝ) :
    ciPathLoss fc d 2.67 χ = 32.4 + 20 * Real.logb 10 fc + 26.7 * Real.logb 10 d + χ := by
  simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $2.25\text{ GHz}$ rural NLOS close-in path loss formula with unit-weight
single knife-edge diffraction ($\mathrm{PLE} = 2.27$, $\alpha = 1.00$). -/
theorem eq2250_nlos_ske_unit_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.27 1.00 φ χ =
      32.4 + 20 * Real.logb 10 fc + 22.7 * Real.logb 10 d + 1.00 * φ + χ := by
  have h1 : (1.00 : ℝ) = 1 := by norm_num
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def, h1]
  ring

/-- Explicit fitted $2.25\text{ GHz}$ rural NLOS close-in path loss formula with unit-weight
delta-Bullington diffraction ($\mathrm{PLE} = 2.06$, $\alpha = 1.00$). -/
theorem eq2250_nlos_db_unit_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.06 1.00 φ χ =
      32.4 + 20 * Real.logb 10 fc + 20.6 * Real.logb 10 d + 1.00 * φ + χ := by
  have h1 : (1.00 : ℝ) = 1 := by norm_num
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def, h1]
  ring

/-- Explicit fitted $2.25\text{ GHz}$ rural NLOS close-in path loss formula with regressed
single knife-edge diffraction ($\mathrm{PLE} = 2.35$, $\alpha = 0.78$). -/
theorem eq2250_nlos_ske_reg_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.35 0.78 φ χ =
      32.4 + 20 * Real.logb 10 fc + 23.5 * Real.logb 10 d + 0.78 * φ + χ := by
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Explicit fitted $2.25\text{ GHz}$ rural NLOS close-in path loss formula with regressed
delta-Bullington diffraction ($\mathrm{PLE} = 2.26$, $\alpha = 0.66$). -/
theorem eq2250_nlos_db_reg_formula (fc d φ χ : ℝ) :
    ciPathLossDiff fc d 2.26 0.66 φ χ =
      32.4 + 20 * Real.logb 10 fc + 22.6 * Real.logb 10 d + 0.66 * φ + χ := by
  simp only [ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def]
  ring

/-- Reference millimeter-wave close-in path loss formulas and Gaussian shadow-fading means and
standard deviations for the $28\text{ GHz}$ ($\mathrm{PLE} = 2.1, 2.6$, $\sigma = 3.6, 9.6$) and
$73\text{ GHz}$ ($\mathrm{PLE} = 2.16, 2.75$, $\sigma = 1.7, 6.7$) LOS and NLOS models. -/
theorem table2_mmwave_reference_models (d χ : ℝ) :
    ciPathLoss 28 d 2.1 χ = 32.4 + 20 * Real.logb 10 28 + 21.0 * Real.logb 10 d + χ ∧
      ciPathLoss 28 d 2.6 χ = 32.4 + 20 * Real.logb 10 28 + 26.0 * Real.logb 10 d + χ ∧
      ciPathLoss 73 d 2.16 χ = 32.4 + 20 * Real.logb 10 73 + 21.6 * Real.logb 10 d + χ ∧
      ciPathLoss 73 d 2.75 χ = 32.4 + 20 * Real.logb 10 73 + 27.5 * Real.logb 10 d + χ ∧
      ∫ x, x ∂ciPathLossLaw 28 d 2.1 (3.6 : NNReal) = ciPathLoss 28 d 2.1 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw 28 d 2.1 (3.6 : NNReal))) = 3.6 ∧
      ∫ x, x ∂ciPathLossLaw 28 d 2.6 (9.6 : NNReal) = ciPathLoss 28 d 2.6 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw 28 d 2.6 (9.6 : NNReal))) = 9.6 ∧
      ∫ x, x ∂ciPathLossLaw 73 d 2.16 (1.7 : NNReal) = ciPathLoss 73 d 2.16 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw 73 d 2.16 (1.7 : NNReal))) = 1.7 ∧
      ∫ x, x ∂ciPathLossLaw 73 d 2.75 (6.7 : NNReal) = ciPathLoss 73 d 2.75 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw 73 d 2.75 (6.7 : NNReal))) = 6.7 := by
  refine ⟨?_, ?_, ?_, ?_,
    integral_ciPathLossLaw, ?_, integral_ciPathLossLaw, ?_,
    integral_ciPathLossLaw, ?_, integral_ciPathLossLaw, ?_⟩
  · simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]; norm_num
  · simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]; norm_num
  · simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]; norm_num
  · simp only [ciPathLoss_apply, ciBaseIntercept_apply, ciBaselineConst_def]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num

/-- Gaussian shadow-fading means and standard deviations ($\sigma = 3.07, 11.40, 4.85, 6.00,
4.60, 4.02\text{ dB}$) for the six $1400\text{ MHz}$ rural close-in models. -/
theorem table2_1400_gaussian_laws (fc d φ : ℝ) :
    ∫ x, x ∂ciPathLossLaw fc d 2.16 (3.07 : NNReal) = ciPathLoss fc d 2.16 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.16 (3.07 : NNReal))) = 3.07 ∧
      ∫ x, x ∂ciPathLossLaw fc d 2.56 (11.40 : NNReal) = ciPathLoss fc d 2.56 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.56 (11.40 : NNReal))) = 11.40 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.24 1.00 φ (4.85 : NNReal) =
        ciPathLossDiff fc d 2.24 1.00 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.24 1.00 φ (4.85 : NNReal))) = 4.85 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.08 1.00 φ (6.00 : NNReal) =
        ciPathLossDiff fc d 2.08 1.00 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.08 1.00 φ (6.00 : NNReal))) = 6.00 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.28 0.87 φ (4.60 : NNReal) =
        ciPathLossDiff fc d 2.28 0.87 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.28 0.87 φ (4.60 : NNReal))) = 4.60 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.22 0.71 φ (4.02 : NNReal) =
        ciPathLossDiff fc d 2.22 0.71 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.22 0.71 φ (4.02 : NNReal))) = 4.02 := by
  refine ⟨integral_ciPathLossLaw, ?_, integral_ciPathLossLaw, ?_,
    integral_ciPathLossDiffLaw, ?_, integral_ciPathLossDiffLaw, ?_,
    integral_ciPathLossDiffLaw, ?_, integral_ciPathLossDiffLaw, ?_⟩
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num

/-- Gaussian shadow-fading means and standard deviations ($\sigma = 3.33, 8.98, 4.92, 5.47,
4.42, 3.44\text{ dB}$) for the six $2250\text{ MHz}$ rural close-in models. -/
theorem table2_2250_gaussian_laws (fc d φ : ℝ) :
    ∫ x, x ∂ciPathLossLaw fc d 2.16 (3.33 : NNReal) = ciPathLoss fc d 2.16 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.16 (3.33 : NNReal))) = 3.33 ∧
      ∫ x, x ∂ciPathLossLaw fc d 2.67 (8.98 : NNReal) = ciPathLoss fc d 2.67 0 ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.67 (8.98 : NNReal))) = 8.98 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.27 1.00 φ (4.92 : NNReal) =
        ciPathLossDiff fc d 2.27 1.00 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.27 1.00 φ (4.92 : NNReal))) = 4.92 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.06 1.00 φ (5.47 : NNReal) =
        ciPathLossDiff fc d 2.06 1.00 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.06 1.00 φ (5.47 : NNReal))) = 5.47 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.35 0.78 φ (4.42 : NNReal) =
        ciPathLossDiff fc d 2.35 0.78 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.35 0.78 φ (4.42 : NNReal))) = 4.42 ∧
      ∫ x, x ∂ciPathLossDiffLaw fc d 2.26 0.66 φ (3.44 : NNReal) =
        ciPathLossDiff fc d 2.26 0.66 φ 0 ∧
      √(ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.26 0.66 φ (3.44 : NNReal))) = 3.44 := by
  refine ⟨integral_ciPathLossLaw, ?_, integral_ciPathLossLaw, ?_,
    integral_ciPathLossDiffLaw, ?_, integral_ciPathLossDiffLaw, ?_,
    integral_ciPathLossDiffLaw, ?_, integral_ciPathLossDiffLaw, ?_⟩
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw]; norm_num

/-! ### Shadow-Fading STD and Gaussian Variance Reductions -/

/-- Strict Gaussian shadow-fading STD ordering and exact STD reductions relative to the
no-diffraction NLOS baseline at $1.4\text{ GHz}$ ($4.02 < 4.60 < 4.85 < 6.00 < 11.40\text{ dB}$,
with reductions $6.55$, $5.40$, $6.80$, and $7.38\text{ dB}$). -/
theorem std_reduction_1400_nlos (fc d φ : ℝ) :
    let sDbReg := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.22 0.71 φ (4.02 : NNReal)))
    let sSkeReg := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.28 0.87 φ (4.60 : NNReal)))
    let sSkeUnit := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.24 1.00 φ (4.85 : NNReal)))
    let sDbUnit := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.08 1.00 φ (6.00 : NNReal)))
    let sBase := √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.56 (11.40 : NNReal)))
    sDbReg < sSkeReg ∧ sSkeReg < sSkeUnit ∧ sSkeUnit < sDbUnit ∧ sDbUnit < sBase ∧
      sBase - sSkeUnit = 6.55 ∧ sBase - sDbUnit = 5.40 ∧
      sBase - sSkeReg = 6.80 ∧ sBase - sDbReg = 7.38 := by
  intro sDbReg sSkeReg sSkeUnit sDbUnit sBase
  dsimp only [sDbReg, sSkeReg, sSkeUnit, sDbUnit, sBase]
  rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossLaw]
  norm_num

/-- Strict ordering of the Gaussian shadow-fading path-loss variance across the five
$1.4\text{ GHz}$ NLOS models (regressed DB, regressed sKE, unit sKE, unit DB, and
no-diffraction CI). -/
theorem gaussian_variance_reduction_1400_nlos (fc d φ : ℝ) :
    ProbabilityTheory.variance id (ciPathLossDiffLaw fc d 2.22 0.71 φ (4.02 : NNReal)) <
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.28 0.87 φ (4.60 : NNReal)) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.28 0.87 φ (4.60 : NNReal)) <
        ProbabilityTheory.variance id
          (ciPathLossDiffLaw fc d 2.24 1.00 φ (4.85 : NNReal)) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.24 1.00 φ (4.85 : NNReal)) <
        ProbabilityTheory.variance id
          (ciPathLossDiffLaw fc d 2.08 1.00 φ (6.00 : NNReal)) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.08 1.00 φ (6.00 : NNReal)) <
        ProbabilityTheory.variance id (ciPathLossLaw fc d 2.56 (11.40 : NNReal)) := by
  rw [variance_ciPathLossDiffLaw, variance_ciPathLossDiffLaw, variance_ciPathLossDiffLaw,
    variance_ciPathLossDiffLaw, variance_ciPathLossLaw]
  norm_num

/-- Strict Gaussian shadow-fading STD ordering and exact STD reductions relative to the
no-diffraction NLOS baseline at $2.25\text{ GHz}$ ($3.44 < 4.42 < 4.92 < 5.47 < 8.98\text{ dB}$,
with reductions $4.06$, $3.51$, $4.56$, and $5.54\text{ dB}$). -/
theorem std_reduction_2250_nlos (fc d φ : ℝ) :
    let sDbReg := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.26 0.66 φ (3.44 : NNReal)))
    let sSkeReg := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.35 0.78 φ (4.42 : NNReal)))
    let sSkeUnit := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.27 1.00 φ (4.92 : NNReal)))
    let sDbUnit := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw fc d 2.06 1.00 φ (5.47 : NNReal)))
    let sBase := √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.67 (8.98 : NNReal)))
    sDbReg < sSkeReg ∧ sSkeReg < sSkeUnit ∧ sSkeUnit < sDbUnit ∧ sDbUnit < sBase ∧
      sBase - sSkeUnit = 4.06 ∧ sBase - sDbUnit = 3.51 ∧
      sBase - sSkeReg = 4.56 ∧ sBase - sDbReg = 5.54 := by
  intro sDbReg sSkeReg sSkeUnit sDbUnit sBase
  dsimp only [sDbReg, sSkeReg, sSkeUnit, sDbUnit, sBase]
  rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossLaw]
  norm_num

/-- Strict ordering of the Gaussian shadow-fading path-loss variance across the five
$2.25\text{ GHz}$ NLOS models (regressed DB, regressed sKE, unit sKE, unit DB, and
no-diffraction CI). -/
theorem gaussian_variance_reduction_2250_nlos (fc d φ : ℝ) :
    ProbabilityTheory.variance id (ciPathLossDiffLaw fc d 2.26 0.66 φ (3.44 : NNReal)) <
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.35 0.78 φ (4.42 : NNReal)) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.35 0.78 φ (4.42 : NNReal)) <
        ProbabilityTheory.variance id
          (ciPathLossDiffLaw fc d 2.27 1.00 φ (4.92 : NNReal)) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.27 1.00 φ (4.92 : NNReal)) <
        ProbabilityTheory.variance id
          (ciPathLossDiffLaw fc d 2.06 1.00 φ (5.47 : NNReal)) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc d 2.06 1.00 φ (5.47 : NNReal)) <
        ProbabilityTheory.variance id (ciPathLossLaw fc d 2.67 (8.98 : NNReal)) := by
  rw [variance_ciPathLossDiffLaw, variance_ciPathLossDiffLaw, variance_ciPathLossDiffLaw,
    variance_ciPathLossDiffLaw, variance_ciPathLossLaw]
  norm_num

/-- Every regressed diffraction NLOS Gaussian law at $1.4\text{ GHz}$ and $2.25\text{ GHz}$
achieves a strictly smaller shadow-fading STD than both the $73\text{ GHz}$ ($6.7\text{ dB}$) and
$28\text{ GHz}$ ($9.6\text{ dB}$) NLOS reference Gaussian laws. -/
theorem std_reduction_vs_mmwave_refs (d φ : ℝ) :
    let s14Db := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw 1.4 d 2.22 0.71 φ (4.02 : NNReal)))
    let s14Ske := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw 1.4 d 2.28 0.87 φ (4.60 : NNReal)))
    let s22Db := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw 2.25 d 2.26 0.66 φ (3.44 : NNReal)))
    let s22Ske := √(ProbabilityTheory.variance id
      (ciPathLossDiffLaw 2.25 d 2.35 0.78 φ (4.42 : NNReal)))
    let s73 := √(ProbabilityTheory.variance id (ciPathLossLaw 73 d 2.75 (6.7 : NNReal)))
    let s28 := √(ProbabilityTheory.variance id (ciPathLossLaw 28 d 2.6 (9.6 : NNReal)))
    s14Db < s73 ∧ s14Ske < s73 ∧ s22Db < s73 ∧ s22Ske < s73 ∧
      s14Db < s28 ∧ s14Ske < s28 ∧ s22Db < s28 ∧ s22Ske < s28 := by
  intro s14Db s14Ske s22Db s22Ske s73 s28
  dsimp only [s14Db, s14Ske, s22Db, s22Ske, s73, s28]
  rw [RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossDiffLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossLaw,
    RadioPropagation.sqrt_variance_id_ciPathLossLaw]
  norm_num

/-- At both $1.4\text{ GHz}$ and $2.25\text{ GHz}$, for every distance $d_1 > 1$, the LOS close-in
path loss ($\mathrm{PLE} = 2.16$) sits strictly between free space ($\mathrm{PLE} = 2.00$) and the
no-diffraction NLOS path loss ($\mathrm{PLE} = 2.56$ and $2.67$), while the LOS shadow-fading STD
($3.07\text{ dB}$ and $3.33\text{ dB}$) and Gaussian law variance are strictly smaller than the
corresponding no-diffraction NLOS STD ($11.40\text{ dB}$ and $8.98\text{ dB}$) and Gaussian law
variance. -/
theorem los_vs_nlos_1400_2250 (fc d : ℝ) :
    (∀ d₁ : ℝ, 1 < d₁ →
      ciPathLoss fc d₁ 2.00 0 < ciPathLoss fc d₁ 2.16 0 ∧
        ciPathLoss fc d₁ 2.16 0 < ciPathLoss fc d₁ 2.56 0 ∧
        ciPathLoss fc d₁ 2.16 0 < ciPathLoss fc d₁ 2.67 0) ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.16 (3.07 : NNReal))) <
        √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.56 (11.40 : NNReal))) ∧
      √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.16 (3.33 : NNReal))) <
        √(ProbabilityTheory.variance id (ciPathLossLaw fc d 2.67 (8.98 : NNReal))) ∧
      ProbabilityTheory.variance id (ciPathLossLaw fc d 2.16 (3.07 : NNReal)) <
        ProbabilityTheory.variance id (ciPathLossLaw fc d 2.56 (11.40 : NNReal)) ∧
      ProbabilityTheory.variance id (ciPathLossLaw fc d 2.16 (3.33 : NNReal)) <
        ProbabilityTheory.variance id (ciPathLossLaw fc d 2.67 (8.98 : NNReal)) := by
  refine ⟨fun d₁ hd₁ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hlog : 0 < Real.logb 10 d₁ := by
      rw [← Real.logb_one (b := 10)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) hd₁
    simp only [ciPathLoss_apply, add_zero]
    refine ⟨by linarith, by linarith, by linarith⟩
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw,
      RadioPropagation.sqrt_variance_id_ciPathLossLaw]
    norm_num
  · rw [RadioPropagation.sqrt_variance_id_ciPathLossLaw,
      RadioPropagation.sqrt_variance_id_ciPathLossLaw]
    norm_num
  · rw [variance_ciPathLossLaw, variance_ciPathLossLaw]
    norm_num
  · rw [variance_ciPathLossLaw, variance_ciPathLossLaw]
    norm_num

/-! ### PLE Proximity to Free Space and Cross-Frequency PLE Invariance -/

private lemma abs_ciPathLossDiff_sub_freeSpace_lt {fc d n₁ α₁ n₂ : ℝ}
    (hd : 1 < d) (hple : |n₁ - 2.00| < |n₂ - 2.00|) :
    |ciPathLossDiff fc d n₁ α₁ 0 0 - ciPathLoss fc d 2.00 0| <
      |ciPathLoss fc d n₂ 0 - ciPathLoss fc d 2.00 0| := by
  have hlog : 0 < 10 * Real.logb 10 d := by
    have hl : 0 < Real.logb 10 d := Real.logb_pos (by linarith : (1 : ℝ) < 10) hd
    linarith
  have h1 : ciPathLossDiff fc d n₁ α₁ 0 0 - ciPathLoss fc d 2.00 0 =
      (n₁ - 2.00) * (10 * Real.logb 10 d) := by
    have h200 : (2.00 : ℝ) = 2 := by norm_num
    simp only [ciPathLossDiff_apply, ciPathLoss_apply, h200]
    ring
  have h2 : ciPathLoss fc d n₂ 0 - ciPathLoss fc d 2.00 0 =
      (n₂ - 2.00) * (10 * Real.logb 10 d) := by
    have h200 : (2.00 : ℝ) = 2 := by norm_num
    simp only [ciPathLoss_apply, h200]
    ring
  rw [h1, h2]
  conv_lhs => rw [abs_mul, abs_of_pos hlog]
  conv_rhs => rw [abs_mul, abs_of_pos hlog]
  exact mul_lt_mul_of_pos_right hple hlog

/-- At $1.4\text{ GHz}$, for every distance $d > 1$, every diffraction-augmented NLOS model has a
zero-diffraction path-loss curve strictly closer to free space ($\mathrm{PLE} = 2.00$) than the
no-diffraction NLOS model ($\mathrm{PLE} = 2.56$). -/
theorem ple_closer_to_freeSpace_1400 (fc : ℝ) {d : ℝ} (hd : 1 < d) :
    |ciPathLossDiff fc d 2.24 1.00 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.56 0 - ciPathLoss fc d 2.00 0| ∧
      |ciPathLossDiff fc d 2.08 1.00 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.56 0 - ciPathLoss fc d 2.00 0| ∧
      |ciPathLossDiff fc d 2.28 0.87 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.56 0 - ciPathLoss fc d 2.00 0| ∧
      |ciPathLossDiff fc d 2.22 0.71 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.56 0 - ciPathLoss fc d 2.00 0| :=
  ⟨abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num),
    abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num),
    abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num),
    abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num)⟩

/-- At $2.25\text{ GHz}$, for every distance $d > 1$, every diffraction-augmented NLOS model has a
zero-diffraction path-loss curve strictly closer to free space ($\mathrm{PLE} = 2.00$) than the
no-diffraction NLOS model ($\mathrm{PLE} = 2.67$). -/
theorem ple_closer_to_freeSpace_2250 (fc : ℝ) {d : ℝ} (hd : 1 < d) :
    |ciPathLossDiff fc d 2.27 1.00 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.67 0 - ciPathLoss fc d 2.00 0| ∧
      |ciPathLossDiff fc d 2.06 1.00 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.67 0 - ciPathLoss fc d 2.00 0| ∧
      |ciPathLossDiff fc d 2.35 0.78 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.67 0 - ciPathLoss fc d 2.00 0| ∧
      |ciPathLossDiff fc d 2.26 0.66 0 0 - ciPathLoss fc d 2.00 0| <
        |ciPathLoss fc d 2.67 0 - ciPathLoss fc d 2.00 0| :=
  ⟨abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num),
    abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num),
    abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num),
    abs_ciPathLossDiff_sub_freeSpace_lt hd (by norm_num)⟩

/-- Cross-frequency invariance of the rural LOS path loss exponent: $1400\text{ MHz}$,
$2250\text{ MHz}$, and $73\text{ GHz}$ share the identical LOS PLE $2.16$ (and identical excess
path loss beyond $1\text{ m}$), while the $28\text{ GHz}$ reference LOS PLE $2.1$ differs by
$0.06$ ($0.06 \cdot |10 \log_{10} d|$ in excess path loss). -/
theorem los_ple_frequency_invariance :
    let losPles : Fin 3 → ℝ := ![2.16, 2.16, 2.16]
    (∀ i : Fin 3, losPles i = 2.16) ∧
      |(2.16 : ℝ) - 2.1| = 0.06 ∧
      (∀ d χ : ℝ,
        ciPathLoss 1.4 d (losPles 0) χ - ciPathLoss 1.4 1 (losPles 0) 0 =
          ciPathLoss 2.25 d (losPles 1) χ - ciPathLoss 2.25 1 (losPles 1) 0 ∧
        ciPathLoss 2.25 d (losPles 1) χ - ciPathLoss 2.25 1 (losPles 1) 0 =
          ciPathLoss 73 d (losPles 2) χ - ciPathLoss 73 1 (losPles 2) 0) ∧
      (∀ d : ℝ,
        |(ciPathLoss 1.4 d (losPles 0) 0 - ciPathLoss 1.4 1 (losPles 0) 0) -
          (ciPathLoss 28 d 2.1 0 - ciPathLoss 28 1 2.1 0)| =
          0.06 * |10 * Real.logb 10 d|) := by
  intro losPles
  have h0 : losPles 0 = 2.16 := rfl
  have h1 : losPles 1 = 2.16 := rfl
  have h2 : losPles 2 = 2.16 := rfl
  refine ⟨fun i ↦ ?_, by norm_num, fun d χ ↦ ?_, fun d ↦ ?_⟩
  · fin_cases i <;> rfl
  · rw [h0, h1, h2]
    simp only [ciPathLoss_apply, ciBaseIntercept_apply, Real.logb_one, mul_zero, add_zero]
    constructor <;> ring
  · rw [h0, ciPathLoss_sub_at_one_meter, ciPathLoss_sub_at_one_meter]
    have hdiff : (2.16 * 10 * Real.logb 10 d + 0) - (2.1 * 10 * Real.logb 10 d + 0) =
        0.06 * (10 * Real.logb 10 d) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num)]

private lemma abs_excessPathLossDiff_sub_le {n₁ α₁ n₂ α₂ c : ℝ}
    (hple : |n₂ - n₁| ≤ c) (d : ℝ) :
    |excessPathLossDiff d n₂ α₂ 0 0 - excessPathLossDiff d n₁ α₁ 0 0| ≤
      c * |10 * Real.logb 10 d| := by
  have hdiff : excessPathLossDiff d n₂ α₂ 0 0 - excessPathLossDiff d n₁ α₁ 0 0 =
      (n₂ - n₁) * (10 * Real.logb 10 d) := by
    simp only [excessPathLossDiff_apply]
    ring
  rw [hdiff, abs_mul]
  exact mul_le_mul_of_nonneg_right hple (abs_nonneg _)

/-- Across the four NLOS-with-diffraction models, the PLE differences between $1400\text{ MHz}$ and
$2250\text{ MHz}$ are $0.03$, $0.02$, $0.07$, and $0.04$ (at most $0.07$), and for every distance
$d$ the zero-diffraction excess path-loss discrepancy between frequencies is bounded by
$0.07 \cdot |10 \log_{10} d|$. -/
theorem nlos_diffraction_ple_diff_bound :
    |(2.27 : ℝ) - 2.24| = 0.03 ∧
      |(2.06 : ℝ) - 2.08| = 0.02 ∧
      |(2.35 : ℝ) - 2.28| = 0.07 ∧
      |(2.26 : ℝ) - 2.22| = 0.04 ∧
      max (max |(2.27 : ℝ) - 2.24| |(2.06 : ℝ) - 2.08|)
        (max |(2.35 : ℝ) - 2.28| |(2.26 : ℝ) - 2.22|) = 0.07 ∧
      (∀ d : ℝ,
        |excessPathLossDiff d 2.27 1.00 0 0 - excessPathLossDiff d 2.24 1.00 0 0| ≤
            0.07 * |10 * Real.logb 10 d| ∧
          |excessPathLossDiff d 2.06 1.00 0 0 - excessPathLossDiff d 2.08 1.00 0 0| ≤
            0.07 * |10 * Real.logb 10 d| ∧
          |excessPathLossDiff d 2.35 0.78 0 0 - excessPathLossDiff d 2.28 0.87 0 0| ≤
            0.07 * |10 * Real.logb 10 d| ∧
          |excessPathLossDiff d 2.26 0.66 0 0 - excessPathLossDiff d 2.22 0.71 0 0| ≤
            0.07 * |10 * Real.logb 10 d|) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun d ↦
    ⟨abs_excessPathLossDiff_sub_le (by norm_num) d,
      abs_excessPathLossDiff_sub_le (by norm_num) d,
      abs_excessPathLossDiff_sub_le (by norm_num) d,
      abs_excessPathLossDiff_sub_le (by norm_num) d⟩⟩

/-- Across the no-diffraction NLOS models at $1400\text{ MHz}$ ($2.56$), $2250\text{ MHz}$ ($2.67$),
$28\text{ GHz}$ ($2.6$), and $73\text{ GHz}$ ($2.75$), the $1400\text{ MHz}$ vs $2250\text{ MHz}$
PLE difference is $0.11$, all pairwise PLE differences are at most $0.19$, and for every distance
$d$ the pairwise excess path-loss discrepancy beyond $1\text{ m}$ is at most
$0.19 \cdot |10 \log_{10} d|$. -/
theorem nlos_ple_cross_frequency_bound :
    let ples : Finset ℝ := {2.56, 2.67, 2.6, 2.75}
    let models : Finset (ℝ × ℝ) := {(1.4, 2.56), (2.25, 2.67), (28, 2.6), (73, 2.75)}
    |(2.67 : ℝ) - 2.56| = 0.11 ∧
      |(2.75 : ℝ) - 2.56| = 0.19 ∧
      (∀ x ∈ ples, ∀ y ∈ ples, |x - y| ≤ 0.19) ∧
      (∀ m₁ ∈ models, ∀ m₂ ∈ models, ∀ d : ℝ,
        |(ciPathLoss m₁.1 d m₁.2 0 - ciPathLoss m₁.1 1 m₁.2 0) -
          (ciPathLoss m₂.1 d m₂.2 0 - ciPathLoss m₂.1 1 m₂.2 0)| ≤
          0.19 * |10 * Real.logb 10 d|) := by
  intro ples models
  have hbound : ∀ x ∈ ples, ∀ y ∈ ples, |x - y| ≤ (0.19 : ℝ) := by
    intro x hx y hy
    simp only [ples, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      norm_num
  refine ⟨by norm_num, by norm_num, hbound, fun m₁ hm₁ m₂ hm₂ d ↦ ?_⟩
  have hm_mem : ∀ m ∈ models, m.2 ∈ ples := by
    intro m hm
    simp only [models, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [ples]
  rw [ciPathLoss_sub_at_one_meter, ciPathLoss_sub_at_one_meter]
  have hdiff :
      (m₁.2 * 10 * Real.logb 10 d + 0) - (m₂.2 * 10 * Real.logb 10 d + 0) =
        (m₁.2 - m₂.2) * (10 * Real.logb 10 d) := by
    ring
  rw [hdiff, abs_mul]
  exact mul_le_mul_of_nonneg_right (hbound m₁.2 (hm_mem m₁ hm₁) m₂.2 (hm_mem m₂ hm₂)) (abs_nonneg _)

/-! ### Intended-Domain and Noisy Multi-Distance Rural Campaign Regression Witnesses -/

private lemma ciDesignDist_powers_of_ten :
    ciDesignDist ![10, 100, 1000, 10000] = ![10, 20, 30, 40] := by
  have hlog10 : Real.logb 10 10 = 1 := Real.logb_self_eq_one (by norm_num)
  ext i
  rw [ciDesignDist_apply]
  fin_cases i
  · change 10 * Real.logb 10 10 = 10
    rw [hlog10]
    norm_num
  · change 10 * Real.logb 10 100 = 20
    have hp : (100 : ℝ) = 10 ^ 2 := by norm_num
    rw [hp, Real.logb_pow, hlog10]
    norm_num
  · change 10 * Real.logb 10 1000 = 30
    have hp : (1000 : ℝ) = 10 ^ 3 := by norm_num
    rw [hp, Real.logb_pow, hlog10]
    norm_num
  · change 10 * Real.logb 10 10000 = 40
    have hp : (10000 : ℝ) = 10 ^ 4 := by norm_num
    rw [hp, Real.logb_pow, hlog10]
    norm_num

/-- Concrete `Fin 4` rural path-loss campaign witness at $f_c = 1.4\text{ GHz}$, distances
$d = (10, 100, 1000, 10000)\text{ m}$, and diffraction losses $\varphi = (0, 5, 12, 15)\text{ dB}$,
verifying positive Gram determinant, exact recovery of $\mathrm{PLE} = 2.22$ and
$\alpha = 0.71$, zero residual MSE and zero `ProbabilityTheory.sampleStdDev` of
`ProbabilityTheory.fixedInterceptOlsResidual`, unique global minimality, strict MSE and PLE
improvement over zero-diffraction OLS, hardware link-budget compliance across all positions, and
exact Gaussian shadow-fading variance $(4.02)^2$. -/
theorem rural_campaign_intended_domain_witness :
    let fc : ℝ := 1.4
    let d : Fin 4 → ℝ := ![10, 100, 1000, 10000]
    let φ : Fin 4 → ℝ := ![0, 5, 12, 15]
    let yHat : Fin 4 → ℝ := fun i ↦ ciPathLossDiff fc (d i) 2.22 0.71 (φ i) 0
    0 < ProbabilityTheory.gramDetTwo (ciDesignDist d) φ ∧
      ciPleEstimate (ciBaseIntercept fc) (ciDesignDist d) φ yHat = 2.22 ∧
      ciAlphaEstimate (ciBaseIntercept fc) (ciDesignDist d) φ yHat = 0.71 ∧
      ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat 2.22 0.71 = 0 ∧
      (∀ B C : ℝ, IsMinOn
        (fun p : ℝ × ℝ ↦ ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat p.1 p.2)
        Set.univ (B, C) ↔ B = 2.22 ∧ C = 0.71) ∧
      ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat 2.22 0.71 <
        ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat
          (ciFixedAlphaPleEstimate (ciBaseIntercept fc) 0 (ciDesignDist d) φ yHat) 0 ∧
      |(2.22 : ℝ) - 2.00| <
        |ciFixedAlphaPleEstimate (ciBaseIntercept fc) 0 (ciDesignDist d) φ yHat - 2.00| ∧
      (∀ i : Fin 4, yHat i < 176) ∧
      ProbabilityTheory.variance id
        (ciPathLossDiffLaw fc 1000 2.22 0.71 12 (4.02 : NNReal)) = (4.02 : ℝ) ^ 2 ∧
      ProbabilityTheory.sampleStdDev
        (ProbabilityTheory.fixedInterceptOlsResidual (fun _ ↦ ciBaseIntercept fc)
          (ProbabilityTheory.designMatrixTwo (ciDesignDist d) φ) yHat) ≤
        √(ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat 2.22 0.71) ∧
      ProbabilityTheory.sampleStdDev
        (ProbabilityTheory.fixedInterceptOlsResidual (fun _ ↦ ciBaseIntercept fc)
          (ProbabilityTheory.designMatrixTwo (ciDesignDist d) φ) yHat) = 0 := by
  intro fc d φ yHat
  let x₁ : Fin 4 → ℝ := ciDesignDist d
  let a : Fin 4 → ℝ := fun _ ↦ ciBaseIntercept fc
  let X : Matrix (Fin 4) (Fin 2) ℝ := ProbabilityTheory.designMatrixTwo x₁ φ
  have hx₁_eq : x₁ = ![10, 20, 30, 40] := ciDesignDist_powers_of_ten
  have hdet_eq : ProbabilityTheory.gramDetTwo x₁ φ = 58400 := by
    rw [hx₁_eq, ProbabilityTheory.gramDetTwo_apply, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    norm_num [φ]
  have hdet_pos : 0 < ProbabilityTheory.gramDetTwo x₁ φ := by linarith
  have hexact : ∀ i : Fin 4,
      yHat i = ciBaseIntercept fc + 2.22 * x₁ i + 0.71 * φ i := fun i ↦ by
    simp only [yHat, x₁, ciPathLossDiff_apply, ciDesignDist_apply, add_zero]
    ring
  obtain ⟨hB, hC⟩ := ciLeastSquaresVec_exact_recovery hdet_pos hexact
  have hmse : ciMSE (ciBaseIntercept fc) x₁ φ yHat 2.22 0.71 = 0 := by
    rw [ciMSE_apply, ciSSE_apply, div_eq_zero_iff]
    left
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ciEstimatedVec_apply, hexact i, sub_self, sq, mul_zero]
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det := by
    rw [ProbabilityTheory.det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
    exact hdet_pos.ne'
  have h0 : (![2.22, 0.71] : Fin 2 → ℝ) 0 = 2.22 := rfl
  have h1 : (![2.22, 0.71] : Fin 2 → ℝ) 1 = 0.71 := rfl
  have hy_mat : ∀ i : Fin 4, yHat i = a i + (X *ᵥ ![2.22, 0.71]) i := fun i ↦ by
    rw [hexact i, ProbabilityTheory.designMatrixTwo_mulVec, h0, h1]
    change ciBaseIntercept fc + 2.22 * x₁ i + 0.71 * φ i =
      ciBaseIntercept fc + (2.22 * x₁ i + 0.71 * φ i)
    ring
  have hest : ProbabilityTheory.fixedInterceptOlsEstimate a X yHat = ![2.22, 0.71] :=
    ProbabilityTheory.fixedInterceptOlsEstimate_exact_recovery hunit hy_mat
  have hres_zero : ProbabilityTheory.fixedInterceptOlsResidual a X yHat = fun _ ↦ 0 := by
    ext i
    rw [ProbabilityTheory.fixedInterceptOlsResidual_apply, hest, hy_mat i, sub_self]
  have hstd_zero :
      ProbabilityTheory.sampleStdDev (ProbabilityTheory.fixedInterceptOlsResidual a X yHat) =
        0 := by
    rw [hres_zero, ProbabilityTheory.sampleStdDev_const]
  have hb₀ :
      ciFixedAlphaPleEstimate (ciBaseIntercept fc) 0 x₁ φ yHat = 37063 / 15000 := by
    rw [ciFixedAlphaPleEstimate_apply]
    have hpt : ∀ i : Fin 4,
        x₁ i * (yHat i - ciBaseIntercept fc - 0 * φ i) =
          2.22 * x₁ i ^ 2 + 0.71 * (x₁ i * φ i) := fun i ↦ by
      rw [hexact i]
      ring
    have hnum : (∑ i : Fin 4, x₁ i * (yHat i - ciBaseIntercept fc - 0 * φ i)) = 7412.6 := by
      simp_rw [hpt]
      rw [hx₁_eq, Fin.sum_univ_four]
      norm_num [φ]
    have hden : (∑ i : Fin 4, x₁ i ^ 2) = 3000 := by
      rw [hx₁_eq, Fin.sum_univ_four]
      norm_num
    rw [hnum, hden]
    norm_num
  have hmse_fixed :
      0 < ciMSE (ciBaseIntercept fc) x₁ φ yHat
        (ciFixedAlphaPleEstimate (ciBaseIntercept fc) 0 x₁ φ yHat) 0 := by
    rw [hb₀, ciMSE_apply, ciSSE_apply]
    have hres : ∀ i : Fin 4,
        (yHat i - ciEstimatedVec (ciBaseIntercept fc) (37063 / 15000) 0 x₁ φ i) ^ 2 =
          ((2.22 - 37063 / 15000) * x₁ i + 0.71 * φ i) ^ 2 := fun i ↦ by
      rw [ciEstimatedVec_apply, hexact i]
      ring
    simp_rw [hres]
    rw [hx₁_eq, Fin.sum_univ_four]
    norm_num [φ]
  have h14 : Real.logb 10 1.4 < 1 / 2 := logb_ten_lt_half (by norm_num) (by norm_num)
  refine ⟨hdet_pos, hB, hC, hmse, fun B C ↦ ?_, ?_, ?_, fun i ↦ ?_, ?_, ?_, hstd_zero⟩
  · rw [isMinOn_ciMSE_fin_iff_eq_ciLeastSquaresVec (by norm_num : 0 < 4) hdet_pos, hB, hC]
  · rw [hmse]
    exact hmse_fixed
  · rw [hb₀]
    norm_num
  · simp only [hexact i, ciBaseIntercept_apply, ciBaselineConst_def]
    rw [hx₁_eq]
    fin_cases i
    · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 10 + 0.71 * 0 < 176; linarith
    · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 20 + 0.71 * 5 < 176; linarith
    · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 30 + 0.71 * 12 < 176; linarith
    · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 40 + 0.71 * 15 < 176; linarith
  · rw [variance_ciPathLossDiffLaw]
    norm_num
  · rw [hstd_zero, hmse, Real.sqrt_zero]

/-- Concrete `Fin 4` rural path-loss campaign witness with orthogonal nonzero-mean shadow-fading
residuals $\chi = (1, 0, 5, -4)\text{ dB}$, verifying exact recovery of $\mathrm{PLE} = 2.22$ and
$\alpha = 0.71$, nonzero mean squared error $21 / 2$, strict inequality
$\mathrm{sampleStdDev}(r) < \sqrt{\mathrm{MSE}}$ for `ProbabilityTheory.fixedInterceptOlsResidual`,
and link-budget compliance across all positions. -/
theorem rural_campaign_noisy_residual_witness :
    let fc : ℝ := 1.4
    let d : Fin 4 → ℝ := ![10, 100, 1000, 10000]
    let φ : Fin 4 → ℝ := ![0, 5, 12, 15]
    let χ : Fin 4 → ℝ := ![1, 0, 5, -4]
    let yHat : Fin 4 → ℝ := fun i ↦ ciPathLossDiff fc (d i) 2.22 0.71 (φ i) (χ i)
    let a : Fin 4 → ℝ := fun _ ↦ ciBaseIntercept fc
    let X : Matrix (Fin 4) (Fin 2) ℝ := ProbabilityTheory.designMatrixTwo (ciDesignDist d) φ
    ProbabilityTheory.fixedInterceptOlsEstimate a X yHat = ![2.22, 0.71] ∧
      ProbabilityTheory.fixedInterceptOlsResidual a X yHat = χ ∧
      ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat 2.22 0.71 = 21 / 2 ∧
      0 < ProbabilityTheory.sampleStdDev (ProbabilityTheory.fixedInterceptOlsResidual a X yHat) ∧
      ProbabilityTheory.sampleStdDev (ProbabilityTheory.fixedInterceptOlsResidual a X yHat) <
        √(ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat 2.22 0.71) ∧
      (∀ i : Fin 4, yHat i < 176) := by
  intro fc d φ χ yHat a X
  let x₁ : Fin 4 → ℝ := ciDesignDist d
  have hx₁_eq : x₁ = ![10, 20, 30, 40] := ciDesignDist_powers_of_ten
  have hdet_pos : 0 < ProbabilityTheory.gramDetTwo x₁ φ := by
    rw [hx₁_eq, ProbabilityTheory.gramDetTwo_apply, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    norm_num [φ]
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det := by
    rw [ProbabilityTheory.det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
    exact hdet_pos.ne'
  have hX : X = ProbabilityTheory.designMatrixTwo ![10, 20, 30, 40] φ := by
    change ProbabilityTheory.designMatrixTwo x₁ φ = _
    rw [hx₁_eq]
  have hχ_orth : Xᵀ *ᵥ χ = 0 := by
    ext j
    rw [hX]
    fin_cases j
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
        Pi.zero_apply]
      norm_num [φ, χ]
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
        Pi.zero_apply]
      norm_num [φ, χ]
  have h0 : (![2.22, 0.71] : Fin 2 → ℝ) 0 = 2.22 := rfl
  have h1 : (![2.22, 0.71] : Fin 2 → ℝ) 1 = 0.71 := rfl
  have hy_mat : ∀ i : Fin 4, yHat i = a i + (X *ᵥ ![2.22, 0.71]) i + χ i := fun i ↦ by
    simp only [yHat, a, X, ciPathLossDiff_apply, ciDesignDist_apply,
      ProbabilityTheory.designMatrixTwo_mulVec, h0, h1]
    ring
  have hest : ProbabilityTheory.fixedInterceptOlsEstimate a X yHat = ![2.22, 0.71] :=
    ProbabilityTheory.fixedInterceptOlsEstimate_exact_recovery_of_orth hunit hχ_orth hy_mat
  have hres : ProbabilityTheory.fixedInterceptOlsResidual a X yHat = χ := by
    ext i
    rw [ProbabilityTheory.fixedInterceptOlsResidual_apply, hest, hy_mat i]
    ring
  have hmse : ciMSE (ciBaseIntercept fc) x₁ φ yHat 2.22 0.71 = 21 / 2 := by
    rw [ciMSE_apply, ciSSE_apply]
    have hpt : ∀ i : Fin 4,
        (yHat i - ciEstimatedVec (ciBaseIntercept fc) 2.22 0.71 x₁ φ i) ^ 2 = χ i ^ 2 :=
      fun i ↦ by
        simp only [yHat, x₁, ciPathLossDiff_apply, ciEstimatedVec_apply, ciDesignDist_apply]
        ring
    simp_rw [hpt, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [χ]
  have hmse_ols : ProbabilityTheory.fixedInterceptOlsMSE a X yHat
      (ProbabilityTheory.fixedInterceptOlsEstimate a X yHat) = 21 / 2 := by
    rw [hest, ProbabilityTheory.fixedInterceptOlsMSE_apply,
      ProbabilityTheory.fixedInterceptOlsObjective_apply]
    have hpt : ∀ i : Fin 4, (yHat i - (a i + (X *ᵥ ![2.22, 0.71]) i)) ^ 2 = χ i ^ 2 :=
      fun i ↦ by rw [hy_mat i]; ring
    simp_rw [hpt, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [χ]
  have hstd_pos :
      0 < ProbabilityTheory.sampleStdDev (ProbabilityTheory.fixedInterceptOlsResidual a X yHat)
        := by
    rw [hres, ProbabilityTheory.sampleStdDev_pos_iff]
    refine ⟨0, 1, ?_⟩
    norm_num [χ]
  have hmean : ProbabilityTheory.sampleMean χ = 1 / 2 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [χ]
  have hlt_sq : ProbabilityTheory.sampleStdDev χ ^ 2 < (√(21 / 2)) ^ 2 := by
    rw [ProbabilityTheory.sampleStdDev_sq, Real.sq_sqrt (by norm_num)]
    have h1 := ProbabilityTheory.sampleVariance_add_sq_sampleMean_eq_sampleRMSE_sq χ
    have h2 := ProbabilityTheory.fixedInterceptOlsMSE_estimate_eq_sampleRMSE_sq a X yHat
    rw [hres, hmse_ols] at h2
    rw [← h2, hmean] at h1
    linarith
  have hstd_lt :
      ProbabilityTheory.sampleStdDev (ProbabilityTheory.fixedInterceptOlsResidual a X yHat) <
        √(ciMSE (ciBaseIntercept fc) x₁ φ yHat 2.22 0.71) := by
    rw [hres, hmse]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hlt_sq
  have h14 : Real.logb 10 1.4 < 1 / 2 := logb_ten_lt_half (by norm_num) (by norm_num)
  refine ⟨hest, hres, hmse, hstd_pos, hstd_lt, fun i ↦ ?_⟩
  have hpt : yHat i = 32.4 + 20 * Real.logb 10 fc + 2.22 * x₁ i + 0.71 * φ i + χ i := by
    simp only [yHat, x₁, ciPathLossDiff_apply, ciBaseIntercept_apply, ciBaselineConst_def,
      ciDesignDist_apply]
    ring
  rw [hpt, hx₁_eq]
  fin_cases i
  · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 10 + 0.71 * 0 + 1 < 176; linarith
  · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 20 + 0.71 * 5 + 0 < 176; linarith
  · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 30 + 0.71 * 12 + 5 < 176; linarith
  · change 32.4 + 20 * Real.logb 10 fc + 2.22 * 40 + 0.71 * 15 + (-4) < 176; linarith

end Papers.arxiv_2305_01152
