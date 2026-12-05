module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_07263.GeneralizationBounds
public import Papers.arxiv_2302_07263.HashInterpolation
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Finite-Sample and Asymptotic Guarantees for MDL Interpolation Learning

Establishes the main finite-sample agnostic and random-label-noise generalization theorems,
their asymptotic corollaries, the two-regime mixture tightness parameterization
(`paper_tightness.tex:12`),
and concrete non-atomic noisy intended-domain witnesses satisfying all hypotheses simultaneously.

## Main declarations
* `C_ag`, `agnostic_main_for_prog`, `agnostic_main`, `agnostic_main_nonAtomic`
* `C_rln`, `random_label_noise_main`, `random_label_noise_main_nonAtomic`
* `bayesError`, `cor_limit_agnostic_for_prog`, `cor_limit_agnostic`, `cor_limit_random_label_noise`
* `exists_two_regime_error_params`, `exists_two_regime_error_params_pos`
* `uniformBitSeqMeasure`, `firstBitProg`, `noisyUniformSource`, `joint_nonvacuity_noisyUniform`

## Source correspondence
Corresponds to `arXiv:2302.07263v1` (`paper_results.tex:41-96`, `paper_tightness.tex:12`).

## Formalization Notes
* `paper_results.tex` (, lines 72–74 of `arXiv:2302.07263v1`): the second claim
  writes conditional independence `Y ⟂ X | h⋆(X)`, which allows opposite-sign flip rates on the two
  level sets of `h⋆(X)`; `cor_limit_random_label_noise` uses the random-label-noise hypothesis
  `HasRandomLabelNoise D (evalProgBool pStar) LStar` of Theorem `\ref{thm:random_label_noise_main}`.
-/

public section

namespace Papers.arxiv_2302_07263

open MeasureTheory ProbabilityTheory Real Set Filter Computability
open scoped ENNReal NNReal Topology

variable {D : Measure ((ℕ → Bool) × Bool)}

/-! ### 1. Main Agnostic Generalization Bound (`thm:agnostic_main`) -/

section AgnosticMain

/-- Universal constant `C_ag = max 1 C_mdl` for Theorem `\ref{thm:agnostic_main}`. -/
noncomputable def C_ag : ℝ := max 1 C_mdl
lemma C_ag_def : C_ag = max 1 C_mdl := by rfl

/-- Strict positivity of `C_ag`. -/
lemma C_ag_pos : 0 < C_ag := by
  rw [C_ag_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C_mdl)
/-- Nonnegativity of `C_ag`. -/
lemma C_ag_nonneg : 0 ≤ C_ag := C_ag_pos.le
private lemma one_le_C_ag : 1 ≤ C_ag := by rw [C_ag_def]; exact le_max_left 1 C_mdl
private lemma C_mdl_le_C_ag : C_mdl ≤ C_ag := by rw [C_ag_def]; exact le_max_right 1 C_mdl

private lemma logb_two_natCast_nonneg' (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn; · simp
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

private lemma logb_quenchedPrefixLen_nonneg (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) :
    0 ≤ Real.logb 2 (quenchedPrefixLen D m) := by
  rw [logb_quenchedPrefixLen]
  exact integral_nonneg fun S ↦ logb_two_natCast_nonneg' (disambigPrefixLen S)

private lemma logb_mul_quenchedPrefixLen {m : ℕ} (hm : 1 ≤ m) (D : Measure ((ℕ → Bool) × Bool)) :
    Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) =
      Real.logb 2 (m : ℝ) + Real.logb 2 (quenchedPrefixLen D m) :=
  Real.logb_mul (Nat.cast_ne_zero.mpr (by omega)) (quenchedPrefixLen_pos D m).ne'

private lemma logb_mul_quenchedPrefixLen_nonneg {m : ℕ} (hm : 1 ≤ m)
    (D : Measure ((ℕ → Bool) × Bool)) : 0 ≤ Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) := by
  rw [logb_mul_quenchedPrefixLen hm D]
  exact add_nonneg (logb_two_natCast_nonneg' m) (logb_quenchedPrefixLen_nonneg D m)

private lemma one_le_logb_mul_quenchedPrefixLen_of_nonAtomic [IsProbabilityMeasure D]
    (hD : NonAtomicMarginal D) {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) := by
  have hq := one_le_quenchedPrefixLen (ae_one_le_disambigPrefixLen_of_nonAtomicMarginal hD hm)
  have h2 : (2 : ℝ) ≤ (m : ℝ) * quenchedPrefixLen D m := by
    nlinarith [hq, show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
  rwa [Real.logb_self_eq_one (by norm_num)] at hle

/-- **Agnostic MDL finite-sample bound for a fixed competitor program**
(, `paper_results.tex:41-49`). -/
theorem agnostic_main_for_prog [IsProbabilityMeasure D] (hD : LabelConsistent D) {m : ℕ}
    (hm : 1 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m))
    {p : List Bool} (hp : IsTotalProg p) :
    ruleError D (mdlProgram (m := m)) ≤ ellAg (popError D p) +
      C_ag * ((p.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_len : Integrable (fun S ↦ ((mdlProgram S).length : ℝ)) (iidSampleMeasure D m) := by
    simpa only [mdlLength_def] using integrable_mdlLength hD hm hint
  have hlen_le : ∫ S, ((mdlProgram S).length : ℝ) ∂(iidSampleMeasure D m) ≤
      (p.length : ℝ) + (m : ℝ) * binEntropyBits (popError D p) +
        C_mdl * (Real.logb 2 m + Real.logb 2 (quenchedPrefixLen D m) + 1) := by
    simpa only [mdlLength_def] using expected_mdlLength_le hD hm hint hp
  set C := C_ag * ((p.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m
  have hlog_nn := logb_mul_quenchedPrefixLen_nonneg hm D
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg C_ag_nonneg (by positivity)) hm_pos.le
  have hdiv_le : (∫ S, ((mdlProgram S).length : ℝ) ∂(iidSampleMeasure D m)) / m ≤
      binEntropyBits (popError D p) + C := by
    rw [div_le_iff₀ hm_pos]; dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ hm_pos.ne', logb_mul_quenchedPrefixLen hm D]
    nlinarith [one_le_C_ag, C_mdl_le_C_ag, Nat.cast_nonneg (α := ℝ) p.length,
      logb_two_natCast_nonneg' m, logb_quenchedPrefixLen_nonneg D m]
  have hexp_le : -binEntropyBits (popError D p) - C ≤
      -(∫ S, ((mdlProgram S).length : ℝ) ∂(iidSampleMeasure D m)) / m := by rw [neg_div]; linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  have hgen := ruleError_le_one_sub_two_rpow hm (isInterpolatingRule_mdlProgram hD m) hint_len
  exact ag_uc_bound_of_le (popError_nonneg D p) (popError_le_one D p) hC_nn (by linarith)

/-- **Agnostic MDL finite-sample bound** (,
`paper_results.tex:41-49`): infimum over all total oracle programs `p`. -/
theorem agnostic_main [IsProbabilityMeasure D] (hD : LabelConsistent D) {m : ℕ} (hm : 1 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    ruleError D (mdlProgram (m := m)) ≤ ⨅ p : {p : List Bool // IsTotalProg p},
      (ellAg (popError D p.1) +
        C_ag * ((p.1.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m) := by
  have : Nonempty {p : List Bool // IsTotalProg p} := ⟨⟨defaultProg, isTotalProg_defaultProg⟩⟩
  exact le_ciInf fun p ↦ agnostic_main_for_prog hD hm hint p.2

/-- **Non-atomic form of Theorem `\ref{thm:agnostic_main}`** (`paper_results.tex:41-49`): for
non-atomic input marginals and `m ≥ 2`, `1 ≤ log₂(m · b̄(m))` absorbs `+ 1` into `2 * C_ag`. -/
theorem agnostic_main_nonAtomic [IsProbabilityMeasure D] (hD : NonAtomicMarginal D) {m : ℕ}
    (hm : 2 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    ruleError D (mdlProgram (m := m)) ≤ ⨅ p : {p : List Bool // IsTotalProg p},
      (ellAg (popError D p.1) +
        2 * C_ag * ((p.1.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m)) / m) := by
  have : Nonempty {p : List Bool // IsTotalProg p} := ⟨⟨defaultProg, isTotalProg_defaultProg⟩⟩
  refine le_ciInf fun p ↦ (agnostic_main_for_prog hD.labelConsistent (by omega) hint p.2).trans ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog1 := one_le_logb_mul_quenchedPrefixLen_of_nonAtomic hD hm
  have hnum : C_ag * ((p.1.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) ≤
      2 * C_ag * ((p.1.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m)) := by
    nlinarith [C_ag_nonneg, Nat.cast_nonneg (α := ℝ) p.1.length]
  linarith [div_le_div_of_nonneg_right hnum hm_pos.le]

end AgnosticMain

/-! ### 2. Main Random-Label-Noise Generalization Bound (`thm:random_label_noise_main`) -/

section RandomLabelNoiseMain

/-- Universal constant `C_rln = 2 * max 1 C_mdl` for Theorem `\ref{thm:random_label_noise_main}`. -/
noncomputable def C_rln : ℝ := 2 * max 1 C_mdl
lemma C_rln_def : C_rln = 2 * max 1 C_mdl := by rfl

/-- Strict positivity of `C_rln`. -/
lemma C_rln_pos : 0 < C_rln := by rw [C_rln_def, ← C_ag_def]; exact mul_pos zero_lt_two C_ag_pos
/-- Nonnegativity of `C_rln`. -/
lemma C_rln_nonneg : 0 ≤ C_rln := C_rln_pos.le

/-- **Random-label-noise MDL finite-sample bound** (,
`paper_results.tex:53-65`). -/
theorem random_label_noise_main [IsProbabilityMeasure D] (hD : LabelConsistent D)
    {pStar : List Bool} (hpStar : IsTotalProg pStar) {LStar : ℝ}
    (hNoise : HasRandomLabelNoise D (evalProgBool pStar) LStar) {m : ℕ} (hm : 1 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    let B := ((pStar.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m
    |ruleError D (mdlProgram (m := m)) - ellSamp LStar| ≤
      C_rln * (B + Real.sqrt (LStar * B)) := by
  intro B
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_len : Integrable (fun S ↦ ((mdlProgram S).length : ℝ)) (iidSampleMeasure D m) := by
    simpa only [mdlLength_def] using integrable_mdlLength hD hm hint
  obtain ⟨hR_nn, herr⟩ := mutual_info_uc_error hNoise hm (isInterpolatingRule_mdlProgram hD m)
    hint_len
  set R := ((∫ S, ((mdlProgram S).length : ℝ) ∂(iidSampleMeasure D m)) -
    (m : ℝ) * binEntropyBits LStar) / m
  have hlen_le : ∫ S, ((mdlProgram S).length : ℝ) ∂(iidSampleMeasure D m) ≤
      (pStar.length : ℝ) + (m : ℝ) * binEntropyBits LStar +
        C_mdl * (Real.logb 2 m + Real.logb 2 (quenchedPrefixLen D m) + 1) := by
    have hpop : popError D pStar = LStar := by rw [popError_def, hNoise.popErrorFn_hStar]
    simpa only [mdlLength_def, hpop] using expected_mdlLength_le hD hm hint hpStar
  have hR_le : R ≤ C_ag * B := by
    dsimp [R, B]; rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm_pos,
      logb_mul_quenchedPrefixLen hm D]
    nlinarith [one_le_C_ag, C_mdl_le_C_ag, Nat.cast_nonneg (α := ℝ) pStar.length,
      logb_two_natCast_nonneg' m, logb_quenchedPrefixLen_nonneg D m]
  have hL_nn : 0 ≤ LStar := hNoise.mem_Icc.1
  have hsqrt_le : Real.sqrt (LStar * R) ≤ C_ag * Real.sqrt (LStar * B) := by
    have h1 : Real.sqrt (LStar * R) ≤ Real.sqrt (C_ag * (LStar * B)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hR_le hL_nn])
    have h2 : Real.sqrt (C_ag * (LStar * B)) = Real.sqrt C_ag * Real.sqrt (LStar * B) :=
      Real.sqrt_mul C_ag_nonneg _
    have h3 : Real.sqrt C_ag ≤ C_ag :=
      Real.sqrt_le_iff.mpr ⟨C_ag_nonneg, by nlinarith [one_le_C_ag]⟩
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
  rw [C_rln_def, ← C_ag_def]; linarith

/-- **Non-atomic form of Theorem `\ref{thm:random_label_noise_main}`** (`paper_results.tex:53-65`):
absorbs `+ 1` into `2 * C_rln` when `NonAtomicMarginal D` and `m ≥ 2`. -/
theorem random_label_noise_main_nonAtomic [IsProbabilityMeasure D] (hD : NonAtomicMarginal D)
    {pStar : List Bool} (hpStar : IsTotalProg pStar) {LStar : ℝ}
    (hNoise : HasRandomLabelNoise D (evalProgBool pStar) LStar) {m : ℕ} (hm : 2 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    let B₀ := ((pStar.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m)) / m
    |ruleError D (mdlProgram (m := m)) - ellSamp LStar| ≤
      2 * C_rln * (B₀ + Real.sqrt (LStar * B₀)) := by
  intro B₀
  have hmain := random_label_noise_main hD.labelConsistent hpStar hNoise (by omega) hint
  set B := ((pStar.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog1 := one_le_logb_mul_quenchedPrefixLen_of_nonAtomic hD hm
  have hB₀_nn : 0 ≤ B₀ := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) pStar.length]) hm_pos.le
  have hB_le : B ≤ 2 * B₀ := by
    dsimp [B, B₀]; rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) pStar.length]
  have hL_nn : 0 ≤ LStar := hNoise.mem_Icc.1
  have hsqrt_le : Real.sqrt (LStar * B) ≤ 2 * Real.sqrt (LStar * B₀) := by
    calc Real.sqrt (LStar * B)
        ≤ Real.sqrt (4 * (LStar * B₀)) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hB_le hL_nn])
      _ = Real.sqrt 4 * Real.sqrt (LStar * B₀) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (LStar * B₀) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hmain.trans (by nlinarith [C_rln_nonneg])

end RandomLabelNoiseMain

/-! ### 3. Asymptotic Error Corollaries (`cor:limit`) -/

section AsymptoticCorollaries

/-- Bayes-optimal population 0-1 error `inf_{f measurable} popErrorFn D f` of `D`. -/
noncomputable def bayesError (D : Measure ((ℕ → Bool) × Bool)) : ℝ :=
  ⨅ f : {f : (ℕ → Bool) → Bool // Measurable f}, popErrorFn D f.1
lemma bayesError_def (D : Measure ((ℕ → Bool) × Bool)) :
    bayesError D = ⨅ f : {f : (ℕ → Bool) → Bool // Measurable f}, popErrorFn D f.1 := by rfl

/-- Any Bayes-optimal predictor achieves `bayesError D`. -/
theorem IsBayesPredictor.popErrorFn_eq_bayesError {hStar : (ℕ → Bool) → Bool}
    (hBayes : IsBayesPredictor D hStar) : popErrorFn D hStar = bayesError D := by
  rcases isBayesPredictor_iff.mp hBayes with ⟨hhStar, hmin⟩
  have : Nonempty {f : (ℕ → Bool) → Bool // Measurable f} := ⟨⟨hStar, hhStar⟩⟩
  have hbdd : BddBelow (Set.range fun f : {f : (ℕ → Bool) → Bool // Measurable f} ↦
      popErrorFn D f.1) := ⟨0, Set.forall_mem_range.2 fun f ↦ popErrorFn_nonneg D f.1⟩
  rw [bayesError_def]
  exact le_antisymm (le_ciInf fun f ↦ hmin f.1 f.2) (ciInf_le hbdd ⟨hStar, hhStar⟩)

private lemma tendsto_logb_two_div_self_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (m : ℝ) / m) Filter.atTop (nhds 0) := by
  have hnat := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hdiv := hnat.div_const (Real.log 2); rw [zero_div] at hdiv
  exact hdiv.congr fun m ↦ by simp only [Function.comp_apply, id_eq, Real.logb, div_right_comm]

private lemma tendsto_rate_zero_of_subexp {D : Measure ((ℕ → Bool) × Bool)} (c : ℝ)
    (hSubexp : Filter.Tendsto
      (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D m) / m) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ (c + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m)
      Filter.atTop (nhds 0) := by
  have hc : Filter.Tendsto (fun m : ℕ ↦ (c + 1) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := (hc.add tendsto_logb_two_div_self_atTop).add hSubexp
  simp only [add_zero] at hsum
  refine hsum.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only; rw [logb_mul_quenchedPrefixLen hm D]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]; ring

/-- **Tempered asymptotic error for any competitor program with error `< 1 / 2`**
(, `paper_results.tex:69-71`, `paper_tightness.tex:6`). -/
theorem cor_limit_agnostic_for_prog [IsProbabilityMeasure D] (hD : LabelConsistent D)
    (hint : ∀ m : ℕ, 1 ≤ m →
      Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m))
    (hSubexp : Filter.Tendsto
      (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D m) / m) Filter.atTop (nhds 0))
    {p : List Bool} (hp : IsTotalProg p) (hL : popError D p < 1 / 2) :
    Filter.limsup (fun m : ℕ ↦ ruleError D (mdlProgram (m := m))) Filter.atTop ≤
      ellAg (popError D p) ∧ ellAg (popError D p) < 1 / 2 := by
  let u : ℕ → ℝ := fun m ↦ ruleError D (mdlProgram (m := m))
  let v : ℕ → ℝ := fun m ↦ ellAg (popError D p) +
    C_ag * ((p.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m
  have hu_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) u := ⟨0, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall fun m ↦ ruleError_nonneg D (mdlProgram (m := m)))⟩
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds (ellAg (popError D p))) := by
    have h0 := (tendsto_rate_zero_of_subexp (p.length : ℝ) hSubexp).const_mul C_ag
    have hadd := tendsto_const_nhds (x := ellAg (popError D p)).add h0
    rw [mul_zero, add_zero] at hadd; exact hadd.congr fun m ↦ by dsimp [v]; ring
  have hev : ∀ᶠ m : ℕ in Filter.atTop, u m ≤ v m :=
    (Filter.eventually_ge_atTop 1).mono fun m hm ↦ agnostic_main_for_prog hD hm (hint m hm) hp
  exact ⟨(Filter.limsup_le_limsup hev hu_ge.isCobounded_flip
    hv_tendsto.isBoundedUnder_le).trans_eq hv_tendsto.limsup_eq, ellAg_lt_half hL⟩

/-- **First part of Corollary `\ref{cor:limit}`** (`paper_results.tex:69-71`): when the Bayes
predictor `pStar` is computable with Bayes error `L(pStar) = bayesError D < 1 / 2` and the quenched
prefix length is subexponential (`log₂ b̄(m) / m → 0`), MDL achieves tempered asymptotic error
`limsup_{m → ∞} L_D(MDL) ≤ ellAg (L(pStar)) < 1 / 2`. -/
theorem cor_limit_agnostic [IsProbabilityMeasure D] (hD : LabelConsistent D)
    (hint : ∀ m : ℕ, 1 ≤ m →
      Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m))
    (hSubexp : Filter.Tendsto
      (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D m) / m) Filter.atTop (nhds 0))
    {pStar : List Bool} (hpStar : IsTotalProg pStar)
    (hBayes : IsBayesPredictor D (evalProgBool pStar)) (hL : popError D pStar < 1 / 2) :
    popError D pStar = bayesError D ∧
      Filter.limsup (fun m : ℕ ↦ ruleError D (mdlProgram (m := m))) Filter.atTop ≤
        ellAg (popError D pStar) ∧ ellAg (popError D pStar) < 1 / 2 :=
  ⟨by rw [popError_def, hBayes.popErrorFn_eq_bayesError],
    cor_limit_agnostic_for_prog hD hint hSubexp hpStar hL⟩

/-- **Repaired second part of Corollary `\ref{cor:limit}`** (`paper_results.tex:72-74`): under
random label noise `Y | X = pStar(X) ⊕ Ber(LStar)` and subexponential quenched prefix length,
`lim_{m → ∞} L_D(MDL) = ellSamp LStar = 2 * LStar * (1 - LStar)`. -/
theorem cor_limit_random_label_noise [IsProbabilityMeasure D] (hD : LabelConsistent D)
    (hint : ∀ m : ℕ, 1 ≤ m →
      Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m))
    (hSubexp : Filter.Tendsto
      (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D m) / m) Filter.atTop (nhds 0))
    {pStar : List Bool} (hpStar : IsTotalProg pStar) {LStar : ℝ}
    (hNoise : HasRandomLabelNoise D (evalProgBool pStar) LStar) :
    Filter.Tendsto (fun m : ℕ ↦ ruleError D (mdlProgram (m := m))) Filter.atTop
      (nhds (ellSamp LStar)) := by
  let B : ℕ → ℝ := fun m ↦
    ((pStar.length : ℝ) + Real.logb 2 ((m : ℝ) * quenchedPrefixLen D m) + 1) / m
  have hB : Filter.Tendsto B Filter.atTop (nhds 0) :=
    tendsto_rate_zero_of_subexp (pStar.length : ℝ) hSubexp
  have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (LStar * B m)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun m : ℕ ↦ LStar * B m) Filter.atTop (nhds 0) := by
      simpa using hB.const_mul LStar
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
  have hbound : Filter.Tendsto (fun m : ℕ ↦ C_rln * (B m + Real.sqrt (LStar * B m)))
      Filter.atTop (nhds 0) := by simpa using (hB.add hsqrt).const_mul C_rln
  have hnorm : Filter.Tendsto (fun m : ℕ ↦ ‖ruleError D (mdlProgram (m := m)) - ellSamp LStar‖)
      Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ by
        rw [Real.norm_eq_abs]; exact random_label_noise_main hD hpStar hNoise hm (hint m hm))
      hbound
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add_const (ellSamp LStar)

end AsymptoticCorollaries

/-! ### 4. Two-Regime Mixture Tightness (`paper_tightness.tex:12`) -/

section TwoRegimeTightness

/-- **Strict interior two-regime error parameterization** (`paper_tightness.tex:12`): for any
`0 < LStar` and `LStar ≤ LTarget ≤ ellSamp LStar`, there exist `α ∈ (0, 1]` and `β ∈ (0, 1 / 2]`
with Bayes error `α * β = LStar` and posterior-sampling error `2 * α * β * (1 - β) = LTarget`. -/
theorem exists_two_regime_error_params_pos {LStar LTarget : ℝ} (hL0 : 0 < LStar)
    (hlow : LStar ≤ LTarget) (hhigh : LTarget ≤ ellSamp LStar) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, ∃ β ∈ Set.Ioc (0 : ℝ) (1 / 2),
      α * β = LStar ∧ 2 * α * β * (1 - β) = LTarget := by
  rw [ellSamp_def] at hhigh
  have h2L : 0 < 2 * LStar := by positivity
  let β : ℝ := 1 - LTarget / (2 * LStar)
  have hβ_ge : LStar ≤ β := by
    dsimp [β]; linarith [(div_le_iff₀ h2L).2 (by linarith : LTarget ≤ (1 - LStar) * (2 * LStar))]
  have hβ_pos : 0 < β := lt_of_lt_of_le hL0 hβ_ge
  have hβ_half : β ≤ 1 / 2 := by
    dsimp [β]; linarith [(le_div_iff₀ h2L).2 (by linarith : 1 / 2 * (2 * LStar) ≤ LTarget)]
  let α : ℝ := LStar / β
  have hαβ : α * β = LStar := div_mul_cancel₀ LStar hβ_pos.ne'
  refine ⟨α, ⟨div_pos hL0 hβ_pos, (div_le_one hβ_pos).2 hβ_ge⟩, β, ⟨hβ_pos, hβ_half⟩, hαβ, ?_⟩
  rw [show 2 * α * β * (1 - β) = 2 * (α * β) * (1 - β) by ring, hαβ]
  dsimp [β]; field_simp [h2L.ne']; ring

/-- **Full two-regime error parameterization** (`paper_tightness.tex:12`): whenever
`LStar ≤ LTarget` and `LTarget ≤ ellSamp LStar`, necessarily `LStar ∈ [0, 1 / 2]` and there exist
`α ∈ (0, 1]` and `β ∈ [0, 1 / 2]` satisfying `α * β = LStar` and `2 * α * β * (1 - β) = LTarget`. -/
theorem exists_two_regime_error_params {LStar LTarget : ℝ}
    (hlow : LStar ≤ LTarget) (hhigh : LTarget ≤ ellSamp LStar) :
    LStar ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ∃ α ∈ Set.Ioc (0 : ℝ) 1, ∃ β ∈ Set.Icc (0 : ℝ) (1 / 2),
        α * β = LStar ∧ 2 * α * β * (1 - β) = LTarget := by
  have hquad : 2 * LStar ^ 2 ≤ LStar := by rw [ellSamp_def] at hhigh; nlinarith
  have hL0 : 0 ≤ LStar := by nlinarith [sq_nonneg LStar]
  have hLhalf : LStar ≤ 1 / 2 := by by_contra hgt; push Not at hgt; nlinarith
  refine ⟨⟨hL0, hLhalf⟩, ?_⟩
  rcases hL0.eq_or_lt with rfl | hLpos
  · have hT : LTarget = 0 := by rw [ellSamp_def] at hhigh; linarith
    subst hT; exact ⟨1, ⟨zero_lt_one, le_rfl⟩, 0, ⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩
  · rcases exists_two_regime_error_params_pos hLpos hlow hhigh with ⟨α, hα, β, ⟨hβ0, hβ1⟩, h1, h2⟩
    exact ⟨α, hα, β, ⟨hβ0.le, hβ1⟩, h1, h2⟩

end TwoRegimeTightness

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Uniform fair-coin product measure `(Ber(1/2))^⊗ℕ` on infinite bit sequences `ℕ → Bool`. -/
noncomputable def uniformBitSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
lemma uniformBitSeqMeasure_def : uniformBitSeqMeasure = Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by rfl

/-- `uniformBitSeqMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureUniformBitSeqMeasure :
    IsProbabilityMeasure uniformBitSeqMeasure := by rw [uniformBitSeqMeasure_def]; infer_instance

private lemma fairBernoulli_singleton (bit : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) {bit} = 1 / 2 := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  cases bit
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton false) Bool.false_ne_true.symm rfl]
    norm_num [ENNReal.ofReal_div_of_pos]
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) rfl Bool.false_ne_true]; norm_num [ENNReal.ofReal_div_of_pos]

/-- Cylinder evaluation: `uniformBitSeqMeasure` assigns mass `(1 / 2) ^ b` to every length-`b`
prefix cylinder `{x | ∀ i : Fin b, x i = w i}`. -/
theorem uniformBitSeqMeasure_cylinder {b : ℕ} (w : Fin b → Bool) :
    uniformBitSeqMeasure {x : ℕ → Bool | ∀ i : Fin b, x i = w i} = (1 / 2 : ℝ≥0∞) ^ b := by
  let t : ℕ → Set Bool := fun k ↦ if hk : k < b then {w ⟨k, hk⟩} else Set.univ
  have hset : {x : ℕ → Bool | ∀ i : Fin b, x i = w i} = Set.pi (Finset.range b) t := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    refine ⟨fun hx k hk ↦ ?_, fun hx ⟨k, hk⟩ ↦ ?_⟩
    · rw [dite_eq_left_of_eq_true (eq_true hk)]; exact hx ⟨k, hk⟩
    · have hxk := hx k hk; rwa [dite_eq_left_of_eq_true (eq_true hk)] at hxk
  rw [hset, uniformBitSeqMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  have hterm : ∀ k ∈ Finset.range b,
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) (t k) = 1 / 2 := by
    intro k hk; dsimp only [t]
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp hk)), fairBernoulli_singleton]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- Every singleton `{x}` has `uniformBitSeqMeasure` zero (non-atomicity). -/
theorem uniformBitSeqMeasure_singleton (x : ℕ → Bool) : uniformBitSeqMeasure {x} = 0 := by
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) (Filter.Eventually.of_forall fun b ↦ ?_)) bot_le
  have hsub : ({x} : Set (ℕ → Bool)) ⊆ {y : ℕ → Bool | ∀ i : Fin b, y i = x i} :=
    fun _ hy _ ↦ by rw [Set.mem_singleton_iff.mp hy]
  exact (measure_mono hsub).trans_eq (uniformBitSeqMeasure_cylinder fun i : Fin b ↦ x i)

private lemma measurableSet_prefixBits_eq (b : ℕ) :
    MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits b q.1 = prefixBits b q.2} := by
  rw [show {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits b q.1 = prefixBits b q.2} =
      ⋂ i : Fin b, ((fun q : (ℕ → Bool) × (ℕ → Bool) ↦ q.1 i.1) ⁻¹' {true} ∩
          (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ q.2 i.1) ⁻¹' {true}) ∪
        ((fun q : (ℕ → Bool) × (ℕ → Bool) ↦ q.1 i.1) ⁻¹' {false} ∩
          (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ q.2 i.1) ⁻¹' {false}) by
    ext q; simp only [Set.mem_ofPred_eq, prefixBits_def, List.ofFn_inj, funext_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall_congr' fun i ↦ by cases q.1 i.1 <;> cases q.2 i.1 <;> decide]
  exact MeasurableSet.iInter fun i ↦
    ((((measurable_pi_apply i.1).comp measurable_fst) (measurableSet_singleton true)).inter
      (((measurable_pi_apply i.1).comp measurable_snd) (measurableSet_singleton true))).union
    ((((measurable_pi_apply i.1).comp measurable_fst) (measurableSet_singleton false)).inter
      (((measurable_pi_apply i.1).comp measurable_snd) (measurableSet_singleton false)))

/-- Prefix collision probability under two independent draws from `uniformBitSeqMeasure`:
`P(X[:b] = X'[:b]) = (1 / 2) ^ b`. -/
theorem prod_uniformBitSeqMeasure_prefixBits_eq (b : ℕ) :
    (uniformBitSeqMeasure.prod uniformBitSeqMeasure)
      {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits b q.1 = prefixBits b q.2} = (1 / 2 : ℝ≥0∞) ^ b := by
  rw [Measure.prod_apply (measurableSet_prefixBits_eq b)]
  have hslice : ∀ x : ℕ → Bool, uniformBitSeqMeasure {y | prefixBits b x = prefixBits b y} =
      (1 / 2 : ℝ≥0∞) ^ b := fun x ↦ by
    rw [show {y : ℕ → Bool | prefixBits b x = prefixBits b y} = {y | ∀ i : Fin b, y i = x i} by
      ext y; simp [prefixBits_def, List.ofFn_inj, funext_iff, eq_comm]]
    exact uniformBitSeqMeasure_cylinder fun i : Fin b ↦ x i
  simp_rw [Set.preimage_ofPred_eq, hslice]; simp

/-- Diagonal collision probability under `uniformBitSeqMeasure.prod uniformBitSeqMeasure` is `0`. -/
theorem prod_uniformBitSeqMeasure_diag :
    (uniformBitSeqMeasure.prod uniformBitSeqMeasure) {q | q.1 = q.2} = 0 := by
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) (Filter.Eventually.of_forall fun b ↦ ?_)) bot_le
  refine (measure_mono fun q hq ↦ ?_).trans_eq (prod_uniformBitSeqMeasure_prefixBits_eq b)
  dsimp only [Set.mem_ofPred_eq] at hq ⊢; rw [hq]

/-- Concrete total oracle program reading the first oracle bit `x 0`. -/
noncomputable def firstBitProg : List Bool :=
  encodeCompactProg (ofComputablePrefixFn (Primrec.list_head?.to_comp.comp Computable.snd)) []
lemma firstBitProg_def : firstBitProg = encodeCompactProg
    (ofComputablePrefixFn (Primrec.list_head?.to_comp.comp Computable.snd)) [] := by rfl
@[simp] lemma firstBitProg_mem_validOracleProg : firstBitProg ∈ ValidOracleProg := by
  rw [firstBitProg_def]; exact encodeCompactProg_mem_validOracleProg _ _

/-- `firstBitProg` halts with `Part.some (x 0)` on every oracle `x : ℕ → Bool`. -/
@[simp] theorem evalOracleProg_firstBitProg (x : ℕ → Bool) :
    evalOracleProg firstBitProg x = Part.some (x 0) := by
  rw [firstBitProg_def, evalOracleProg_encodeCompactProg_ofComputablePrefixFn, Part.eq_some_iff]
  have hdom : (Nat.rfindOpt fun s ↦ (prefixBits s x).head?).Dom :=
    Nat.rfindOpt_dom.mpr ⟨1, x 0, by simp [prefixBits_def]⟩
  refine ⟨hdom, ?_⟩
  rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨_ | k, hs⟩
  · simp [prefixBits_def] at hs
  · exact Option.some.inj (hs.symm.trans (by simp [prefixBits_def]))

/-- `firstBitProg` is a total valid oracle program. -/
theorem isTotalProg_firstBitProg : IsTotalProg firstBitProg :=
  ⟨firstBitProg_mem_validOracleProg, fun x ↦ by simp⟩

/-- Boolean evaluation of `firstBitProg` equals the first input bit `x 0`. -/
@[simp] theorem evalProgBool_firstBitProg (x : ℕ → Bool) : evalProgBool firstBitProg x = x 0 :=
  evalProgBool_eq_some (evalOracleProg_firstBitProg x)

/-- Concrete non-atomic noisy source distribution on `(ℕ → Bool) × Bool` with uniform bit-sequence
marginal `X ~ uniformBitSeqMeasure` and noisy label `Y = evalProgBool pStar X ⊕ Ber(LStar)`. -/
noncomputable def noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) : Measure ((ℕ → Bool) × Bool) :=
  (uniformBitSeqMeasure.prod (ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hL⟩)).map
    (fun p ↦ (p.1, xor (evalProgBool pStar p.1) p.2))
lemma noisyUniformSource_def (pStar : List Bool) (LStar : ℝ) (hL : LStar ∈ Set.Icc (0 : ℝ) 1) :
    noisyUniformSource pStar LStar hL =
      (uniformBitSeqMeasure.prod (ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hL⟩)).map
        (fun p ↦ (p.1, xor (evalProgBool pStar p.1) p.2)) := by rfl

private lemma measurable_noisyMap (pStar : List Bool) :
    Measurable fun p : (ℕ → Bool) × Bool ↦ (p.1, xor (evalProgBool pStar p.1) p.2) :=
  measurable_fst.prodMk ((Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2
    ).comp (((measurable_evalProgBool pStar).comp measurable_fst).prodMk measurable_snd))

/-- `noisyUniformSource` is a probability measure on `(ℕ → Bool) × Bool`. -/
instance instIsProbabilityMeasureNoisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (noisyUniformSource pStar LStar hL) :=
  ⟨by rw [noisyUniformSource_def, Measure.map_apply (measurable_noisyMap pStar) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The input marginal of `noisyUniformSource` is `uniformBitSeqMeasure`. -/
@[simp] theorem fst_noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) :
    (noisyUniformSource pStar LStar hL).fst = uniformBitSeqMeasure := by
  rw [Measure.fst, noisyUniformSource_def,
    Measure.map_map measurable_fst (measurable_noisyMap pStar)]; exact Measure.fst_prod

/-- `noisyUniformSource` has a non-atomic input marginal. -/
theorem nonAtomicMarginal_noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) : NonAtomicMarginal (noisyUniformSource pStar LStar hL) := by
  rw [nonAtomicMarginal_def, fst_noisyUniformSource]; exact prod_uniformBitSeqMeasure_diag

/-- `noisyUniformSource` satisfies label consistency. -/
theorem labelConsistent_noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) : LabelConsistent (noisyUniformSource pStar LStar hL) :=
  (nonAtomicMarginal_noisyUniformSource pStar LStar hL).labelConsistent

/-- `noisyUniformSource` satisfies `HasRandomLabelNoise` with ground truth `evalProgBool pStar` and
noise level `LStar`. -/
theorem hasRandomLabelNoise_noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) :
    HasRandomLabelNoise (noisyUniformSource pStar LStar hL) (evalProgBool pStar) LStar :=
  (hasRandomLabelNoise_def _ _ _).mpr ⟨hL, measurable_evalProgBool pStar, by
    rw [fst_noisyUniformSource, noisyUniformSource_def]⟩

/-- Population error of `pStar` under `noisyUniformSource pStar LStar hL` is `LStar`. -/
@[simp] theorem popError_noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) : popError (noisyUniformSource pStar LStar hL) pStar = LStar :=
  by rw [popError_def, (hasRandomLabelNoise_noisyUniformSource pStar LStar hL).popErrorFn_hStar]

/-- When `LStar ≤ 1 / 2`, `evalProgBool pStar` is Bayes-optimal for `noisyUniformSource`. -/
theorem isBayesPredictor_noisyUniformSource (pStar : List Bool) (LStar : ℝ)
    (hL : LStar ∈ Set.Icc (0 : ℝ) 1) (hLhalf : LStar ≤ 1 / 2) :
    IsBayesPredictor (noisyUniformSource pStar LStar hL) (evalProgBool pStar) :=
  (hasRandomLabelNoise_noisyUniformSource pStar LStar hL).isBayesPredictor hLhalf

/-- Tail bound on `disambigPrefixLen` for any distribution `D` with uniform bit-sequence marginal
(`paper_results.tex:90`): `P(b(S) > b) ≤ m^2 * (1 / 2)^b`. -/
theorem measure_disambigPrefixLen_gt_le [IsProbabilityMeasure D]
    (hfst : D.fst = uniformBitSeqMeasure) (m b : ℕ) :
    (iidSampleMeasure D m) {S : Fin m → (ℕ → Bool) × Bool | b < disambigPrefixLen S} ≤
      ((m ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ b := by
  classical
  let E : Fin m × Fin m → Set (Fin m → (ℕ → Bool) × Bool) := fun q ↦
    if q.1 = q.2 then ∅ else {S | prefixBits b (S q.1).1 = prefixBits b (S q.2).1}
  have hsub : {S : Fin m → (ℕ → Bool) × Bool | b < disambigPrefixLen S} ⊆
      ⋃ q ∈ (Finset.univ : Finset (Fin m × Fin m)), E q := fun S hS ↦ by
    have hndis : ¬Disambiguates S b := fun hdis ↦ Nat.not_lt.mpr (disambigPrefixLen_le hdis) hS
    rw [disambiguates_iff] at hndis; push Not at hndis; rcases hndis with ⟨i, j, hpref, hne⟩
    exact Set.mem_biUnion (Finset.mem_univ (i, j))
      (by simp [E, show i ≠ j from fun h ↦ hne (by rw [h]), hpref])
  have hterm : ∀ q : Fin m × Fin m, (iidSampleMeasure D m) (E q) ≤ (1 / 2 : ℝ≥0∞) ^ b := by
    rintro ⟨i, j⟩; by_cases hij : i = j
    · simp [E, hij]
    · simp only [E, hij, ↓reduceIte]
      have hpair : MeasurePreserving (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i, S j))
          (iidSampleMeasure D m) (D.prod D) := by
        rw [iidSampleMeasure_def]; exact TauCeti.measurePreserving_eval_pair (fun _ ↦ D) hij
      have hmeas_E : MeasurableSet {q : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) |
          prefixBits b q.1.1 = prefixBits b q.2.1} :=
        (measurable_fst.prodMap measurable_fst) (measurableSet_prefixBits_eq b)
      rw [show {S : Fin m → (ℕ → Bool) × Bool | prefixBits b (S i).1 = prefixBits b (S j).1} =
            (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i, S j)) ⁻¹'
              {q | prefixBits b q.1.1 = prefixBits b q.2.1} from rfl,
        hpair.measure_preimage hmeas_E.nullMeasurableSet,
        show {q : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) | prefixBits b q.1.1 =
            prefixBits b q.2.1} = (Prod.map Prod.fst Prod.fst) ⁻¹'
              {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits b q.1 = prefixBits b q.2} from rfl,
        ← Measure.map_apply (measurable_fst.prodMap measurable_fst) (measurableSet_prefixBits_eq b),
        ← Measure.map_prod_map D D measurable_fst measurable_fst, ← Measure.fst, hfst,
        prod_uniformBitSeqMeasure_prefixBits_eq b]
  exact ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        sq]))

private lemma lintegral_disambigPrefixLen_le [IsProbabilityMeasure D]
    (hfst : D.fst = uniformBitSeqMeasure) (m : ℕ) :
    ∫⁻ S, (disambigPrefixLen S : ℝ≥0∞) ∂(iidSampleMeasure D m) ≤ 2 * ((m ^ 2 : ℕ) : ℝ≥0∞) := by
  let P := iidSampleMeasure D m
  let ind : ℕ → (Fin m → (ℕ → Bool) × Bool) → ℝ≥0∞ := fun b S ↦
    {T | b < disambigPrefixLen T}.indicator 1 S
  have hmeas_b : ∀ b : ℕ, MeasurableSet {T : Fin m → (ℕ → Bool) × Bool | b < disambigPrefixLen T} :=
    fun b ↦ measurable_disambigPrefixLen (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi b))
  have hind_meas : ∀ b : ℕ, AEMeasurable (ind b) P :=
    fun b ↦ (measurable_const.indicator (hmeas_b b)).aemeasurable
  have hpoint : ∀ S : Fin m → (ℕ → Bool) × Bool,
      (disambigPrefixLen S : ℝ≥0∞) = ∑' b : ℕ, ind b S := fun S ↦ by
    rw [tsum_eq_sum (s := Finset.range (disambigPrefixLen S)) fun b hb ↦ by
      simp [ind, Set.indicator_of_notMem, Finset.mem_range.not.mp hb]]
    have hmem : ∀ b ∈ Finset.range (disambigPrefixLen S), ind b S = 1 :=
      fun b hb ↦ by simp [ind, Finset.mem_range.mp hb]
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, Finset.card_range, nsmul_one]
  calc ∫⁻ S, (disambigPrefixLen S : ℝ≥0∞) ∂P
      = ∑' b : ℕ, ∫⁻ S, ind b S ∂P := by rw [lintegral_congr hpoint, lintegral_tsum hind_meas]
    _ = ∑' b : ℕ, P {S | b < disambigPrefixLen S} :=
          tsum_congr fun b ↦ lintegral_indicator_one (hmeas_b b)
    _ ≤ ∑' b : ℕ, ((m ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ b :=
          tsum_le_tsum fun b ↦ measure_disambigPrefixLen_gt_le hfst m b
    _ = 2 * ((m ^ 2 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_left]; simp only [one_div]; rw [ENNReal.tsum_geometric_two, mul_comm]

/-- Integrability of `(disambigPrefixLen S : ℝ)` and quadratic expectation bound `E[b(S)] ≤ 2 m^2`
for any distribution `D` with uniform bit-sequence marginal. -/
theorem integrable_disambigPrefixLen_of_fst_uniform [IsProbabilityMeasure D]
    (hfst : D.fst = uniformBitSeqMeasure) (m : ℕ) :
    Integrable (fun S ↦ (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m) ∧
      ∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m) ≤ 2 * (m : ℝ) ^ 2 := by
  have hmeas : Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦ (disambigPrefixLen S : ℝ)) :=
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_disambigPrefixLen
  have hlint := lintegral_disambigPrefixLen_le hfst m
  have hfin : ∫⁻ S, ‖(disambigPrefixLen S : ℝ)‖ₑ ∂(iidSampleMeasure D m) < ∞ := by
    rw [lintegral_congr fun S ↦
      (by simp : ‖(disambigPrefixLen S : ℝ)‖ₑ = (disambigPrefixLen S : ℝ≥0∞))]
    exact hlint.trans_lt (ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_ne_top _).lt_top)
  refine ⟨⟨hmeas.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    hmeas.aestronglyMeasurable, lintegral_congr fun S ↦ ENNReal.ofReal_natCast _]
  simpa [ENNReal.toReal_mul, Nat.cast_pow] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) hlint

/-- Integrability of `log₂(disambigPrefixLen S)` for any distribution `D` with uniform bit-sequence
marginal. -/
theorem integrable_logb_disambigPrefixLen_of_fst_uniform [IsProbabilityMeasure D]
    (hfst : D.fst = uniformBitSeqMeasure) (m : ℕ) :
    Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m) := by
  have hmeas := (Measurable.of_discrete : Measurable fun n : ℕ ↦ Real.logb 2 (n : ℝ)).comp
    (measurable_disambigPrefixLen (m := m))
  refine (integrable_disambigPrefixLen_of_fst_uniform hfst m).1.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun S ↦ ?_)
  set n := disambigPrefixLen S; rw [Real.norm_of_nonneg (logb_two_natCast_nonneg' n)]
  rcases n.eq_zero_or_pos with h0 | hn
  · simp [h0]
  · have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn) hpow
    rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hle

/-- Subexponential quenched prefix length `log₂(b̄(m)) / m → 0` for any distribution `D` with
uniform bit-sequence marginal (`paper_results.tex:90`). -/
theorem tendsto_logb_quenchedPrefixLen_div_of_fst_uniform [IsProbabilityMeasure D]
    (hfst : D.fst = uniformBitSeqMeasure) :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D m) / m) Filter.atTop (nhds 0) := by
  have hna : NonAtomicMarginal D := by
    rw [nonAtomicMarginal_def, hfst]; exact prod_uniformBitSeqMeasure_diag
  have hub : Filter.Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) + 2 * (Real.logb 2 (m : ℝ) / m))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_logb_two_div_self_atTop.const_mul 2)
  refine squeeze_zero' ((Filter.eventually_ge_atTop 1).mono fun m _ ↦
    div_nonneg (logb_quenchedPrefixLen_nonneg D m) (Nat.cast_nonneg m))
    ((Filter.eventually_ge_atTop 2).mono fun m hm ↦ ?_) hub
  obtain ⟨hint_m, hexp_le⟩ := integrable_disambigPrefixLen_of_fst_uniform hfst m
  have hae1 := ae_one_le_disambigPrefixLen_of_nonAtomicMarginal hna hm
  have hexp_ge1 : 1 ≤ ∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m) := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const (1 : ℝ)) hint_m
      (hae1.mono fun _ hS ↦ by dsimp only; exact_mod_cast hS)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog_ub : Real.logb 2 (quenchedPrefixLen D m) ≤ 1 + 2 * Real.logb 2 (m : ℝ) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le zero_lt_one hexp_ge1) hexp_le
    have hmul : Real.logb 2 (2 * (m : ℝ) ^ 2) = 1 + 2 * Real.logb 2 (m : ℝ) := by
      rw [Real.logb_mul (by norm_num) (pow_ne_zero 2 hm_pos.ne'),
        Real.logb_self_eq_one (by norm_num), ← Real.rpow_natCast,
        Real.logb_rpow_eq_mul_logb_of_pos hm_pos]; push_cast; ring
    exact (logb_quenchedPrefixLen_le_logb_expectation hae1 hint_m).trans (hle.trans_eq hmul)
  exact (div_le_div_of_nonneg_right hlog_ub hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])

/-- **Intended-domain joint non-vacuity witness** on the concrete non-atomic noisy distribution
`D₀ = noisyUniformSource firstBitProg (1 / 4) (by norm_num)` over `(ℕ → Bool) × Bool`:
simultaneously verifies every hypothesis of `agnostic_main`, `random_label_noise_main`,
`cor_limit_agnostic`, and `cor_limit_random_label_noise`, and establishes exact convergence of the
expected MDL error to `ellSamp (1 / 4) = 3 / 8`. -/
theorem joint_nonvacuity_noisyUniform :
    let D₀ := noisyUniformSource firstBitProg (1 / 4) (by norm_num)
    NonAtomicMarginal D₀ ∧ LabelConsistent D₀ ∧ IsTotalProg firstBitProg ∧
      HasRandomLabelNoise D₀ (evalProgBool firstBitProg) (1 / 4) ∧
      IsBayesPredictor D₀ (evalProgBool firstBitProg) ∧
      popError D₀ firstBitProg = 1 / 4 ∧ popError D₀ firstBitProg < 1 / 2 ∧
      (∀ m : ℕ, Integrable (fun S ↦ (disambigPrefixLen S : ℝ)) (iidSampleMeasure D₀ m)) ∧
      (∀ m : ℕ,
        Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D₀ m)) ∧
      Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D₀ m) / m) Filter.atTop (nhds 0) ∧
      Filter.limsup (fun m : ℕ ↦ ruleError D₀ (mdlProgram (m := m))) Filter.atTop ≤ ellAg (1 / 4) ∧
      ellAg (1 / 4) < 1 / 2 ∧
      Filter.Tendsto (fun m : ℕ ↦ ruleError D₀ (mdlProgram (m := m)))
        Filter.atTop (nhds (3 / 8)) := by
  intro D₀
  have hfst : D₀.fst = uniformBitSeqMeasure := fst_noisyUniformSource _ _ _
  have hlc : LabelConsistent D₀ := labelConsistent_noisyUniformSource _ _ _
  have htot : IsTotalProg firstBitProg := isTotalProg_firstBitProg
  have hnoise := hasRandomLabelNoise_noisyUniformSource firstBitProg (1 / 4) (by norm_num)
  have hbayes := hnoise.isBayesPredictor (by norm_num)
  have hpop : popError D₀ firstBitProg = 1 / 4 := popError_noisyUniformSource _ _ _
  have hlt : popError D₀ firstBitProg < 1 / 2 := by rw [hpop]; norm_num
  have hint_log (m : ℕ) := integrable_logb_disambigPrefixLen_of_fst_uniform hfst m
  have hsub := tendsto_logb_quenchedPrefixLen_div_of_fst_uniform hfst
  obtain ⟨_, hlimsup, hag_lt⟩ := cor_limit_agnostic hlc (fun m _ ↦ hint_log m) hsub htot hbayes hlt
  rw [hpop] at hlimsup hag_lt
  have hrln := cor_limit_random_label_noise hlc (fun m _ ↦ hint_log m) hsub htot hnoise
  rw [show ellSamp (1 / 4 : ℝ) = 3 / 8 by rw [ellSamp_def]; norm_num] at hrln
  exact ⟨nonAtomicMarginal_noisyUniformSource _ _ _, hlc, htot, hnoise, hbayes, hpop, hlt,
    fun m ↦ (integrable_disambigPrefixLen_of_fst_uniform hfst m).1, hint_log, hsub, hlimsup,
    hag_lt, hrln⟩

end NonVacuityWitnesses

end Papers.arxiv_2302_07263

end
