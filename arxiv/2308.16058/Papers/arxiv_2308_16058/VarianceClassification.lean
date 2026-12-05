module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Youn Ahn, Himchan Jeong, Yang Lu, Mario
   V. Wüthrich, "A Classification of Observation-Driven State-Space Count Models for Panel
   Data", arXiv:2308.16058 (v1), https://arxiv.org/abs/2308.16058. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GammaBetaThinning.AffineCountStationarity
public import PaperLib.Probability.GammaBetaThinning.AffineLaplacePGF
public import Papers.arxiv_2308_16058.Moments

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Variance Classification, Asymptotic Strong Stationarity, and EWMA Structure

Classification of variance regimes for the extended Harvey--Fernandes observation-driven
state-space count model of Jae Youn Ahn, Himchan Jeong, Yang Lu, and Mario V. Wüthrich,
*A Classification of Observation-Driven State-Space Count Models for Panel Data*
(`arXiv:2308.16058v1`):

1. **Explosive variance in the HF model** (`hf_variance_theta_step`,
   `hf_variance_theta_strictMono`, `hf_rateFilt_le_max`, `hf_variance_theta_tendsto_atTop`,
   `hf_variance_Y_tendsto_atTop`, `hf_variance_Y_strictMono_of_monotone`), together with
   counterexamples to two unguarded proof/statement claims (`errata_hf_beta_upper_bound`,
   `errata_hf_variance_Y_not_monotone`).
2. **Converging variance and asymptotic strong stationarity**
   (`converging_tendsto_jointLaw_tvDist`, `converging_tendsto_cond_tvDist`,
   `converging_tendsto_condDistrib_tvDist`, `converging_stationaryMarginalLaw_nondegenerate`,
   `converging_tendsto_variance_theta`, `converging_tendsto_variance_Y`,
   `lemma_converging_stationarity`), proved unconditionally under standard Lean axioms via
   `PaperLib.Probability.GammaBetaThinning.AffineCountStationarity`.
3. **Decreasing variance** (`decreasing_variance_theta_step`,
   `decreasing_variance_theta_strictAnti`, `decreasing_variance_theta_tendsto_zero`,
   `decreasing_variance_Y_tendsto_lam`, `decreasing_variance_Y_strictAnti_of_antitone`) and
   counterexample under mere boundedness of exposures (`errata_decreasing_variance_Y_not_antitone`).
4. **Constant variance and CLAR(1) specification** (`constant_variance_iff`,
   `clar_condExp_iff_ratio`, `clar_constant_variance_iff_qStarStar_eq`,
   `clarConstantVarianceRates`, `clarConstantVarianceRates_constant_variance`).
5. **Bounded variance** (`bounded_rateFilt_bounds`, `bounded_variance_theta`,
   `bounded_variance_Y`, `bddAbove_variance_Y`).
6. **EWMA predictive mean representation** (`shapeFilt_ewma`, `shapePred_ewma`,
   `condExp_Y_pred_ewma`).

## Main declarations

- `Papers.arxiv_2308_16058.hf_rateFilt_le_max`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.hf_variance_theta_step`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.hf_variance_theta_strictMono`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.hf_variance_theta_tendsto_atTop`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.hf_variance_Y_tendsto_atTop`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.hf_variance_Y_strictMono_of_monotone`,
  `Papers.arxiv_2308_16058.errata_hf_beta_upper_bound`,
  `Papers.arxiv_2308_16058.errata_hf_variance_Y_not_monotone`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.converging_tendsto_jointLaw_tvDist`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.converging_tendsto_cond_tvDist`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.converging_tendsto_condDistrib_tvDist`,
  `Papers.arxiv_2308_16058.converging_stationaryMarginalLaw_nondegenerate`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.converging_tendsto_variance_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.converging_tendsto_variance_Y`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.lemma_converging_stationarity`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.decreasing_variance_theta_step`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.decreasing_variance_theta_strictAnti`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.decreasing_variance_theta_tendsto_zero`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.decreasing_variance_Y_tendsto_lam`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.decreasing_variance_Y_strictAnti_of_antitone`,
  `Papers.arxiv_2308_16058.errata_decreasing_variance_Y_not_antitone`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.constant_variance_iff`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.clar_condExp_iff_ratio`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.clar_constant_variance_iff_qStarStar_eq`,
  `Papers.arxiv_2308_16058.clarConstantVarianceRates`,
  `Papers.arxiv_2308_16058.clarConstantVarianceRates_constant_variance`.
- `Papers.arxiv_2308_16058.bounded_rateFilt_bounds`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.bounded_variance_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.bounded_variance_Y`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.bddAbove_variance_Y`.
- `Papers.arxiv_2308_16058.shapeFilt_ewma`,
  `Papers.arxiv_2308_16058.shapePred_ewma`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condExp_Y_pred_ewma`.

## Source correspondence

- `main.tex` (`arXiv:2308.16058v1`), Section 3 & Appendix A.2--A.4:
  - Lemma 3 (`\label{lem.5}`), `\eqref{eq.14}`, `\eqref{eq.15}`:
    `hf_variance_theta_step`, `hf_variance_theta_strictMono`, `hf_rateFilt_le_max`,
    `hf_variance_theta_tendsto_atTop`, `hf_variance_Y_tendsto_atTop`,
    `hf_variance_Y_strictMono_of_monotone`.
  - Lemma 4 (`\label{lemma zzz}`), `\eqref{asymptoticallystationary}`,
    `\eqref{lambdaalsoconstant}`, `\eqref{param converging}`:
    `converging_tendsto_jointLaw_tvDist`, `converging_tendsto_cond_tvDist`,
    `converging_tendsto_condDistrib_tvDist`, `converging_stationaryMarginalLaw_nondegenerate`,
    `converging_tendsto_variance_theta`, `converging_tendsto_variance_Y`,
    `lemma_converging_stationarity`.
  - Lemma 5 (`\label{lem.3}`), `\eqref{condition2}`, `\eqref{varianceisdecreasing}`:
    `decreasing_variance_theta_step`, `decreasing_variance_theta_strictAnti`,
    `decreasing_variance_theta_tendsto_zero`, `decreasing_variance_Y_tendsto_lam`,
    `decreasing_variance_Y_strictAnti_of_antitone`.
  - Lemma 6 (`\label{constantvariance}`), `\eqref{eq.sta.1}`, `\eqref{eq.up.1}`, `\eqref{eq.24}`,
    `\eqref{eq.up.3}`: `constant_variance_iff`, `clar_condExp_iff_ratio`,
    `clar_constant_variance_iff_qStarStar_eq`, `clarConstantVarianceRates`,
    `clarConstantVarianceRates_constant_variance`.
  - Lemma 7 (`\label{lmm5bis}`): `bounded_rateFilt_bounds`, `bounded_variance_theta`,
    `bounded_variance_Y`, `bddAbove_variance_Y`.
  - EWMA predictive mean remarks (`main.tex:474,510,614`): `shapeFilt_ewma`, `shapePred_ewma`,
    `condExp_Y_pred_ewma`.

## Formalization notes

Documents three statement/proof discrepancies in `arXiv:2308.16058v1` (see
`README.md#formalization-notes`):
1. `main.tex:951` (Appendix A.2): the upper bound $\beta_t \le M / (1 - q)$ omits the initial
   value $\beta_1$; the sharp bound is $\max(\beta_1, M / (1 - q))$ (`hf_rateFilt_le_max`,
   counterexample `errata_hf_beta_upper_bound`).
2. `main.tex:466` (Lemma 3): under bounded oscillating exposures $(\lambda_t)$, $\mathrm{Var}(Y_t)$
   diverges to $\infty$ but need not be monotone increasing (`errata_hf_variance_Y_not_monotone`);
   strict monotonicity holds when $(\lambda_t)$ is nondecreasing
   (`hf_variance_Y_strictMono_of_monotone`).
3. `main.tex:538` (Section 3.4): under mere boundedness of $(\lambda_t)$, $\mathrm{Var}(Y_t)$ need
   not be decreasing (`errata_decreasing_variance_Y_not_antitone`); strict decreasingness holds
   when $(\lambda_t)$ is nonincreasing (`decreasing_variance_Y_strictAnti_of_antitone`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2308_16058

/-! ### 1. HF model: explosive variance -/

section HFExplosive

/-- Sharp uniform upper bound on the filtering rate $\beta_{t+1}$ when $q_t^{\ast\ast} = q \in
(0, 1)$ and $\lambda_t \le M$: $\beta_{t+1} \le \max(\beta_1, M / (1 - q))$ for all $t \ge 0$,
holding regardless of missing observations. -/
theorem hf_rateFilt_le_max {R : ThinningRates} {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hq2 : ∀ t, R.qStarStar t = q) (hM : ∀ t, R.lam t ≤ M) (t : ℕ) :
    rateFilt R t ≤ max (rateFilt R 0) (M / (1 - q)) := by
  have hM0 : 0 < M := (R.lam_pos 0).trans_le (hM 0)
  refine le_max_of_contracting_affine_rec hq0.le hq1 (fun n ↦ ?_) t
  rw [rateFilt_def, ratePred_succ, hq2 n]
  split_ifs
  · linarith [hM (n + 1)]
  · linarith

/-- Uniform lower and upper bounds on the filtering rate $\beta_{t+1}$ when
$q_t^{\ast\ast} = q \in (0, 1)$, all counts are observed, and $m \le \lambda_t \le M$. -/
theorem bounded_rateFilt_bounds {R : ThinningRates} {q m M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hq2 : ∀ t, R.qStarStar t = q) (hobs : ∀ t, R.observed t = true)
    (hlo : ∀ t, m ≤ R.lam t) (hhi : ∀ t, R.lam t ≤ M) (t : ℕ) :
    min (rateFilt R 0) (m / (1 - q)) ≤ rateFilt R t ∧
      rateFilt R t ≤ max (rateFilt R 0) (M / (1 - q)) := by
  refine ⟨?_, hf_rateFilt_le_max hq0 hq1 hq2 hhi t⟩
  set L : ℝ := min (rateFilt R 0) (m / (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hLm : L * (1 - q) ≤ m := (le_div_iff₀ h1q).mp (min_le_right _ _)
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
    rw [rateFilt_succ_of_observed R (hobs (n + 1)), hq2 n]
    have hmul : q * L ≤ q * rateFilt R n := mul_le_mul_of_nonneg_left ih hq0.le
    linarith [hlo (n + 1)]

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- One-step variance increment in the Harvey--Fernandes model ($q_t^\ast = q_t^{\ast\ast} = q \in
(0, 1)$): $\mathrm{Var}(\Theta_{t+1}) - \mathrm{Var}(\Theta_t) = (1 / q - 1) / \beta_t > 0$. -/
theorem hf_variance_theta_step (hM : ExtendedHFProcess R P Y Θ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : ∀ t, R.qStar t = q) (hq2 : ∀ t, R.qStarStar t = q) (t : ℕ) :
    variance (Θ (t + 1)) P - variance (Θ t) P = (1 / q - 1) * (1 / rateFilt R t) := by
  rw [hM.variance_theta_succ_eq_shapeFilt t, hM.variance_theta_eq_shapeFilt t,
    hq1 t, hq2 t, div_self hq0.ne', one_pow, one_mul]
  have hβ : rateFilt R t ≠ 0 := (rateFilt_pos R t).ne'
  field_simp [hq0.ne', hβ]
  ring

/-- Strict monotonicity of the latent state variance $(\mathrm{Var}(\Theta_t))_{t \ge 0}$ in the
Harvey--Fernandes model ($q_t^\ast = q_t^{\ast\ast} = q \in (0, 1)$). -/
theorem hf_variance_theta_strictMono (hM : ExtendedHFProcess R P Y Θ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hqs : ∀ t, R.qStar t = q) (hqss : ∀ t, R.qStarStar t = q) :
    StrictMono (fun t ↦ variance (Θ t) P) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  have hstep := hM.hf_variance_theta_step hq0 hqs hqss t
  have hqinv : 0 < 1 / q - 1 := by
    rw [sub_pos, one_lt_div hq0]; exact hq1
  have hpos : 0 < (1 / q - 1) * (1 / rateFilt R t) :=
    mul_pos hqinv (one_div_pos.mpr (rateFilt_pos R t))
  linarith

/-- Divergence of the latent state variance $\mathrm{Var}(\Theta_t) \to +\infty$ in the
Harvey--Fernandes model whenever $(\lambda_t)$ is bounded above. -/
theorem hf_variance_theta_tendsto_atTop (hM : ExtendedHFProcess R P Y Θ) {q M : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hqs : ∀ t, R.qStar t = q) (hqss : ∀ t, R.qStarStar t = q)
    (hhi : ∀ t, R.lam t ≤ M) :
    Tendsto (fun t ↦ variance (Θ t) P) atTop atTop := by
  set B : ℝ := max (rateFilt R 0) (M / (1 - q))
  have hB : 0 < B := (rateFilt_pos R 0).trans_le (le_max_left _ _)
  set δ : ℝ := (1 / q - 1) * (1 / B)
  have hδ : 0 < δ := by
    have hqinv : 0 < 1 / q - 1 := by rw [sub_pos, one_lt_div hq0]; exact hq1
    exact mul_pos hqinv (one_div_pos.mpr hB)
  have hlin : ∀ t : ℕ, variance (Θ 0) P + (t : ℝ) * δ ≤ variance (Θ t) P := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      have hstep := hM.hf_variance_theta_step hq0 hqs hqss n
      have hβle : rateFilt R n ≤ B := hf_rateFilt_le_max hq0 hq1 hqss hhi n
      have hinv : 1 / B ≤ 1 / rateFilt R n :=
        one_div_le_one_div_of_le (rateFilt_pos R n) hβle
      have hqinv : 0 ≤ 1 / q - 1 := by
        rw [sub_nonneg, one_le_div hq0]; exact hq1.le
      have hδle : δ ≤ (1 / q - 1) * (1 / rateFilt R n) :=
        mul_le_mul_of_nonneg_left hinv hqinv
      push_cast
      linarith
  refine tendsto_atTop_mono hlin ?_
  exact tendsto_atTop_add_const_left atTop (variance (Θ 0) P)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)

/-- Divergence of the count variance $\mathrm{Var}(Y_t) \to +\infty$ in the Harvey--Fernandes
model whenever $(\lambda_t)$ is bounded both below and above by positive constants. -/
theorem hf_variance_Y_tendsto_atTop (hM : ExtendedHFProcess R P Y Θ) {q m M : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m)
    (hqs : ∀ t, R.qStar t = q) (hqss : ∀ t, R.qStarStar t = q)
    (hlo : ∀ t, m ≤ R.lam t) (hhi : ∀ t, R.lam t ≤ M) :
    Tendsto (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) atTop atTop := by
  have hbound : ∀ t, m ^ 2 * variance (Θ t) P ≤ variance (fun ω ↦ (Y t ω : ℝ)) P := fun t ↦ by
    rw [hM.variance_Y_eq t]
    have hsq : m ^ 2 ≤ (R.lam t) ^ 2 := by nlinarith [hlo t, hm]
    have hmul : m ^ 2 * variance (Θ t) P ≤ (R.lam t) ^ 2 * variance (Θ t) P :=
      mul_le_mul_of_nonneg_right hsq (variance_nonneg _ _)
    linarith [R.lam_pos t]
  refine tendsto_atTop_mono hbound ?_
  exact (hM.hf_variance_theta_tendsto_atTop hq0 hq1 hqs hqss hhi).const_mul_atTop (sq_pos_of_pos hm)

/-- Strict monotonicity of $(\mathrm{Var}(Y_t))_{t \ge 0}$ in the Harvey--Fernandes model when
the exogenous exposure sequence $(\lambda_t)$ is nondecreasing. -/
theorem hf_variance_Y_strictMono_of_monotone (hM : ExtendedHFProcess R P Y Θ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hqs : ∀ t, R.qStar t = q) (hqss : ∀ t, R.qStarStar t = q)
    (hmono : Monotone R.lam) :
    StrictMono (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rw [hM.variance_Y_eq t, hM.variance_Y_eq (t + 1)]
  have hlam : R.lam t ≤ R.lam (t + 1) := hmono (Nat.le_succ t)
  have hvar : variance (Θ t) P < variance (Θ (t + 1)) P :=
    hM.hf_variance_theta_strictMono hq0 hq1 hqs hqss (Nat.lt_succ_self t)
  have hsq : (R.lam t) ^ 2 ≤ (R.lam (t + 1)) ^ 2 := by nlinarith [R.lam_pos t, hlam]
  have hmul : (R.lam t) ^ 2 * variance (Θ t) P < (R.lam (t + 1)) ^ 2 * variance (Θ (t + 1)) P :=
    calc (R.lam t) ^ 2 * variance (Θ t) P
        < (R.lam t) ^ 2 * variance (Θ (t + 1)) P :=
          mul_lt_mul_of_pos_left hvar (sq_pos_of_pos (R.lam_pos t))
      _ ≤ (R.lam (t + 1)) ^ 2 * variance (Θ (t + 1)) P :=
          mul_le_mul_of_nonneg_right hsq (variance_nonneg _ _)
  linarith

end ExtendedHFProcess

/-- Counterexample showing that in the HF rate recursion $\beta_{t+1} = q \beta_t + \lambda_{t+1}$
with $\lambda_t \le M$, the unguarded bound $\beta_t \le M / (1 - q)$ fails whenever
$\beta_1 = \beta_0 + \lambda_1 > M / (1 - q)$ (here $\beta_0 = 3$, $\lambda_t = 1$, $q = 1/2$,
giving $\beta_1 = 4 > 2 = M / (1 - q)$). -/
theorem errata_hf_beta_upper_bound :
    ∃ R : ThinningRates,
      (∀ t, R.qStar t = 1 / 2) ∧ (∀ t, R.qStarStar t = 1 / 2) ∧
      (∀ t, R.observed t = true) ∧ (∀ t, R.lam t ≤ 1) ∧
      1 / (1 - (1 / 2 : ℝ)) < rateFilt R 0 := by
  let R : ThinningRates :=
    { β₀ := 3
      β₀_pos := by norm_num
      lam := fun _ ↦ 1
      lam_pos := fun _ ↦ by norm_num
      qStar := fun _ ↦ 1 / 2
      qStarStar := fun _ ↦ 1 / 2
      qStar_nonneg := fun _ ↦ by norm_num
      qStar_le_qStarStar := fun _ ↦ le_rfl
      qStarStar_le_one := fun _ ↦ by norm_num
      qStarStar_pos := fun _ ↦ by norm_num }
  refine ⟨R, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, ?_⟩
  rw [rateFilt_zero_of_observed R rfl]
  change 1 / (1 - (1 / 2 : ℝ)) < (3 : ℝ) + 1
  norm_num

/-- Counterexample parameters for the HF model with bounded oscillating exposures
$\lambda_0 = 10$, $\lambda_{t+1} = 1$, $\beta_0 = 1$, $q = 1/2$. -/
def hfOscillatingRates : ThinningRates where
  β₀ := 1
  β₀_pos := by norm_num
  lam := fun t ↦ if t = 0 then 10 else 1
  lam_pos := fun t ↦ by split_ifs <;> norm_num
  qStar := fun _ ↦ 1 / 2
  qStarStar := fun _ ↦ 1 / 2
  qStar_nonneg := fun _ ↦ by norm_num
  qStar_le_qStarStar := fun _ ↦ le_rfl
  qStarStar_le_one := fun _ ↦ by norm_num
  qStarStar_pos := fun _ ↦ by norm_num

/-- Counterexample showing that in the HF model with bounded positive exposures
($1 \le \lambda_t \le 10$), $\mathrm{Var}(Y_t)$ need not be monotone increasing: for every
extended HF process with `hfOscillatingRates`, $\mathrm{Var}(Y_1) = 23/11 < 110 =
\mathrm{Var}(Y_0)$. -/
theorem errata_hf_variance_Y_not_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess hfOscillatingRates P Y Θ) :
    (∀ t, (1 : ℝ) ≤ hfOscillatingRates.lam t ∧ hfOscillatingRates.lam t ≤ 10) ∧
      variance (fun ω ↦ (Y 1 ω : ℝ)) P < variance (fun ω ↦ (Y 0 ω : ℝ)) P := by
  refine ⟨fun t ↦ by
    change 1 ≤ (if t = 0 then (10 : ℝ) else 1) ∧ (if t = 0 then (10 : ℝ) else 1) ≤ 10
    split_ifs <;> norm_num, ?_⟩
  have hV0 : variance (Θ 0) P = 1 := by
    rw [hM.variance_theta_zero]; change 1 / (1 : ℝ) = 1; norm_num
  have hβ0 : rateFilt hfOscillatingRates 0 = 11 := by
    rw [rateFilt_zero_of_observed hfOscillatingRates rfl]
    change (1 : ℝ) + 10 = 11; norm_num
  have hV1 : variance (Θ 1) P = 12 / 11 := by
    have hstep := hM.hf_variance_theta_step (q := 1 / 2) (by norm_num)
      (fun _ ↦ rfl) (fun _ ↦ rfl) 0
    rw [hV0, hβ0] at hstep
    linarith
  rw [hM.variance_Y_eq 0, hM.variance_Y_eq 1, hV0, hV1]
  change (1 : ℝ) + 1 ^ 2 * (12 / 11) < 10 + 10 ^ 2 * 1
  norm_num

end HFExplosive

/-! ### 2. Converging variance and asymptotic strong stationarity -/

section ConvergingStationarity

/-- Non-degeneracy of the stationary marginal count distribution for $p, q \in (0, 1)$ and
$\lambda > 0$: its atom at $0$ lies strictly in $(0, 1)$. -/
theorem converging_stationaryMarginalLaw_nondegenerate {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    stationaryMarginalLaw p q lam {0} ∈ Set.Ioo (0 : ℝ≥0∞) 1 := by
  obtain ⟨hpos, hlt⟩ := stationaryMarginalLaw_singleton_zero_mem_Ioo hp0 hp1 hq0 hq1 hlam
  obtain ⟨h0, htop⟩ := ENNReal.toReal_pos_iff.mp hpos
  refine ⟨h0, ?_⟩
  rw [← ENNReal.toReal_lt_toReal htop.ne ENNReal.one_ne_top, ENNReal.toReal_one]
  exact hlt

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- Helper packaging the hypotheses needed to invoke `AffineCountStationarity` on an extended
Harvey--Fernandes process with constant parameters $q_t^\ast = pq$, $q_t^{\ast\ast} = q$,
$\lambda_t = \lambda$, and all observations observed. -/
private theorem converging_chain_hypotheses (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) :
    (∀ n, rateFilt R (n + 1) = q * rateFilt R n + lam) ∧
    Adapted (obsFiltration Y hM.measurable_Y R.observed) Y ∧
    StronglyMeasurable[obsFiltration Y hM.measurable_Y R.observed 0] (shapeFilt R Y 0) ∧
    (∀ᵐ ω ∂P, 0 ≤ shapeFilt R Y 0 ω) ∧
    (∀ t ω, shapeFilt R Y (t + 1) ω =
      p * q * shapeFilt R Y t ω + q * (1 - p) * rateFilt R t + (Y (t + 1) ω : ℝ)) ∧
    (∀ t, ∀ᵐ ω ∂P, predictiveCountKernel R Y (t + 1) ω =
      TauCeti.Probability.negativeBinomialMeasure
        (p * q * shapeFilt R Y t ω + q * (1 - p) * rateFilt R t)
        (q * rateFilt R t / (q * rateFilt R t + lam))) := by
  refine ⟨fun n ↦ ?_, fun s ↦ ?_, stronglyMeasurable_shapeFilt R Y 0,
    Eventually.of_forall fun ω ↦ (shapeFilt_pos R Y 0 ω).le, fun t ω ↦ ?_, fun t ↦ ?_⟩
  · rw [rateFilt_succ_of_observed R (hobs (n + 1)), hqss n, hlam (n + 1)]
  · refine measurable_iff_comap_le.mpr ?_
    have hs := hobs s
    exact (show MeasurableSpace.comap (Y s) inferInstance =
      (if R.observed s then MeasurableSpace.comap (Y s) inferInstance else ⊥) by
        rw [hs]; simp only [↓reduceIte]).trans_le
      (le_iSup₂ (f := fun j (_ : j ≤ s) ↦
        if R.observed j then MeasurableSpace.comap (Y j) inferInstance else ⊥) s le_rfl)
  · rw [shapeFilt_succ_of_observed R Y (hobs (t + 1)) ω, hqs t, hqss t]
    ring
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [predictiveCountKernel_apply, shapePred_succ, ratePred_succ, hqs t, hqss t, hlam (t + 1)]
    congr 1; ring

/-- Unconditional total-variation convergence of every $k$-dimensional block
$(Y_{t+1}, \dots, Y_{t+k})$ to `stationaryJointLaw p q lam k` when $q_t^\ast = pq$,
$q_t^{\ast\ast} = q$, $\lambda_t = \lambda$ ($p, q \in (0, 1)$, $\lambda > 0$), and all
observations are observed. -/
theorem converging_tendsto_jointLaw_tvDist (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) (k : ℕ) :
    Tendsto
      (fun t ↦ tvDist (P.map (fun ω (j : Fin k) ↦ Y (t + 1 + j.1) ω))
        (stationaryJointLaw p q lam k))
      atTop (𝓝 0) := by
  obtain ⟨hβ, hY_adapt, hα0_sm, hα0_nn, hα_rec, hκ_eq⟩ :=
    hM.converging_chain_hypotheses hqs hqss hlam hobs
  have : ∀ t, @IsMarkovKernel Ω ℕ (obsFiltration Y hM.measurable_Y R.observed t) inferInstance
      (predictiveCountKernel R Y (t + 1)) :=
    fun t ↦ instIsMarkovKernelPredictiveCountKernel R Y (t + 1)
  exact tendsto_jointLaw_tvDist_stationaryJointLaw
    (ℱ := obsFiltration Y hM.measurable_Y R.observed)
    (κ := fun t ↦ predictiveCountKernel R Y (t + 1))
    hp0 hp1 hq0 hq1 hlam_pos (rateFilt_pos R 0) hβ hY_adapt hα0_sm hα0_nn hα_rec
    (fun t ↦ hM.condDistrib_Y_pred (t + 1)) hκ_eq k

/-- Conditional total-variation convergence of $Y_{t+1+h}$ given any positive-probability event
$A \in \mathcal{F}_t$ to `stationaryMarginalLaw p q lam`. -/
theorem converging_tendsto_cond_tvDist (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) (t : ℕ)
    {A : Set Ω} (hA : MeasurableSet[obsSigma Y R.observed t] A) (hPA : P A ≠ 0) :
    Tendsto (fun h ↦ tvDist ((P[|A]).map (Y (t + 1 + h))) (stationaryMarginalLaw p q lam))
      atTop (𝓝 0) := by
  obtain ⟨hβ, hY_adapt, hα0_sm, hα0_nn, hα_rec, hκ_eq⟩ :=
    hM.converging_chain_hypotheses hqs hqss hlam hobs
  have : ∀ s, @IsMarkovKernel Ω ℕ (obsFiltration Y hM.measurable_Y R.observed s) inferInstance
      (predictiveCountKernel R Y (s + 1)) :=
    fun s ↦ instIsMarkovKernelPredictiveCountKernel R Y (s + 1)
  exact tendsto_cond_tvDist_stationaryMarginalLaw
    (ℱ := obsFiltration Y hM.measurable_Y R.observed)
    (κ := fun s ↦ predictiveCountKernel R Y (s + 1))
    hp0 hp1 hq0 hq1 hlam_pos (rateFilt_pos R 0) hβ hY_adapt hα0_sm hα0_nn hα_rec
    (fun s ↦ hM.condDistrib_Y_pred (s + 1)) hκ_eq t hA hPA

/-- Total-variation convergence of the regular conditional distribution of $Y_{t+1+h}$ given
$Y_t = y$ to the non-degenerate stationary marginal distribution `stationaryMarginalLaw p q lam`
for every $t, y \in \mathbb{N}$. -/
theorem converging_tendsto_condDistrib_tvDist (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) (t y : ℕ) :
    Tendsto
      (fun h ↦ tvDist (condDistrib (Y (t + 1 + h)) (Y t) P y) (stationaryMarginalLaw p q lam))
      atTop (𝓝 0) := by
  obtain ⟨hβ, hY_adapt, hα0_sm, hα0_nn, hα_rec, hκ_eq⟩ :=
    hM.converging_chain_hypotheses hqs hqss hlam hobs
  have hPy : P {ω | Y t ω = y} ≠ 0 := (hM.measure_Y_singleton_pos t y).ne'
  have : ∀ s, @IsMarkovKernel Ω ℕ (obsFiltration Y hM.measurable_Y R.observed s) inferInstance
      (predictiveCountKernel R Y (s + 1)) :=
    fun s ↦ instIsMarkovKernelPredictiveCountKernel R Y (s + 1)
  exact tendsto_condDistrib_tvDist_stationaryMarginalLaw
    (ℱ := obsFiltration Y hM.measurable_Y R.observed)
    (κ := fun s ↦ predictiveCountKernel R Y (s + 1))
    hp0 hp1 hq0 hq1 hlam_pos (rateFilt_pos R 0) hβ hY_adapt hα0_sm hα0_nn hα_rec
    (fun s ↦ hM.condDistrib_Y_pred (s + 1)) hκ_eq t y hPy

/-- Explicit convergence of the latent state variance in the converging-variance regime:
$\mathrm{Var}(\Theta_t) \to (1 - q)(1 - p^2 q) / (q \lambda (1 - p^2)) > 0$. -/
theorem converging_tendsto_variance_theta (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) :
    Tendsto (fun t ↦ variance (Θ t) P) atTop
      (𝓝 ((1 - q) * (1 - p ^ 2 * q) / (q * lam * (1 - p ^ 2)))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have hβ_rec : ∀ n, rateFilt R (n + 1) = q * rateFilt R n + lam := fun n ↦ by
    rw [rateFilt_succ_of_observed R (hobs (n + 1)), hqss n, hlam (n + 1)]
  have hβ_lim : Tendsto (rateFilt R) atTop (𝓝 (lam / (1 - q))) :=
    tendsto_linear_decay_add hq0.le hq1 hβ_rec
  have hβ_lim_ne : lam / (1 - q) ≠ 0 := (div_pos hlam_pos h1q).ne'
  have hβ1_lim : Tendsto (fun n ↦ rateFilt R (n + 1)) atTop (𝓝 (lam / (1 - q))) :=
    hβ_lim.comp (tendsto_add_atTop_nat 1)
  let c : ℕ → ℝ := fun n ↦
    lam / (rateFilt R (n + 1)) ^ 2 + lam ^ 2 / (q * rateFilt R n * (rateFilt R (n + 1)) ^ 2)
  have hc_lim : Tendsto c atTop (𝓝 ((1 - q) ^ 2 / (q * lam))) := by
    have h1 : Tendsto (fun n ↦ lam / (rateFilt R (n + 1)) ^ 2) atTop
        (𝓝 (lam / (lam / (1 - q)) ^ 2)) :=
      tendsto_const_nhds.div (hβ1_lim.pow 2) (pow_ne_zero 2 hβ_lim_ne)
    have h2 : Tendsto (fun n ↦ lam ^ 2 / (q * rateFilt R n * (rateFilt R (n + 1)) ^ 2)) atTop
        (𝓝 (lam ^ 2 / (q * (lam / (1 - q)) * (lam / (1 - q)) ^ 2))) :=
      tendsto_const_nhds.div
        ((tendsto_const_nhds.mul hβ_lim).mul (hβ1_lim.pow 2))
        (mul_ne_zero (mul_ne_zero hq0.ne' hβ_lim_ne) (pow_ne_zero 2 hβ_lim_ne))
    have hsum := h1.add h2
    have hval : lam / (lam / (1 - q)) ^ 2 +
        lam ^ 2 / (q * (lam / (1 - q)) * (lam / (1 - q)) ^ 2) =
        (1 - q) ^ 2 / (q * lam) := by
      field_simp [hlam_pos.ne', h1q.ne', hq0.ne']
      ring
    rwa [hval] at hsum
  have hv_rec : ∀ n,
      variance (fun ω ↦ shapeFilt R Y (n + 1) ω / rateFilt R (n + 1)) P =
        p ^ 2 * variance (fun ω ↦ shapeFilt R Y n ω / rateFilt R n) P + c n := fun n ↦ by
    rw [hM.variance_shapeFilt_div_rateFilt_succ (hobs (n + 1)), hqs n, hqss n, hlam (n + 1),
      mul_div_cancel_right₀ p hq0.ne', add_assoc]
  have hv_lim : Tendsto (fun t ↦ variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P) atTop
      (𝓝 ((1 - q) ^ 2 / (q * lam) / (1 - p ^ 2))) :=
    tendsto_of_contracting_affine_rec (sq_nonneg p) (by nlinarith) hv_rec hc_lim
  have hinv_lim : Tendsto (fun t ↦ 1 / rateFilt R t) atTop (𝓝 (1 / (lam / (1 - q)))) :=
    tendsto_const_nhds.div hβ_lim hβ_lim_ne
  have hcomb := hinv_lim.add hv_lim
  have hlim_eq : 1 / (lam / (1 - q)) + (1 - q) ^ 2 / (q * lam) / (1 - p ^ 2) =
      (1 - q) * (1 - p ^ 2 * q) / (q * lam * (1 - p ^ 2)) := by
    field_simp [hlam_pos.ne', h1q.ne', hq0.ne', h1p2.ne']
    ring
  rw [hlim_eq] at hcomb
  simpa only [← hM.variance_theta_eq_shapeFilt] using hcomb

/-- Explicit convergence of the count variance in the converging-variance regime:
$\mathrm{Var}(Y_t) \to \lambda + \lambda (1 - q)(1 - p^2 q) / (q (1 - p^2)) > 0$. -/
theorem converging_tendsto_variance_Y (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) :
    Tendsto (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) atTop
      (𝓝 (lam + lam * (1 - q) * (1 - p ^ 2 * q) / (q * (1 - p ^ 2)))) := by
  have hΘ := hM.converging_tendsto_variance_theta hp0 hp1 hq0 hq1 hlam_pos hqs hqss hlam hobs
  have hY_eq : (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) =
      fun t ↦ lam + lam ^ 2 * variance (Θ t) P := by
    ext t; rw [hM.variance_Y_eq t, hlam t]
  rw [hY_eq]
  have hlim := (tendsto_const_nhds (x := lam)).add (hΘ.const_mul (lam ^ 2))
  have h1p2 : 1 - p ^ 2 ≠ 0 := by nlinarith
  have hval : lam + lam ^ 2 * ((1 - q) * (1 - p ^ 2 * q) / (q * lam * (1 - p ^ 2))) =
      lam + lam * (1 - q) * (1 - p ^ 2 * q) / (q * (1 - p ^ 2)) := by
    field_simp [hlam_pos.ne', hq0.ne', h1p2]
  rwa [hval] at hlim

/-- Bundled asymptotic strong stationarity and variance convergence theorem for the
time-invariant specification $q_t^\ast = pq$, $q_t^{\ast\ast} = q$, $\lambda_t = \lambda$
($p, q \in (0, 1)$, $\lambda > 0$): total-variation convergence of joint block laws and
regular conditional distributions to a non-degenerate stationary limit, together with explicit
convergence of $\mathrm{Var}(\Theta_t)$ and $\mathrm{Var}(Y_t)$ to positive limits. -/
theorem lemma_converging_stationarity (hM : ExtendedHFProcess R P Y Θ) {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hlam : ∀ t, R.lam t = lam) (hobs : ∀ t, R.observed t = true) :
    (∀ k, Tendsto
      (fun t ↦ tvDist (P.map (fun ω (j : Fin k) ↦ Y (t + 1 + j.1) ω))
        (stationaryJointLaw p q lam k))
      atTop (𝓝 0)) ∧
    (∀ t y, Tendsto
      (fun h ↦ tvDist (condDistrib (Y (t + 1 + h)) (Y t) P y) (stationaryMarginalLaw p q lam))
      atTop (𝓝 0)) ∧
    stationaryMarginalLaw p q lam {0} ∈ Set.Ioo (0 : ℝ≥0∞) 1 ∧
    Tendsto (fun t ↦ variance (Θ t) P) atTop
      (𝓝 ((1 - q) * (1 - p ^ 2 * q) / (q * lam * (1 - p ^ 2)))) ∧
    Tendsto (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) atTop
      (𝓝 (lam + lam * (1 - q) * (1 - p ^ 2 * q) / (q * (1 - p ^ 2)))) :=
  ⟨hM.converging_tendsto_jointLaw_tvDist hp0 hp1 hq0 hq1 hlam_pos hqs hqss hlam hobs,
    hM.converging_tendsto_condDistrib_tvDist hp0 hp1 hq0 hq1 hlam_pos hqs hqss hlam hobs,
    converging_stationaryMarginalLaw_nondegenerate hp0 hp1 hq0 hq1 hlam_pos,
    hM.converging_tendsto_variance_theta hp0 hp1 hq0 hq1 hlam_pos hqs hqss hlam hobs,
    hM.converging_tendsto_variance_Y hp0 hp1 hq0 hq1 hlam_pos hqs hqss hlam hobs⟩

end ExtendedHFProcess

end ConvergingStationarity

/-! ### 3. Decreasing variance -/

section DecreasingVariance

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- One-step variance decrement when $q_t^\ast = p \in [0, 1)$ and $q_t^{\ast\ast} = 1$:
$\mathrm{Var}(\Theta_{t+1}) - \mathrm{Var}(\Theta_t) = (p^2 - 1) \mathrm{Var}(\alpha_t /
\beta_t)$. -/
theorem decreasing_variance_theta_step (hM : ExtendedHFProcess R P Y Θ) {p : ℝ}
    (hqs : ∀ t, R.qStar t = p) (hqss : ∀ t, R.qStarStar t = 1) (t : ℕ) :
    variance (Θ (t + 1)) P - variance (Θ t) P =
      (p ^ 2 - 1) * variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P := by
  rw [hM.variance_theta_succ_eq_shapeFilt t, hM.variance_theta_eq_shapeFilt t,
    hqs t, hqss t, one_mul, div_one]
  ring

/-- Strict monotonicity (decreasingness) of $(\mathrm{Var}(\Theta_t))_{t \ge 0}$ when
$q_t^\ast = p \in [0, 1)$, $q_t^{\ast\ast} = 1$, and all observations are observed. -/
theorem decreasing_variance_theta_strictAnti (hM : ExtendedHFProcess R P Y Θ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hqs : ∀ t, R.qStar t = p) (hqss : ∀ t, R.qStarStar t = 1)
    (hobs : ∀ t, R.observed t = true) :
    StrictAnti (fun t ↦ variance (Θ t) P) := by
  refine strictAnti_nat_of_succ_lt fun t ↦ ?_
  have hstep := hM.decreasing_variance_theta_step hqs hqss t
  have hp2 : p ^ 2 - 1 < 0 := by nlinarith
  have hvar : 0 < variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P :=
    hM.variance_shapeFilt_div_rateFilt_pos (hobs t)
  nlinarith

/-- Convergence of the latent state variance $\mathrm{Var}(\Theta_t) \to 0$ when
$q_t^\ast = p \in [0, 1)$, $q_t^{\ast\ast} = 1$, all observations are observed, and exposures
are uniformly bounded below by $m > 0$. -/
theorem decreasing_variance_theta_tendsto_zero (hM : ExtendedHFProcess R P Y Θ) {p m : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hm : 0 < m)
    (hqs : ∀ t, R.qStar t = p) (hqss : ∀ t, R.qStarStar t = 1)
    (hobs : ∀ t, R.observed t = true) (hlo : ∀ t, m ≤ R.lam t) :
    Tendsto (fun t ↦ variance (Θ t) P) atTop (𝓝 0) := by
  have hanti : Antitone (fun t ↦ variance (Θ t) P) :=
    (hM.decreasing_variance_theta_strictAnti hp0 hp1 hqs hqss hobs).antitone
  have hbdd : BddBelow (Set.range fun t ↦ variance (Θ t) P) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact variance_nonneg _ _⟩
  set L : ℝ := ⨅ t, variance (Θ t) P
  have hL : Tendsto (fun t ↦ variance (Θ t) P) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun t ↦ variance (Θ (t + 1)) P - variance (Θ t) P) atTop (𝓝 0) := by
    simpa [sub_self] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hdiff_eq : (fun t ↦ variance (Θ (t + 1)) P - variance (Θ t) P) =
      fun t ↦ (p ^ 2 - 1) * variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P :=
    funext (hM.decreasing_variance_theta_step hqs hqss)
  rw [hdiff_eq] at hdiff
  have hp2_ne : p ^ 2 - 1 ≠ 0 := by nlinarith
  have hv_zero :
      Tendsto (fun t ↦ variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P) atTop (𝓝 0) := by
    have hmul := hdiff.const_mul (p ^ 2 - 1)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hp2_ne] using hmul
  have hβ_ge : ∀ t : ℕ, R.β₀ + ((t + 1 : ℕ) : ℝ) * m ≤ rateFilt R t := by
    intro t
    induction t with
    | zero =>
      rw [rateFilt_zero_of_observed R (hobs 0)]
      push_cast; linarith [hlo 0]
    | succ n ih =>
      rw [rateFilt_succ_of_observed R (hobs (n + 1)), hqss n, one_mul]
      push_cast at ih ⊢; linarith [hlo (n + 1)]
  have hβ_top : Tendsto (rateFilt R) atTop atTop := by
    refine tendsto_atTop_mono hβ_ge ?_
    exact tendsto_atTop_add_const_left atTop R.β₀
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hm)
  have hinv_zero : Tendsto (fun t ↦ 1 / rateFilt R t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hβ_top
  have hsum := hinv_zero.add hv_zero
  rw [add_zero] at hsum
  simpa only [← hM.variance_theta_eq_shapeFilt] using hsum

/-- Convergence of the count variance $\mathrm{Var}(Y_t) \to \lambda$ and strict decreasingness
in the decreasing-variance regime with constant exposure $\lambda_t = \lambda > 0$. -/
theorem decreasing_variance_Y_tendsto_lam (hM : ExtendedHFProcess R P Y Θ) {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hlam_pos : 0 < lam)
    (hqs : ∀ t, R.qStar t = p) (hqss : ∀ t, R.qStarStar t = 1)
    (hobs : ∀ t, R.observed t = true) (hlam : ∀ t, R.lam t = lam) :
    StrictAnti (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) ∧
      Tendsto (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) atTop (𝓝 lam) := by
  have hΘ_anti := hM.decreasing_variance_theta_strictAnti hp0 hp1 hqs hqss hobs
  have hΘ_zero := hM.decreasing_variance_theta_tendsto_zero hp0 hp1 hlam_pos hqs hqss hobs
    (fun t ↦ (hlam t).ge)
  refine ⟨strictAnti_nat_of_succ_lt fun t ↦ ?_, ?_⟩
  · rw [hM.variance_Y_eq t, hM.variance_Y_eq (t + 1), hlam t, hlam (t + 1)]
    have hlt := hΘ_anti (Nat.lt_succ_self t)
    nlinarith [sq_pos_of_pos hlam_pos]
  · have hY_eq : (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) =
        fun t ↦ lam + lam ^ 2 * variance (Θ t) P := by
      ext t; rw [hM.variance_Y_eq t, hlam t]
    rw [hY_eq]
    simpa using tendsto_const_nhds.add (hΘ_zero.const_mul (lam ^ 2))

/-- Strict decreasingness of $(\mathrm{Var}(Y_t))_{t \ge 0}$ in the decreasing-variance regime
whenever the exogenous exposures $(\lambda_t)$ are nonincreasing. -/
theorem decreasing_variance_Y_strictAnti_of_antitone (hM : ExtendedHFProcess R P Y Θ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hqs : ∀ t, R.qStar t = p) (hqss : ∀ t, R.qStarStar t = 1)
    (hobs : ∀ t, R.observed t = true) (hanti : Antitone R.lam) :
    StrictAnti (fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) := by
  refine strictAnti_nat_of_succ_lt fun t ↦ ?_
  rw [hM.variance_Y_eq t, hM.variance_Y_eq (t + 1)]
  have hlam : R.lam (t + 1) ≤ R.lam t := hanti (Nat.le_succ t)
  have hvar : variance (Θ (t + 1)) P < variance (Θ t) P :=
    hM.decreasing_variance_theta_strictAnti hp0 hp1 hqs hqss hobs (Nat.lt_succ_self t)
  have hsq : (R.lam (t + 1)) ^ 2 ≤ (R.lam t) ^ 2 := by nlinarith [R.lam_pos (t + 1), hlam]
  have hmul : (R.lam (t + 1)) ^ 2 * variance (Θ (t + 1)) P < (R.lam t) ^ 2 * variance (Θ t) P :=
    calc (R.lam (t + 1)) ^ 2 * variance (Θ (t + 1)) P
        < (R.lam (t + 1)) ^ 2 * variance (Θ t) P :=
          mul_lt_mul_of_pos_left hvar (sq_pos_of_pos (R.lam_pos (t + 1)))
      _ ≤ (R.lam t) ^ 2 * variance (Θ t) P :=
          mul_le_mul_of_nonneg_right hsq (variance_nonneg _ _)
  linarith

end ExtendedHFProcess

/-- Counterexample parameters for the decreasing-variance regime ($p = 0$, $q_t^{\ast\ast} = 1$)
with bounded increasing exposures $\lambda_0 = 1$, $\lambda_{t+1} = 10$, $\beta_0 = 1$. -/
def decreasingOscillatingRates : ThinningRates where
  β₀ := 1
  β₀_pos := by norm_num
  lam := fun t ↦ if t = 0 then 1 else 10
  lam_pos := fun t ↦ by split_ifs <;> norm_num
  qStar := fun _ ↦ 0
  qStarStar := fun _ ↦ 1
  qStar_nonneg := fun _ ↦ le_rfl
  qStar_le_qStarStar := fun _ ↦ by norm_num
  qStarStar_le_one := fun _ ↦ le_rfl
  qStarStar_pos := fun _ ↦ by norm_num

/-- Counterexample showing that in the decreasing-variance regime ($q_t^\ast = p \in [0, 1)$,
$q_t^{\ast\ast} = 1$), mere boundedness of $(\lambda_t)$ does not imply decreasingness of
$\mathrm{Var}(Y_t)$: for every extended HF process with `decreasingOscillatingRates`,
$\mathrm{Var}(Y_0) = 2 < 60 = \mathrm{Var}(Y_1)$. -/
theorem errata_decreasing_variance_Y_not_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess decreasingOscillatingRates P Y Θ) :
    (∀ t, (1 : ℝ) ≤ decreasingOscillatingRates.lam t ∧ decreasingOscillatingRates.lam t ≤ 10) ∧
      variance (fun ω ↦ (Y 0 ω : ℝ)) P < variance (fun ω ↦ (Y 1 ω : ℝ)) P := by
  refine ⟨fun t ↦ by
    change 1 ≤ (if t = 0 then (1 : ℝ) else 10) ∧ (if t = 0 then (1 : ℝ) else 10) ≤ 10
    split_ifs <;> norm_num, ?_⟩
  have hV0 : variance (Θ 0) P = 1 := by
    rw [hM.variance_theta_zero]; change 1 / (1 : ℝ) = 1; norm_num
  have hβ0 : rateFilt decreasingOscillatingRates 0 = 2 := by
    rw [rateFilt_zero_of_observed decreasingOscillatingRates rfl]
    change (1 : ℝ) + 1 = 2; norm_num
  have hV1 : variance (Θ 1) P = 1 / 2 := by
    rw [hM.variance_theta_succ_eq_shapeFilt 0, hβ0]
    change 1 / ((1 : ℝ) * 2) + (0 / 1) ^ 2 * _ = 1 / 2
    norm_num
  rw [hM.variance_Y_eq 0, hM.variance_Y_eq 1, hV0, hV1]
  change (1 : ℝ) + 1 ^ 2 * 1 < 10 + 10 ^ 2 * (1 / 2)
  norm_num

end DecreasingVariance

/-! ### 4. Constant variance and CLAR(1) specification -/

section ConstantVariance

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- Necessary and sufficient algebraic condition for the latent state variance process
$(\mathrm{Var}(\Theta_t))_{t \ge 0}$ to be identically constant and equal to $1 / \beta_0$. -/
theorem constant_variance_iff (hM : ExtendedHFProcess R P Y Θ) :
    (∀ t, variance (Θ t) P = 1 / R.β₀) ↔
      ∀ t, 1 / (R.qStarStar t * rateFilt R t) +
          (R.qStar t / R.qStarStar t) ^ 2 * (1 / R.β₀ - 1 / rateFilt R t) = 1 / R.β₀ := by
  constructor
  · intro hconst t
    have ht := hM.variance_theta_eq_shapeFilt t
    have ht1 := hM.variance_theta_succ_eq_shapeFilt t
    rw [hconst t] at ht
    rw [hconst (t + 1)] at ht1
    have hvar : variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P =
        1 / R.β₀ - 1 / rateFilt R t := by linarith
    rw [hvar] at ht1
    exact ht1.symm
  · intro hcond t
    induction t with
    | zero => exact hM.variance_theta_zero
    | succ n ih =>
      have hn := hM.variance_theta_eq_shapeFilt n
      rw [ih] at hn
      have hvar : variance (fun ω ↦ shapeFilt R Y n ω / rateFilt R n) P =
          1 / R.β₀ - 1 / rateFilt R n := by linarith
      rw [hM.variance_theta_succ_eq_shapeFilt n, hvar, hcond n]

/-- Equivalence between the conditional linear autoregressive (CLAR(1)) predictive mean update
$P[\Theta_{t+1} \mid \mathcal{F}_t] = p P[\Theta_t \mid \mathcal{F}_t] + (1 - p)$ and the
thinning-parameter ratio $q_t^\ast / q_t^{\ast\ast} = p$ at an observed period $t$. -/
theorem clar_condExp_iff_ratio (hM : ExtendedHFProcess R P Y Θ) {p : ℝ} {t : ℕ}
    (hobs : R.observed t = true) :
    (P[Θ (t + 1) | obsSigma Y R.observed t] =ᵐ[P]
        fun ω ↦ p * P[Θ t | obsSigma Y R.observed t] ω + (1 - p)) ↔
      R.qStar t / R.qStarStar t = p := by
  constructor
  · intro hclar
    have hdiff : ∀ᵐ ω ∂P,
        (R.qStar t / R.qStarStar t - p) * (shapeFilt R Y t ω / rateFilt R t - 1) = 0 := by
      filter_upwards [hclar, hM.condExp_theta_pred t, hM.condExp_theta_filt t] with ω h1 h2 h3
      rw [h2, h3, shapePred_div_ratePred_succ] at h1
      linarith
    by_contra hne
    have hsub_ne : R.qStar t / R.qStarStar t - p ≠ 0 := sub_ne_zero.mpr hne
    have hae1 : (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hdiff] with ω hω
      rcases mul_eq_zero.mp hω with h0 | h0
      · exact absurd h0 hsub_ne
      · linarith
    have hv0 : variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P = 0 := by
      rw [variance_congr hae1, variance_eq_integral aemeasurable_const]
      simp
    exact (hM.variance_shapeFilt_div_rateFilt_pos hobs).ne' hv0
  · intro hrat
    filter_upwards [hM.condExp_theta_pred t, hM.condExp_theta_filt t] with ω h1 h2
    rw [h1, h2, shapePred_div_ratePred_succ, hrat]

/-- Under the CLAR(1) ratio constraint $q_t^\ast / q_t^{\ast\ast} = p \in (0, 1)$, constant
variance $\mathrm{Var}(\Theta_t) = 1 / \beta_0$ is equivalent to the explicit update
$q_t^{\ast\ast} = \beta_0 / (p^2 \beta_0 + (1 - p^2)\beta_t)$. -/
theorem clar_constant_variance_iff_qStarStar_eq (hM : ExtendedHFProcess R P Y Θ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hrat : ∀ t, R.qStar t / R.qStarStar t = p) :
    (∀ t, variance (Θ t) P = 1 / R.β₀) ↔
      ∀ t, R.qStarStar t = R.β₀ / (p ^ 2 * R.β₀ + (1 - p ^ 2) * rateFilt R t) := by
  rw [hM.constant_variance_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hrat t]
  have hβ0 : 0 < R.β₀ := R.β₀_pos
  have hβt : 0 < rateFilt R t := rateFilt_pos R t
  have hq : 0 < R.qStarStar t := R.qStarStar_pos t
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have hden : 0 < p ^ 2 * R.β₀ + (1 - p ^ 2) * rateFilt R t := by positivity
  constructor
  · intro h
    have hmul : (p ^ 2 * R.β₀ + (1 - p ^ 2) * rateFilt R t) * R.qStarStar t = R.β₀ := by
      field_simp [hq.ne', hβt.ne', hβ0.ne'] at h
      nlinarith
    exact eq_div_of_mul_eq hden.ne' (by linarith)
  · intro h
    rw [h]
    field_simp [hden.ne', hβ0.ne', hβt.ne']
    ring

end ExtendedHFProcess

/-- Recursive filtering rate sequence $(\beta_t)_{t \ge 0}$ for the constant-variance CLAR(1)
specification initialized at $\beta_0 = \beta_{\mathrm{init}} + \lambda_0$. -/
def clarRateSeq (β₀ : ℝ) (lam : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => β₀ + lam 0
  | t + 1 =>
      let βt := clarRateSeq β₀ lam p t
      (β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * βt)) * βt + lam (t + 1)

@[simp]
theorem clarRateSeq_zero (β₀ : ℝ) (lam : ℕ → ℝ) (p : ℝ) :
    clarRateSeq β₀ lam p 0 = β₀ + lam 0 := rfl

@[simp]
theorem clarRateSeq_succ (β₀ : ℝ) (lam : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    clarRateSeq β₀ lam p (t + 1) =
      (β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t)) * clarRateSeq β₀ lam p t +
        lam (t + 1) := rfl

/-- Strict lower bound $\beta_t > \beta_0$ for all $t \ge 0$ in the constant-variance CLAR(1)
rate recursion whenever $\beta_0 > 0$, $\lambda_t > 0$, and $p \in (0, 1)$. -/
theorem clarRateSeq_gt (β₀ : ℝ) (hβ₀ : 0 < β₀) (lam : ℕ → ℝ) (hlam : ∀ t, 0 < lam t)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) :
    β₀ < clarRateSeq β₀ lam p t := by
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  induction t with
  | zero => rw [clarRateSeq_zero]; linarith [hlam 0]
  | succ n ih =>
    rw [clarRateSeq_succ]
    have hβn : 0 < clarRateSeq β₀ lam p n := hβ₀.trans ih
    have hden : 0 < p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p n := by positivity
    have hnum : p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p n < clarRateSeq β₀ lam p n := by
      nlinarith [sq_pos_of_pos hp0]
    have hgt : β₀ < (β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p n)) *
        clarRateSeq β₀ lam p n := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
      exact mul_lt_mul_of_pos_left hnum hβ₀
    linarith [hlam (n + 1)]

/-- Constructive `ThinningRates` realizing the constant-variance CLAR(1) specification for any
$\beta_0 > 0$, positive exposures $(\lambda_t)$, and persistence parameter $p \in (0, 1)$,
satisfying $0 < q_t^\ast < q_t^{\ast\ast} < 1$ for all $t \ge 0$. -/
def clarConstantVarianceRates (β₀ : ℝ) (hβ₀ : 0 < β₀) (lam : ℕ → ℝ) (hlam : ∀ t, 0 < lam t)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ThinningRates where
  β₀ := β₀
  β₀_pos := hβ₀
  lam := lam
  lam_pos := hlam
  qStar := fun t ↦ p * (β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t))
  qStarStar := fun t ↦ β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t)
  qStar_nonneg := fun t ↦ by
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
    have hβt : 0 < clarRateSeq β₀ lam p t := hβ₀.trans (clarRateSeq_gt β₀ hβ₀ lam hlam p hp0 hp1 t)
    positivity
  qStar_le_qStarStar := fun t ↦ by
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
    have hβt : 0 < clarRateSeq β₀ lam p t := hβ₀.trans (clarRateSeq_gt β₀ hβ₀ lam hlam p hp0 hp1 t)
    have hqpos : 0 < β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t) := by positivity
    nlinarith
  qStarStar_le_one := fun t ↦ by
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
    have hgt := clarRateSeq_gt β₀ hβ₀ lam hlam p hp0 hp1 t
    have hden : 0 < p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t := by
      have hβt : 0 < clarRateSeq β₀ lam p t := hβ₀.trans hgt
      positivity
    rw [div_le_one hden]
    nlinarith
  qStarStar_pos := fun t ↦ by
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
    have hβt : 0 < clarRateSeq β₀ lam p t := hβ₀.trans (clarRateSeq_gt β₀ hβ₀ lam hlam p hp0 hp1 t)
    positivity

/-- The filtering rate of `clarConstantVarianceRates` agrees with `clarRateSeq` at every $t$. -/
theorem rateFilt_clarConstantVarianceRates (β₀ : ℝ) (hβ₀ : 0 < β₀) (lam : ℕ → ℝ)
    (hlam : ∀ t, 0 < lam t) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) :
    rateFilt (clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1) t = clarRateSeq β₀ lam p t := by
  induction t with
  | zero =>
    rw [rateFilt_zero_of_observed _ rfl, clarRateSeq_zero]; rfl
  | succ n ih =>
    rw [rateFilt_succ_of_observed _ rfl, ih, clarRateSeq_succ]; rfl

/-- Strict interior thinning bounds $0 < q_t^\ast < q_t^{\ast\ast} < 1$ and constant latent
variance $\mathrm{Var}(\Theta_t) = 1 / \beta_0$ for every extended HF process governed by
`clarConstantVarianceRates`. -/
theorem clarConstantVarianceRates_constant_variance {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 < lam t) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess (clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1) P Y Θ) :
    (∀ t, 0 < (clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1).qStar t ∧
        (clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1).qStar t <
          (clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1).qStarStar t ∧
        (clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1).qStarStar t < 1) ∧
      (∀ t, variance (Θ t) P = 1 / β₀) := by
  set R := clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1
  have hrat : ∀ t, R.qStar t / R.qStarStar t = p := fun t ↦
    mul_div_cancel_right₀ p (R.qStarStar_pos t).ne'
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hqss_pos : 0 < R.qStarStar t := R.qStarStar_pos t
    have hgt := clarRateSeq_gt β₀ hβ₀ lam hlam p hp0 hp1 t
    have hβt : 0 < clarRateSeq β₀ lam p t := hβ₀.trans hgt
    have hden : 0 < p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t := by positivity
    have hqss_lt : R.qStarStar t < 1 := by
      change β₀ / (p ^ 2 * β₀ + (1 - p ^ 2) * clarRateSeq β₀ lam p t) < 1
      rw [div_lt_one hden]
      nlinarith
    have hqs_eq : R.qStar t = p * R.qStarStar t := rfl
    refine ⟨by rw [hqs_eq]; exact mul_pos hp0 hqss_pos,
      by rw [hqs_eq]; nlinarith, hqss_lt⟩
  · refine (hM.clar_constant_variance_iff_qStarStar_eq hp0 hp1 hrat).mpr fun t ↦ ?_
    rw [rateFilt_clarConstantVarianceRates β₀ hβ₀ lam hlam p hp0 hp1 t]
    rfl

end ConstantVariance

/-! ### 5. Bounded variance -/

section BoundedVariance

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- Uniform positive lower and upper bounds on $(\mathrm{Var}(\Theta_t))_{t \ge 0}$ when
$q_t^\ast = pq$, $q_t^{\ast\ast} = q$ ($p, q \in (0, 1)$), all observations are observed, and
$0 < m \le \lambda_t \le M$. -/
theorem bounded_variance_theta (hM : ExtendedHFProcess R P Y Θ) {p q m M : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hobs : ∀ t, R.observed t = true) (hlo : ∀ t, m ≤ R.lam t) (hhi : ∀ t, R.lam t ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ ∀ t, c ≤ variance (Θ t) P ∧ variance (Θ t) P ≤ C := by
  set L : ℝ := min (rateFilt R 0) (m / (1 - q))
  set U : ℝ := max (rateFilt R 0) (M / (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hL : 0 < L := lt_min (rateFilt_pos R 0) (div_pos hm h1q)
  have hU : 0 < U := (rateFilt_pos R 0).trans_le (le_max_left _ _)
  have hM0 : 0 < M := hm.trans_le ((hlo 0).trans (hhi 0))
  set K : ℝ := M / L ^ 2 + M ^ 2 / (q * L ^ 3)
  have hv_rec : ∀ n,
      variance (fun ω ↦ shapeFilt R Y (n + 1) ω / rateFilt R (n + 1)) P ≤
        p ^ 2 * variance (fun ω ↦ shapeFilt R Y n ω / rateFilt R n) P + K := fun n ↦ by
    rw [hM.variance_shapeFilt_div_rateFilt_succ (hobs (n + 1)), hqs n, hqss n,
      mul_div_cancel_right₀ p hq0.ne', add_assoc]
    have hbn := (bounded_rateFilt_bounds hq0 hq1 hqss hobs hlo hhi n).1
    have hbn1 := (bounded_rateFilt_bounds hq0 hq1 hqss hobs hlo hhi (n + 1)).1
    have h1 : R.lam (n + 1) / (rateFilt R (n + 1)) ^ 2 ≤ M / L ^ 2 := by
      have hsq : L ^ 2 ≤ (rateFilt R (n + 1)) ^ 2 := by nlinarith
      exact div_le_div₀ hM0.le (hhi (n + 1)) (sq_pos_of_pos hL) hsq
    have h2 : (R.lam (n + 1)) ^ 2 / (q * rateFilt R n * (rateFilt R (n + 1)) ^ 2) ≤
        M ^ 2 / (q * L ^ 3) := by
      have hsq_lam : (R.lam (n + 1)) ^ 2 ≤ M ^ 2 := by nlinarith [R.lam_pos (n + 1), hhi (n + 1)]
      have hden_le : q * L ^ 3 ≤ q * rateFilt R n * (rateFilt R (n + 1)) ^ 2 := by
        have hsq : L ^ 2 ≤ (rateFilt R (n + 1)) ^ 2 := by nlinarith
        have hprod : L ^ 3 ≤ rateFilt R n * (rateFilt R (n + 1)) ^ 2 := by
          have : L * L ^ 2 ≤ rateFilt R n * (rateFilt R (n + 1)) ^ 2 :=
            mul_le_mul hbn hsq (sq_nonneg L) (rateFilt_pos R n).le
          linarith
        nlinarith
      exact div_le_div₀ (sq_nonneg M) hsq_lam (mul_pos hq0 (pow_pos hL 3)) hden_le
    linarith
  set Vmax : ℝ := max (variance (fun ω ↦ shapeFilt R Y 0 ω / rateFilt R 0) P) (K / (1 - p ^ 2))
  refine ⟨1 / U, 1 / L + Vmax, one_div_pos.mpr hU, fun t ↦ ?_⟩
  have hbt := bounded_rateFilt_bounds hq0 hq1 hqss hobs hlo hhi t
  have hvt : variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P ≤ Vmax :=
    le_max_of_contracting_affine_rec
      (v := fun k ↦ variance (fun ω ↦ shapeFilt R Y k ω / rateFilt R k) P)
      (sq_nonneg p) (by nlinarith) hv_rec t
  rw [hM.variance_theta_eq_shapeFilt t]
  refine ⟨?_, ?_⟩
  · have hinv : 1 / U ≤ 1 / rateFilt R t := one_div_le_one_div_of_le (rateFilt_pos R t) hbt.2
    linarith [variance_nonneg (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P]
  · have hinv : 1 / rateFilt R t ≤ 1 / L := one_div_le_one_div_of_le hL hbt.1
    linarith

/-- Uniform positive lower and upper bounds on $(\mathrm{Var}(Y_t))_{t \ge 0}$ when
$q_t^\ast = pq$, $q_t^{\ast\ast} = q$ ($p, q \in (0, 1)$), all observations are observed, and
$0 < m \le \lambda_t \le M$. -/
theorem bounded_variance_Y (hM : ExtendedHFProcess R P Y Θ) {p q m M : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hobs : ∀ t, R.observed t = true) (hlo : ∀ t, m ≤ R.lam t) (hhi : ∀ t, R.lam t ≤ M) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ t, c ≤ variance (fun ω ↦ (Y t ω : ℝ)) P ∧ variance (fun ω ↦ (Y t ω : ℝ)) P ≤ C := by
  obtain ⟨cΘ, CΘ, hcΘ, hΘ⟩ :=
    hM.bounded_variance_theta hp0 hp1 hq0 hq1 hm hqs hqss hobs hlo hhi
  have hCΘ : 0 ≤ CΘ := hcΘ.le.trans ((hΘ 0).1.trans (hΘ 0).2)
  refine ⟨m, M + M ^ 2 * CΘ, hm, fun t ↦ ?_⟩
  rw [hM.variance_Y_eq t]
  have hsq : (R.lam t) ^ 2 ≤ M ^ 2 := by nlinarith [R.lam_pos t, hhi t]
  refine ⟨by nlinarith [hlo t, variance_nonneg (Θ t) P], ?_⟩
  have hmul : (R.lam t) ^ 2 * variance (Θ t) P ≤ M ^ 2 * CΘ :=
    mul_le_mul hsq (hΘ t).2 (variance_nonneg _ _) (sq_nonneg M)
  linarith [hhi t]

/-- Upper boundedness of the count variance sequence $(\mathrm{Var}(Y_t))_{t \ge 0}$ under the
bounded-variance specification. -/
theorem bddAbove_variance_Y (hM : ExtendedHFProcess R P Y Θ) {p q m M : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m)
    (hqs : ∀ t, R.qStar t = p * q) (hqss : ∀ t, R.qStarStar t = q)
    (hobs : ∀ t, R.observed t = true) (hlo : ∀ t, m ≤ R.lam t) (hhi : ∀ t, R.lam t ≤ M) :
    BddAbove (Set.range fun t ↦ variance (fun ω ↦ (Y t ω : ℝ)) P) := by
  obtain ⟨_, C, _, hC⟩ := hM.bounded_variance_Y hp0 hp1 hq0 hq1 hm hqs hqss hobs hlo hhi
  exact ⟨C, by rintro _ ⟨t, rfl⟩; exact (hC t).2⟩

end ExtendedHFProcess

end BoundedVariance

/-! ### 6. Exponentially weighted moving average (EWMA) predictive mean -/

section EWMA

/-- Exact exponentially weighted moving average (EWMA) expansion of the filtering shape
$\alpha_{t+1}$ whenever $q_t^\ast = q^\ast$ is constant and all observations are observed. -/
theorem shapeFilt_ewma {R : ThinningRates} {qStar : ℝ} {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (hqs : ∀ t, R.qStar t = qStar) (hobs : ∀ t, R.observed t = true) (t : ℕ) (ω : Ω) :
    shapeFilt R Y t ω =
      qStar ^ t * R.β₀ +
        (∑ k ∈ Finset.range t,
          qStar ^ (t - 1 - k) * (R.qStarStar k - qStar) * rateFilt R k) +
        ∑ k ∈ Finset.range (t + 1), qStar ^ (t - k) * (Y k ω : ℝ) := by
  induction t with
  | zero =>
    rw [shapeFilt_zero_of_observed R Y (hobs 0) ω]
    simp
  | succ n ih =>
    rw [shapeFilt_succ_of_observed R Y (hobs (n + 1)) ω, hqs n, ih]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
            qStar ^ (n + 1 - 1 - k) * (R.qStarStar k - qStar) * rateFilt R k =
          qStar * (∑ k ∈ Finset.range n,
            qStar ^ (n - 1 - k) * (R.qStarStar k - qStar) * rateFilt R k) +
          (R.qStarStar n - qStar) * rateFilt R n := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have hsum2 :
        ∑ k ∈ Finset.range (n + 2), qStar ^ (n + 1 - k) * (Y k ω : ℝ) =
          qStar * (∑ k ∈ Finset.range (n + 1), qStar ^ (n - k) * (Y k ω : ℝ)) +
            (Y (n + 1) ω : ℝ) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : n + 1 - k = (n - k) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hsum1, hsum2, pow_succ']
    ring

/-- Exact exponentially weighted moving average (EWMA) expansion of the one-step predictive shape
$\alpha_{t+2|t+1}$ whenever $q_t^\ast = q^\ast$ is constant and all observations are observed. -/
theorem shapePred_ewma {R : ThinningRates} {qStar : ℝ} {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (hqs : ∀ t, R.qStar t = qStar) (hobs : ∀ t, R.observed t = true) (t : ℕ) (ω : Ω) :
    shapePred R Y (t + 1) ω =
      qStar ^ (t + 1) * R.β₀ +
        (∑ k ∈ Finset.range (t + 1),
          qStar ^ (t - k) * (R.qStarStar k - qStar) * rateFilt R k) +
        ∑ k ∈ Finset.range (t + 1), qStar ^ (t + 1 - k) * (Y k ω : ℝ) := by
  have h := shapeFilt_ewma Y hqs hobs (t + 1) ω
  rw [shapeFilt_of_observed R Y (hobs (t + 1)) ω] at h
  have h2 : ∑ k ∈ Finset.range (t + 2), qStar ^ (t + 1 - k) * (Y k ω : ℝ) =
      (∑ k ∈ Finset.range (t + 1), qStar ^ (t + 1 - k) * (Y k ω : ℝ)) + (Y (t + 1) ω : ℝ) := by
    rw [Finset.sum_range_succ]; simp
  rw [h2] at h
  simp only [Nat.add_sub_cancel] at h
  linarith

/-- Exponentially weighted moving average (EWMA) representation of the one-step predictive mean
$P[Y_{t+1} \mid \mathcal{F}_t]$ whenever $q_t^\ast = q^\ast$ is constant and all observations are
observed: past counts $Y_0, \dots, Y_t$ enter with geometrically decaying weights
$(q^\ast)^{t+1-k}$. -/
theorem ExtendedHFProcess.condExp_Y_pred_ewma {R : ThinningRates} {qStar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ)
    (hqs : ∀ t, R.qStar t = qStar) (hobs : ∀ t, R.observed t = true) (t : ℕ) :
    P[fun ω ↦ (Y (t + 1) ω : ℝ) | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ (R.lam (t + 1) / ratePred R (t + 1)) *
        (qStar ^ (t + 1) * R.β₀ +
          (∑ k ∈ Finset.range (t + 1),
            qStar ^ (t - k) * (R.qStarStar k - qStar) * rateFilt R k) +
          ∑ k ∈ Finset.range (t + 1), qStar ^ (t + 1 - k) * (Y k ω : ℝ)) := by
  filter_upwards [hM.condExp_Y_pred (t + 1)] with ω hω
  change P[fun ω ↦ (Y (t + 1) ω : ℝ) | obsSigmaPred Y R.observed (t + 1)] ω = _
  rw [hω, shapePred_ewma Y hqs hobs t ω]
  ring

end EWMA

end Papers.arxiv_2308_16058
