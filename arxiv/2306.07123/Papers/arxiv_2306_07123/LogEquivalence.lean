module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Analysis of the Relative Entropy Asymmetry in the Regularization
   of Empirical Risk Minimization", arXiv:2306.07123 (v1), https://arxiv.org/abs/2306.07123v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2306_07123.TypeIIOptimality

/-!
# Log-Empirical-Risk Equivalence Between Type-I and Type-II Regularization

This module formalizes Section V (*Interplay Between the Relative Entropy Asymmetry and the Risk*:
Definition 2 and Theorem 2) of Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent
Poor, *Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk
Minimization* (`arXiv:2306.07123v1`), together with a joint intended-domain non-vacuity witness on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2306_07123.logEmpiricalRisk`,
  `Papers.arxiv_2306_07123.expectedLogEmpiricalRisk`,
  `Papers.arxiv_2306_07123.logTypeIObjective`: the log empirical risk
  $\mathsf{V}_{\boldsymbol{z},\lambda}(\theta)$, expected log empirical risk
  $\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P)$ (Definition 2), and the transformed Type-I
  objective $\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) + \mathsf{D}(P \| Q)$.
* `Papers.arxiv_2306_07123.tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure`,
  `Papers.arxiv_2306_07123.logTypeIObjective_typeIIGibbsMeasure`,
  `Papers.arxiv_2306_07123.logTypeIObjective_eq_add_klDiv`,
  `Papers.arxiv_2306_07123.logTypeIObjective_typeIIGibbsMeasure_le`,
  `Papers.arxiv_2306_07123.logTypeIObjective_eq_iff_eq_typeIIGibbsMeasure`: Theorem 2 (the unique
  solution to the log-empirical-risk Type-I problem is the Type-II measure
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$).
* `Papers.arxiv_2306_07123.intended_domain_nonvacuity_euclideanSpace`: joint non-vacuity witness
  on `EuclideanSpace ℝ (Fin d)` verifying distinct non-degenerate Type-I and Type-II solutions.

## Source correspondence

* `\label{sec:logERM_RER}`, `\label{EqProoT1ToT2_s5}`: `logEmpiricalRisk`,
  `expectedLogEmpiricalRisk`, `logTypeIObjective`,
  `tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure`, `logTypeIObjective_typeIIGibbsMeasure`,
  `logTypeIObjective_eq_add_klDiv`, `logTypeIObjective_typeIIGibbsMeasure_le`,
  `logTypeIObjective_eq_iff_eq_typeIIGibbsMeasure`.

## Formalization Notes

None in Section V.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_07123

/-! ### Section V: Interplay Between the Relative Entropy Asymmetry and the Risk (Definition 2 and
Theorem 2) -/

section LogEquivalence

variable {M X Y : Type*} [MeasurableSpace M]

/-- The log empirical risk
$\mathsf{V}_{\boldsymbol{z},\lambda}(\theta) = \log\left(\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)\right)$ of equation (37). -/
noncomputable def logEmpiricalRisk (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) : ℝ :=
  Real.log (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)

lemma logEmpiricalRisk_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) :
    logEmpiricalRisk f ℓ z Q lam θ =
      Real.log (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ) :=
  rfl

lemma AEMeasurable.logEmpiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q μ : Measure M} (lam : ℝ)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) μ) :
    AEMeasurable (Papers.arxiv_2306_07123.logEmpiricalRisk f ℓ z Q lam) μ :=
  Real.measurable_log.comp_aemeasurable (hmeas.const_add _)

/-- **Expected Log Empirical Risk** (Definition 2, equation (38)):
$\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) = \int \mathsf{V}_{\boldsymbol{z},\lambda}(\theta)
\,\mathrm{d}P(\theta)$. -/
noncomputable def expectedLogEmpiricalRisk (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) : ℝ :=
  ∫ θ, logEmpiricalRisk f ℓ z Q lam θ ∂P

lemma expectedLogEmpiricalRisk_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) :
    expectedLogEmpiricalRisk f ℓ z Q lam P =
      ∫ θ, logEmpiricalRisk f ℓ z Q lam θ ∂P :=
  rfl

/-- The log-transformed Type-I ERM-RER objective
$\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) + \mathsf{D}(P \| Q)$ of equation (39). -/
noncomputable def logTypeIObjective (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedLogEmpiricalRisk f ℓ z Q lam P + (klDiv P Q).toReal

lemma logTypeIObjective_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) :
    logTypeIObjective f ℓ z Q lam P =
      expectedLogEmpiricalRisk f ℓ z Q lam P + (klDiv P Q).toReal :=
  rfl

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\exp(-\mathsf{V}_{\boldsymbol{z},\lambda}(\theta)) =
(\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-1}$ $Q$-almost
everywhere (equations (40b)–(40c)). -/
theorem ae_exp_neg_logEmpiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂)
    {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    (fun θ ↦ Real.exp (-logEmpiricalRisk f ℓ z Q lam θ)) =ᵐ[Q]
      fun θ ↦ (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)⁻¹ := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hK] with θ hθ
  rw [logEmpiricalRisk_def, Real.exp_neg, Real.exp_log hθ]

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\theta \mapsto \exp(-\mathsf{V}_{\boldsymbol{z},\lambda}(\theta))$ is $Q$-integrable. -/
theorem integrable_exp_neg_logEmpiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Integrable (fun θ ↦ Real.exp (-logEmpiricalRisk f ℓ z Q lam θ)) Q := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  exact (integrable_inv_add_empiricalRisk hmeas hℓ hK).congr
    (ae_exp_neg_logEmpiricalRisk hℓ hlam).symm

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\int \exp(-\mathsf{V}_{\boldsymbol{z},\lambda}(\nu))\,\mathrm{d}Q(\nu) = \lambda^{-1}$
(equations (40c)–(40d)). -/
theorem integral_exp_neg_logEmpiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M}
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    ∫ ν, Real.exp (-logEmpiricalRisk f ℓ z Q lam ν) ∂Q = lam⁻¹ := by
  rw [integral_congr_ae (ae_exp_neg_logEmpiricalRisk hℓ hlam), ← typeIINormIntegral_def,
    typeIINormIntegral_typeIIKFunction hlam]

/-- **Density equivalence between the log-empirical-risk Type-I solution and the Type-II solution**
(Theorem 2, equations (40a)–(40e)): for $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$$\frac{\exp(-\mathsf{V}_{\boldsymbol{z},\lambda}(\theta))}{\int
\exp(-\mathsf{V}_{\boldsymbol{z},\lambda}(\nu))\,\mathrm{d}Q(\nu)} =
\frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)}$$
holds $Q$-almost everywhere. -/
theorem ae_tilted_neg_logEmpiricalRisk_density_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M}
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    (fun θ ↦ Real.exp (-logEmpiricalRisk f ℓ z Q lam θ) /
        ∫ ν, Real.exp (-logEmpiricalRisk f ℓ z Q lam ν) ∂Q) =ᵐ[Q]
      typeIIGibbsDensity f ℓ z Q lam := by
  filter_upwards [ae_exp_neg_logEmpiricalRisk hℓ hlam] with θ hθ
  rw [hθ, integral_exp_neg_logEmpiricalRisk hℓ hlam, div_inv_eq_mul, mul_comm,
    ← div_eq_mul_inv, typeIIGibbsDensity_def]

/-- **Measure identity between the log-empirical-risk Type-I solution and the Type-II solution**
(Theorem 2, equation (40)): for $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the
exponentially tilted measure $Q.\mathrm{tilted}(-\mathsf{V}_{\boldsymbol{z},\lambda})$ coincides
with the Type-II measure $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M}
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Q.tilted (fun θ ↦ -logEmpiricalRisk f ℓ z Q lam θ) =
      typeIIGibbsMeasure f ℓ z Q lam := by
  rw [Measure.tilted, typeIIGibbsMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_tilted_neg_logEmpiricalRisk_density_eq hℓ hlam] with θ hθ
  rw [hθ]

/-- Elementary bound $|\log u| / u \le \max(1, |\log c| / c)$ for all $u \ge c > 0$, used to prove
automatic $\bar{P}$-integrability of $\mathsf{V}_{\boldsymbol{z},\lambda}$. -/
private lemma abs_log_div_le_of_ge {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) :
    |Real.log u| / u ≤ max 1 (|Real.log c| / c) := by
  have hu_pos : 0 < u := hc.trans_le hcu
  by_cases hu1 : 1 ≤ u
  · refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonneg (Real.log_nonneg hu1), div_le_iff₀ hu_pos]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  · push Not at hu1
    refine le_trans ?_ (le_max_right _ _)
    have hlog_u : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1.le
    have hlog_c : Real.log c ≤ 0 := Real.log_nonpos hc.le (hcu.trans hu1.le)
    have habs : |Real.log u| ≤ |Real.log c| := by
      rw [abs_of_nonpos hlog_u, abs_of_nonpos hlog_c, neg_le_neg_iff]
      exact Real.log_le_log hc hcu
    exact div_le_div₀ (abs_nonneg _) habs hc hcu

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the log empirical risk
$\mathsf{V}_{\boldsymbol{z},\lambda}$ is automatically integrable with respect to the Type-II
solution measure $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem integrable_logEmpiricalRisk_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Integrable (logEmpiricalRisk f ℓ z Q lam) (typeIIGibbsMeasure f ℓ z Q lam) := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  set c := typeIIKFunction f ℓ z Q lam + deltaStar f ℓ z Q
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hdens_meas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)) Q := by
    simp only [typeIIGibbsDensity_def]
    exact (aemeasurable_const.div (hmeas.const_add _)).ennreal_ofReal
  rw [typeIIGibbsMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hdens_meas
      (ae_of_all Q fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_const (lam * max 1 (|Real.log c| / c))).mono' ?_ ?_
  · have h_meas_density : AEMeasurable
        (fun θ ↦ (ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)).toReal) Q :=
      hdens_meas.ennreal_toReal
    exact (h_meas_density.mul (AEMeasurable.logEmpiricalRisk lam hmeas)).aestronglyMeasurable
  · filter_upwards [ae_add_empiricalRisk_ge (z := z) (Q := Q) hℓ
      (typeIIKFunction f ℓ z Q lam),
      ae_typeIIGibbsDensity_pos hℓ hlam] with θ hθ hpos
    rw [smul_eq_mul, ENNReal.toReal_ofReal hpos.le, Real.norm_eq_abs, abs_mul,
      abs_of_pos hpos, typeIIGibbsDensity_def, logEmpiricalRisk_def]
    have h_ratio : lam / (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ) *
        |Real.log (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)| =
        lam * (|Real.log (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)| /
          (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)) := by
      ring
    rw [h_ratio]
    exact mul_le_mul_of_nonneg_left (abs_log_div_le_of_ge hc_pos hθ) hlam.1.le

/-- The log-likelihood ratio
$\mathrm{llr}(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}, Q)$ is integrable
with respect to $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$, so
$\mathsf{D}(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} \| Q) < \infty$. -/
theorem integrable_llr_typeIIGibbsMeasure_right {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Integrable (llr (typeIIGibbsMeasure f ℓ z Q lam) Q)
      (typeIIGibbsMeasure f ℓ z Q lam) := by
  set Pbar := typeIIGibbsMeasure f ℓ z Q lam
  have hPbar_prob : IsProbabilityMeasure Pbar :=
    isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam
  have h_ac : Pbar ≪ Q :=
    (typeIIGibbsMeasure_mem_typeIDomain hmeas hℓ hlam).2
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  have h_llr : llr Pbar Q =ᵐ[Pbar]
      fun θ ↦ Real.log lam - logEmpiricalRisk f ℓ z Q lam θ := by
    filter_upwards [h_ac.ae_le (toReal_rnDeriv_typeIIGibbsMeasure_ae_eq hmeas hℓ hlam),
      h_ac.ae_le (ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hK)] with θ hrn hden
    dsimp only [llr_def, Pbar]
    rw [hrn, typeIIGibbsDensity_def, Real.log_div hlam.1.ne' hden.ne',
      logEmpiricalRisk_def]
  rw [integrable_congr h_llr]
  exact (integrable_const _).sub
    (integrable_logEmpiricalRisk_typeIIGibbsMeasure hmeas hℓ hlam)

theorem klDiv_typeIIGibbsMeasure_right_ne_top {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    klDiv (typeIIGibbsMeasure f ℓ z Q lam) Q ≠ ∞ :=
  klDiv_ne_top (typeIIGibbsMeasure_mem_typeIDomain hmeas hℓ hlam).2
    (integrable_llr_typeIIGibbsMeasure_right hmeas hℓ hlam)

/-- The optimal value of the log-empirical-risk Type-I objective (39) achieved by
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is $\log \lambda$. -/
theorem logTypeIObjective_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    logTypeIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) = Real.log lam := by
  set Pbar := typeIIGibbsMeasure f ℓ z Q lam
  have hPbar_prob : IsProbabilityMeasure Pbar :=
    isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam
  have h_ac : Pbar ≪ Q :=
    (typeIIGibbsMeasure_mem_typeIDomain hmeas hℓ hlam).2
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  have hIntV := integrable_logEmpiricalRisk_typeIIGibbsMeasure hmeas hℓ hlam
  have h_llr : llr Pbar Q =ᵐ[Pbar]
      fun θ ↦ Real.log lam - logEmpiricalRisk f ℓ z Q lam θ := by
    filter_upwards [h_ac.ae_le (toReal_rnDeriv_typeIIGibbsMeasure_ae_eq hmeas hℓ hlam),
      h_ac.ae_le (ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hK)] with θ hrn hden
    dsimp only [llr_def, Pbar]
    rw [hrn, typeIIGibbsDensity_def, Real.log_div hlam.1.ne' hden.ne',
      logEmpiricalRisk_def]
  rw [logTypeIObjective_def, expectedLogEmpiricalRisk_def,
    toReal_klDiv_of_measure_eq h_ac (by simp),
    integral_congr_ae h_llr,
    integral_sub (integrable_const _) hIntV,
    integral_const, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel]

/-- **Exact Variational Decomposition for the Log-Empirical-Risk Type-I Objective** (Theorem 2):
for every $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ and every probability measure
$P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with integrable log empirical risk and
finite relative entropy $\mathsf{D}(P \| Q) < \infty$,
$$\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) + \mathsf{D}(P \| Q) =
  \left(\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(\bar{P}^\star) +
    \mathsf{D}(\bar{P}^\star \| Q)\right) +
  \mathsf{D}(P \| \bar{P}^\star),$$
where $\bar{P}^\star = \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is the
Type-II measure. -/
theorem logTypeIObjective_eq_add_klDiv {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIDomain Q)
    (hintV : Integrable (logEmpiricalRisk f ℓ z Q lam) P) (hkl : klDiv P Q ≠ ∞) :
    logTypeIObjective f ℓ z Q lam P =
      logTypeIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) +
        (klDiv P (typeIIGibbsMeasure f ℓ z Q lam)).toReal := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hPQ : P ≪ Q := hP.2
  have hIntLlr : Integrable (llr P Q) P := (klDiv_ne_top_iff.1 hkl).2
  set Pbar := typeIIGibbsMeasure f ℓ z Q lam
  have hPbar_prob : IsProbabilityMeasure Pbar :=
    isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam
  have hPbar_eq : Pbar = Q.tilted (fun θ ↦ -logEmpiricalRisk f ℓ z Q lam θ) :=
    (tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure hℓ hlam).symm
  have hIntNegV : Integrable (fun θ ↦ -logEmpiricalRisk f ℓ z Q lam θ) P :=
    hintV.neg
  have hIntExp : Integrable (fun θ ↦ Real.exp (-logEmpiricalRisk f ℓ z Q lam θ)) Q :=
    integrable_exp_neg_logEmpiricalRisk hmeas hℓ hlam
  have hPPbar : P ≪ Pbar :=
    hPQ.trans (absolutelyContinuous_typeIIGibbsMeasure hmeas hℓ hlam)
  rw [logTypeIObjective_typeIIGibbsMeasure hmeas hℓ hlam,
    logTypeIObjective_def, expectedLogEmpiricalRisk_def,
    toReal_klDiv_of_measure_eq hPQ (by simp),
    toReal_klDiv_of_measure_eq hPPbar (by simp),
    hPbar_eq,
    integral_llr_tilted_right hPQ hIntNegV hIntExp hIntLlr,
    integral_neg, integral_exp_neg_logEmpiricalRisk hℓ hlam, Real.log_inv]
  ring

/-- **Equivalence Between Type-I and Type-II Regularization via Log Empirical Risk** (Theorem 2,
optimality): for all $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the Type-II measure
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ minimizes the log-empirical-risk
Type-I problem $\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) + \mathsf{D}(P \| Q)$ over all
$P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with integrable log empirical risk and
finite relative entropy. -/
theorem logTypeIObjective_typeIIGibbsMeasure_le {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIDomain Q)
    (hintV : Integrable (logEmpiricalRisk f ℓ z Q lam) P) (hkl : klDiv P Q ≠ ∞) :
    logTypeIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ≤
      logTypeIObjective f ℓ z Q lam P := by
  rw [logTypeIObjective_eq_add_klDiv hmeas hℓ hlam hP hintV hkl]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **Uniqueness of the Log-Empirical-Risk Type-I Solution** (Theorem 2, uniqueness): a probability
measure $P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ (with integrable log empirical
risk and finite relative entropy) achieves the minimum of
$\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) + \mathsf{D}(P \| Q)$ if and only if
$P = \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem logTypeIObjective_eq_iff_eq_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIDomain Q)
    (hintV : Integrable (logEmpiricalRisk f ℓ z Q lam) P) (hkl : klDiv P Q ≠ ∞) :
    logTypeIObjective f ℓ z Q lam P =
      logTypeIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ↔
        P = typeIIGibbsMeasure f ℓ z Q lam := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hPQ : P ≪ Q := hP.2
  have hIntLlr : Integrable (llr P Q) P := (klDiv_ne_top_iff.1 hkl).2
  set Pbar := typeIIGibbsMeasure f ℓ z Q lam
  have hPbar_prob : IsProbabilityMeasure Pbar :=
    isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam
  have hIntExp : Integrable (fun θ ↦ Real.exp (-logEmpiricalRisk f ℓ z Q lam θ)) Q :=
    integrable_exp_neg_logEmpiricalRisk hmeas hℓ hlam
  have hPPbar : P ≪ Pbar :=
    hPQ.trans (absolutelyContinuous_typeIIGibbsMeasure hmeas hℓ hlam)
  have hIntLlr_bar : Integrable (llr P Pbar) P := by
    dsimp only [Pbar]
    rw [← tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure hℓ hlam]
    exact integrable_llr_tilted_right hPQ hintV.neg hIntLlr hIntExp
  have hkl_bar : klDiv P Pbar ≠ ∞ := klDiv_ne_top hPPbar hIntLlr_bar
  rw [logTypeIObjective_eq_add_klDiv hmeas hℓ hlam hP hintV hkl, add_eq_left,
    ENNReal.toReal_eq_zero_iff, or_iff_left hkl_bar, klDiv_eq_zero_iff]

end LogEquivalence

/-! ### Joint Intended-Domain Non-Vacuity on $\mathcal{M} = \mathbb{R}^d$ -/

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity on $\mathcal{M} = \mathbb{R}^d$**: for any dimension
$d \ge 1$, on the Euclidean model space $\mathcal{M} = \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,d)$ with quadratic loss $\ell(y_1, y_2) = (y_1 - y_2)^2$, linear predictor
$f(\theta, x) = \langle \theta, x \rangle$, two-point reference distribution $Q$, and
regularization factor $\lambda = 1$, all standing hypotheses and main conclusions of Lemma 1
(Type-I Gibbs optimality), Theorem 1 and Lemmas 2–6 and Corollary 1 (Type-II optimality, full
admissible set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$, closed-form expected empirical
risk, and upper bound), and Theorem 2 (log-empirical-risk Type-I/Type-II equivalence) hold
simultaneously, with genuinely distinct non-degenerate measures
$P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} \ne
\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$,
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} \ne Q$, and
$\mathsf{D}(Q \| \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}) < \infty$. -/
theorem intended_domain_nonvacuity_euclideanSpace (d : ℕ) [NeZero d] :
    ∃ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (ℓ : ℝ → ℝ → ℝ)
      (z : Fin 1 → EuclideanSpace ℝ (Fin d) × ℝ)
      (Q : Measure (EuclideanSpace ℝ (Fin d)))
      (lam : ℝ),
      IsLossFunction ℓ ∧
      IsProbabilityMeasure Q ∧
      Measurable (empiricalRisk f ℓ z) ∧
      (ermSolutions f ℓ z).Nonempty ∧
      typeIKSet f ℓ z Q = Ioi 0 ∧
      typeIIKSet f ℓ z Q = Ioi 0 ∧
      lam ∈ typeIKSet f ℓ z Q ∧
      lam ∈ typeIIKSet f ℓ z Q ∧
      deltaStar f ℓ z Q = 0 ∧
      (∀ θ, 0 ≤ typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ) ∧
      typeIGibbsMeasure f ℓ z Q lam ∈ typeIDomain Q ∧
      typeIIGibbsMeasure f ℓ z Q lam ∈ mutualACDomain Q ∧
      klDiv Q (typeIIGibbsMeasure f ℓ z Q lam) ≠ ∞ ∧
      typeIGibbsMeasure f ℓ z Q lam ≠ typeIIGibbsMeasure f ℓ z Q lam ∧
      typeIIGibbsMeasure f ℓ z Q lam ≠ Q ∧
      expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam) =
        lam - typeIIKFunction f ℓ z Q lam ∧
      expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam) <
        lam + deltaStar f ℓ z Q ∧
      Q.tilted (fun θ ↦ -logEmpiricalRisk f ℓ z Q lam θ) =
        typeIIGibbsMeasure f ℓ z Q lam := by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ x ↦ inner ℝ θ x
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
  let z : Fin 1 → EuclideanSpace ℝ (Fin d) × ℝ := fun _ ↦ (e₀, 0)
  let Q : Measure (EuclideanSpace ℝ (Fin d)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀
  let lam : ℝ := 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 : inner ℝ e₀ e₀ = 0 := by rw [h]; simp
    simp [e₀] at h0
  have hℓ : IsLossFunction ℓ := ⟨fun y₁ y₂ ↦ sq_nonneg _, fun y ↦ by simp [ℓ]⟩
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, ← one_div, ENNReal.add_halves]
  have hL_eq : empiricalRisk f ℓ z = fun θ : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ θ e₀) ^ 2 := by
    ext θ
    simp [empiricalRisk, f, ℓ, z]
  have hmeas : Measurable (empiricalRisk f ℓ z) := by
    rw [hL_eq]
    have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ θ e₀) ^ 2) := by
      fun_prop
    exact hcont.measurable
  have hL0 : empiricalRisk f ℓ z 0 = 0 := by
    rw [hL_eq]
    simp
  have hLe₀ : empiricalRisk f ℓ z e₀ = 1 := by
    rw [hL_eq]
    simp [e₀]
  have hzero_erm : (0 : EuclideanSpace ℝ (Fin d)) ∈ ermSolutions f ℓ z := by
    intro θ
    rw [hL0]
    exact empiricalRisk_nonneg hℓ.1 z θ
  have hQ_zero_pos : 0 < Q (riskSublevelSet f ℓ z 0) := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ riskSublevelSet f ℓ z 0 := by
      rw [mem_riskSublevelSet_iff, hL0]
    simp only [Q, add_apply, smul_apply,
      Measure.dirac_apply_of_mem h0_mem, smul_eq_mul, mul_one]
    exact add_pos_of_pos_of_nonneg (by simp) zero_le
  have hdelta : deltaStar f ℓ z Q = 0 :=
    le_antisymm (deltaStar_le_of_measure_pos le_rfl hQ_zero_pos) (deltaStar_nonneg f ℓ z Q)
  have hLstar_pos : 0 < Q (riskMinLevelSet f ℓ z Q) := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ riskMinLevelSet f ℓ z Q := by
      rw [mem_riskMinLevelSet_iff, hL0, hdelta]
    simp only [Q, add_apply, smul_apply,
      Measure.dirac_apply_of_mem h0_mem, smul_eq_mul, mul_one]
    exact add_pos_of_pos_of_nonneg (by simp) zero_le
  have hK1_set : typeIKSet f ℓ z Q = Ioi 0 :=
    typeIKSet_eq_Ioi hmeas.aemeasurable hℓ.1
  have hK2_set : typeIIKSet f ℓ z Q = Ioi 0 :=
    typeIIKSet_eq_Ioi_of_measure_riskMinLevelSet_pos hmeas hℓ.1 hLstar_pos
  have hlam_K1 : lam ∈ typeIKSet f ℓ z Q := by
    rw [hK1_set]
    exact zero_lt_one
  have hlam_K2 : lam ∈ typeIIKSet f ℓ z Q := by
    rw [hK2_set]
    exact zero_lt_one
  have hK_pos : 0 < typeIIKFunction f ℓ z Q lam := by
    have := typeIIKFunction_mem_Ioi hlam_K2
    simpa [hdelta] using this
  have hK_nonneg : ∀ θ, 0 ≤ typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ :=
    fun θ ↦ add_nonneg hK_pos.le (empiricalRisk_nonneg hℓ.1 z θ)
  have hQ_int : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable φ Q := fun φ ↦
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hQ_integral : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ θ, φ θ ∂Q = (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ e₀ := fun φ ↦ by
    dsimp [Q]
    rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hkl_bar : klDiv Q (typeIIGibbsMeasure f ℓ z Q lam) ≠ ∞ :=
    klDiv_ne_top (absolutelyContinuous_typeIIGibbsMeasure hmeas.aemeasurable hℓ.1 hlam_K2)
      (hQ_int _)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hK_val : typeIIKFunction f ℓ z Q lam = (Real.sqrt 2)⁻¹ := by
    refine typeIIKFunction_eq_of_integral_eq_one hmeas.aemeasurable hℓ.1 zero_lt_one
      (by rw [hdelta, neg_zero]; exact inv_pos.2 hsqrt2_pos) ?_
    rw [hQ_integral]
    dsimp [lam]
    rw [hL0, hLe₀, add_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hden1 : (Real.sqrt 2)⁻¹ + 1 ≠ 0 := by positivity
    field_simp [hsqrt2_pos.ne', hden1]
    nlinarith [hsq]
  have hQ_zero : Q {0} = 2⁻¹ := by
    dsimp [Q]
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_singleton (0 : EuclideanSpace ℝ (Fin d))),
      Measure.dirac_apply' e₀ (measurableSet_singleton 0),
      indicator_of_notMem (by simp [he₀_ne]), smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
      add_zero]
  have hP2_zero : typeIIGibbsMeasure f ℓ z Q lam {0} = ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [typeIIGibbsMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      lintegral_singleton, hQ_zero, typeIIGibbsDensity_def, hK_val, hL0, add_zero, div_inv_eq_mul]
    dsimp [lam]
    rw [one_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul hsqrt2_pos.le, div_eq_mul_inv]
  have hP1_zero : typeIGibbsMeasure f ℓ z Q lam {0} =
      ENNReal.ofReal (1 / (1 + Real.exp (-1))) := by
    rw [typeIGibbsMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      lintegral_singleton, hQ_zero, typeIGibbsDensity_eq_div hlam_K1, hQ_integral]
    dsimp [lam]
    rw [hL0, hLe₀, mul_zero, Real.exp_zero, div_one, neg_one_mul,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpos_den : 0 < 1 + Real.exp (-1) := by positivity
    field_simp [hpos_den.ne']
  have hP2_ne_Q : typeIIGibbsMeasure f ℓ z Q lam ≠ Q := by
    intro heq
    have h0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ {0}) heq
    rw [hP2_zero, hQ_zero, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos] at h0
    have hr := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h0
    have hsqrt_eq : Real.sqrt 2 = 1 := by linarith
    have : (Real.sqrt 2) ^ 2 = 1 ^ 2 := by rw [hsqrt_eq]
    rw [Real.sq_sqrt zero_le_two] at this
    norm_num at this
  have hP1_ne_P2 : typeIGibbsMeasure f ℓ z Q lam ≠ typeIIGibbsMeasure f ℓ z Q lam := by
    intro heq
    have h0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ {0}) heq
    rw [hP1_zero, hP2_zero] at h0
    have hr := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h0
    have hsqrt_lt : Real.sqrt 2 < 142 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have hexp_neg_lt : Real.exp (-1) < 10 / 27 := by
      rw [Real.exp_neg]
      have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 27 / 10) hexp_gt
      simpa using this
    have h_lhs_gt : (27 / 37 : ℝ) < 1 / (1 + Real.exp (-1)) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 37) (by positivity)]
      linarith
    linarith
  refine ⟨f, ℓ, z, Q, lam, hℓ, hQ_prob, hmeas, ⟨0, hzero_erm⟩,
    hK1_set, hK2_set, hlam_K1, hlam_K2, hdelta, hK_nonneg,
    typeIGibbsMeasure_mem_typeIDomain hlam_K1,
    typeIIGibbsMeasure_mem_mutualACDomain hmeas.aemeasurable hℓ.1 hlam_K2,
    hkl_bar, hP1_ne_P2, hP2_ne_Q,
    expectedEmpiricalRisk_typeIIGibbsMeasure hmeas.aemeasurable hℓ.1 hlam_K2,
    expectedEmpiricalRisk_typeIIGibbsMeasure_lt hmeas.aemeasurable hℓ.1 hlam_K2,
    tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure hℓ.1 hlam_K2⟩

end IntendedDomainWitness

end Papers.arxiv_2306_07123
