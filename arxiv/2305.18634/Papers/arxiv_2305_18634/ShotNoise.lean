module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import Papers.arxiv_2305_18634.ShotNoiseConvergence
public import Papers.arxiv_2305_18634.ShotNoiseLaw
public import Papers.arxiv_2305_18634.ShotNoisePoisson
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.LevyProcess.ConvSemigroup
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Shot Noise Representation of $L^*_\alpha$ Lévy Processes (Theorem 2)

Formalization of Theorem 2 (`\label{thrm: series rep gen Vervaat}`) and the atom-at-zero extension
from Grabchak and Zhang (`arXiv:2305.18634`, lines 172–192 and 424–453), including:

- Unified scaling `β > 0` (`thrm_series_rep_gen_vervaat_general`), specializing to
  **Repair A** (`β = 1`, literal series `L^*_α(α t ν, t γ)`) and **Repair B** (`β = α`,
  repaired exponent scaling `L^*_α(t ν, t γ)`).
- The $\alpha = 1$ product-of-uniforms representation (`thrm_series_rep_alpha_one`).
- The atom-at-zero extension (`shotNoiseSeries_with_atom_zero`) and `(1 - u) t` thinning identity
  (`identDistrib_shotNoiseSeries_atom_zero_rescaled`).
- Canonical product-space non-vacuity witnesses on `unitExpSeqLaw` and `Measure.infinitePi`.

## Main declarations

- `Papers.«arxiv-2305.18634».thrm_series_rep_gen_vervaat_of_prob_general`,
  `Papers.«arxiv-2305.18634».thrm_series_rep_gen_vervaat_general`,
  `Papers.«arxiv-2305.18634».thrm_series_rep_gen_vervaat_literal`,
  `Papers.«arxiv-2305.18634».thrm_series_rep_gen_vervaat_repaired`,
  `Papers.«arxiv-2305.18634».thrm_series_rep_alpha_one`: Theorem 2 in general, Repair A, Repair B,
  and $\alpha = 1$ forms.
- `Papers.«arxiv-2305.18634».shotNoiseSeries_with_atom_zero`,
  `Papers.«arxiv-2305.18634».identDistrib_shotNoiseSeries_atom_zero_rescaled`: atom-at-zero
  extension.
- `Papers.«arxiv-2305.18634».exists_shotNoise_series_rep_of_bdlm`,
  `Papers.«arxiv-2305.18634».exists_shotNoise_series_rep_witness`,
  `Papers.«arxiv-2305.18634».exists_prodUniformShotNoise_witness`: non-vacuity witnesses.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 172–192 (`thrm: series rep gen Vervaat`,
  `eq: shot noise for Levy meas`, `eq: shot noise for Levy meas alpha=1`, atom-at-zero remark).
- `GrabchakZhangArXiv.tex` lines 424–453 (Proof of Theorem 2).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Theorem 2 (`thrm: series rep gen Vervaat`): general, Repair A, Repair B, $\alpha = 1$,
and atom-at-zero extension -/

private lemma measure_real_univ_pos_of_ne_zero {d : ℕ} {ν : Measure (Vec d)} [IsFiniteMeasure ν]
    (hν_ne : ν ≠ 0) : 0 < ν.real Set.univ := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hν_ne) (measure_ne_top ν Set.univ)

private lemma isProbabilityMeasure_norm_bdlm {d : ℕ} {ν : Measure (Vec d)} [IsFiniteMeasure ν]
    (hν_ne : ν ≠ 0) : IsProbabilityMeasure ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _),
    ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hν_ne)
      (measure_ne_top ν Set.univ)]

private lemma smul_restrict_pos_norm_bdlm_eq {d : ℕ} {α : ℝ} {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hν_ne : ν ≠ 0) :
    let θ := ν.real Set.univ
    let ν₁ := (ENNReal.ofReal θ)⁻¹ • ν
    ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖} = ν := by
  intro θ ν₁
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hθ_pos : 0 < θ := measure_real_univ_pos_of_ne_zero hν_ne
  have h0 : ν {0} = 0 := (isBDLM_iff.mp (isFiniteBDLM_iff.mp hν).2).1
  have hrest : ν.restrict {y : Vec d | 0 < ‖y‖} = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
      have hcomp : {y : Vec d | y ∉ {y : Vec d | 0 < ‖y‖}} = {0} := by
        ext y; simp [norm_pos_iff]
      rw [hcomp, h0]))
  rw [Measure.restrict_smul, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hθ_pos).ne'
    ENNReal.ofReal_ne_top, one_smul, hrest]

/-- **Normalized form of Theorem 2**: probability-measure formulation for general `β > 0`. -/
theorem thrm_series_rep_gen_vervaat_of_prob_general {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    (γ : Vec d) {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}
    let X := shotNoiseSeries α β T θ γ (partialSumSeq E) V Y
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        shotNoiseTerm α β T θ (partialSumSeq E) V Y t i ω)
      (fun t ↦ X t ω) atTop (Icc 0 T)) ∧
    IsLevyProcessOn P T X ∧
    (∀ t ∈ Icc 0 T, HasLaw (X t)
      (alphaStarLaw α (ENNReal.ofReal ((α / β) * t) • ν')
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν')) (t • γ)) P) := by
  have hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞ :=
    lintegral_log_rpow_lt_top_of_isFiniteBDLM_smul_restrict_pos hθ hν'
  refine ⟨ae_tendstoUniformlyOn_shotNoiseSeries (V := V) hα hβ hT hθ γ hfin hE_meas hE_indep
      hE_law hY_law,
    isLevyProcessOn_shotNoiseSeries hα hβ hT hθ γ hν' hE_meas hE_indep hE_law hV_meas hV_indep
      hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep,
    fun t ht ↦ hasLaw_shotNoiseSeries hα hβ hT hθ ht.1 ht.2 γ hν' hE_meas hE_indep hE_law
      hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep⟩

/-- **Theorem 2 (General scaling)** (`GrabchakZhangArXiv.tex` lines 172–177, `thrm: series rep gen
Vervaat`): for any finite nonzero BDLM $\nu$ (`IsFiniteBDLM α ν`) and scaling $\beta > 0$,
`shotNoiseSeries α β T (ν.real univ) γ (partialSumSeq E) V Y` converges a.s. uniformly on
`[0, T]`, is a Lévy process on `[0, T]`, and satisfies
$X_t \sim L^*_\alpha((\alpha / \beta) t \nu, t\gamma)$. -/
theorem thrm_series_rep_gen_vervaat_general {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) (hν_ne : ν ≠ 0) (γ : Vec d)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let θ := ν.real Set.univ
    let X := shotNoiseSeries α β T θ γ (partialSumSeq E) V Y
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        shotNoiseTerm α β T θ (partialSumSeq E) V Y t i ω)
      (fun t ↦ X t ω) atTop (Icc 0 T)) ∧
    IsLevyProcessOn P T X ∧
    (∀ t ∈ Icc 0 T, HasLaw (X t)
      (alphaStarLaw α (ENNReal.ofReal ((α / β) * t) • ν)
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν)) (t • γ)) P) := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hθ : 0 < ν.real Set.univ := measure_real_univ_pos_of_ne_zero hν_ne
  have _ : IsProbabilityMeasure ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) :=
    isProbabilityMeasure_norm_bdlm hν_ne
  have hν'_eq : ENNReal.ofReal (ν.real Set.univ) •
      ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν).restrict {y : Vec d | 0 < ‖y‖} = ν :=
    smul_restrict_pos_norm_bdlm_eq hν hν_ne
  have hν' : IsFiniteBDLM α (ENNReal.ofReal (ν.real Set.univ) •
      ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν).restrict {y : Vec d | 0 < ‖y‖}) := by
    rw [hν'_eq]; exact hν
  simpa only [hν'_eq] using thrm_series_rep_gen_vervaat_of_prob_general hα hβ hT hθ γ hν'
    hE_meas hE_indep hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep

/-- **Theorem 2 (Repair A — literal series)** (`GrabchakZhangArXiv.tex` lines 172–177,
`eq: shot noise for Levy meas`, `β = 1`): the literal series in the paper satisfies
$X_t^{\mathrm{lit}} \sim L^*_\alpha(\alpha t \nu, t\gamma)$. -/
theorem thrm_series_rep_gen_vervaat_literal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) (hν_ne : ν ≠ 0) (γ : Vec d)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let θ := ν.real Set.univ
    let X := shotNoiseSeries α 1 T θ γ (partialSumSeq E) V Y
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        shotNoiseTerm α 1 T θ (partialSumSeq E) V Y t i ω)
      (fun t ↦ X t ω) atTop (Icc 0 T)) ∧
    IsLevyProcessOn P T X ∧
    (∀ t ∈ Icc 0 T, HasLaw (X t)
      (alphaStarLaw α (ENNReal.ofReal (α * t) • ν)
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν)) (t • γ)) P) := by
  simpa only [div_one] using thrm_series_rep_gen_vervaat_general hα zero_lt_one hT hν hν_ne γ
    hE_meas hE_indep hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep

/-- **Theorem 2 (Repair B — repaired exponent scaling)** (`GrabchakZhangArXiv.tex` lines 172–177,
`β = α`): scaling $\Gamma_i$ by $\alpha$ inside the exponential yields
$X_t^{\mathrm{rep}} \sim L^*_\alpha(t \nu, t\gamma)$. -/
theorem thrm_series_rep_gen_vervaat_repaired {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) (hν_ne : ν ≠ 0) (γ : Vec d)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let θ := ν.real Set.univ
    let X := shotNoiseSeries α α T θ γ (partialSumSeq E) V Y
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        shotNoiseTerm α α T θ (partialSumSeq E) V Y t i ω)
      (fun t ↦ X t ω) atTop (Icc 0 T)) ∧
    IsLevyProcessOn P T X ∧
    (∀ t ∈ Icc 0 T, HasLaw (X t)
      (alphaStarLaw α (ENNReal.ofReal t • ν)
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν)) (t • γ)) P) := by
  simpa only [div_self hα.ne', one_mul] using thrm_series_rep_gen_vervaat_general hα hα hT hν
    hν_ne γ hE_meas hE_indep hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep
    hE_VY_indep

/-- **Theorem 2 ($\alpha = 1$ product-of-uniforms representation)** (`GrabchakZhangArXiv.tex`
lines 177–181, `eq: shot noise for Levy meas alpha=1`): for $\alpha = 1$,
`prodUniformShotNoiseSeries` converges a.s. uniformly on `[0, T]`, is a Lévy process on `[0, T]`,
and satisfies $X_t \sim L^*_1(t\nu, t\gamma)$. -/
theorem thrm_series_rep_alpha_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM 1 ν) (hν_ne : ν ≠ 0) (γ : Vec d)
    {U V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hU_VY_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let θ := ν.real Set.univ
    let X := prodUniformShotNoiseSeries T θ γ U V Y
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        if V i ω ∈ Icc (0 : ℝ) (t / T) then
          ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ (T * θ)⁻¹) • Y i ω
        else 0)
      (fun t ↦ X t ω) atTop (Icc 0 T)) ∧
    IsLevyProcessOn P T X ∧
    (∀ t ∈ Icc 0 T, HasLaw (X t)
      (alphaStarLaw 1 (ENNReal.ofReal t • ν)
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_smul hν)) (t • γ)) P) := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hθ : 0 < ν.real Set.univ := measure_real_univ_pos_of_ne_zero hν_ne
  have _ : IsProbabilityMeasure ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) :=
    isProbabilityMeasure_norm_bdlm hν_ne
  have hν'_eq : ENNReal.ofReal (ν.real Set.univ) •
      ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν).restrict {y : Vec d | 0 < ‖y‖} = ν :=
    smul_restrict_pos_norm_bdlm_eq hν hν_ne
  have hν' : IsFiniteBDLM 1 (ENNReal.ofReal (ν.real Set.univ) •
      ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν).restrict {y : Vec d | 0 < ‖y‖}) := by
    rw [hν'_eq]; exact hν
  have hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖},
      ENNReal.ofReal (Real.log ‖y‖) ∂((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν)) < ∞ := by
    simpa only [Real.rpow_one] using
      lintegral_log_rpow_lt_top_of_isFiniteBDLM_smul_restrict_pos hθ hν'
  refine ⟨ae_tendstoUniformlyOn_prodUniformShotNoiseSeries hT hθ γ hfin hU_meas hU_indep hU_law
      hY_law,
    isLevyProcessOn_prodUniformShotNoiseSeries hT hθ γ hν' hU_meas hU_indep hU_law hV_meas
      hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hU_VY_indep,
    fun t ht ↦ ?_⟩
  simpa only [hν'_eq] using hasLaw_prodUniformShotNoiseSeries hT hθ ht.1 ht.2 γ hν' hU_meas
    hU_indep hU_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hU_VY_indep

/-- **Atom-at-zero extension** (`GrabchakZhangArXiv.tex` lines 184–192): even when $\nu_1'(\{0\})$
is nonzero, the shot noise series with $Y'_i \sim \nu_1'$ converges a.s. uniformly on `[0, T]`,
is a Lévy process on `[0, T]`, and satisfies
$X'_t \sim L^*_\alpha((\alpha / \beta) t \nu', t\gamma')$ where
$\nu'(\mathrm{d}y) = \theta \mathbf{1}_{\{\|y\| > 0\}} \nu_1'(\mathrm{d}y)$. -/
theorem shotNoiseSeries_with_atom_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (γ' : Vec d)
    {ν₁' : Measure (Vec d)} [IsProbabilityMeasure ν₁']
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁') < ∞)
    {E V : ℕ → Ω → ℝ} {Y' : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY'_meas : ∀ i, Measurable (Y' i)) (hY'_indep : iIndepFun Y' P)
    (hY'_law : ∀ i, HasLaw (Y' i) ν₁' P)
    (hVY'_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y' i ω) P)
    (hE_VY'_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y' i ω)) P) :
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁'.restrict {y : Vec d | 0 < ‖y‖}
    let hν' : IsFiniteBDLM α ν' := isFiniteBDLM_smul_restrict_pos_of_lintegral θ hfin
    let X' := shotNoiseSeries α β T θ γ' (partialSumSeq E) V Y'
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ' + ∑ i ∈ Finset.range N,
        shotNoiseTerm α β T θ (partialSumSeq E) V Y' t i ω)
      (fun t ↦ X' t ω) atTop (Icc 0 T)) ∧
    IsLevyProcessOn P T X' ∧
    (∀ t ∈ Icc 0 T, HasLaw (X' t)
      (alphaStarLaw α (ENNReal.ofReal ((α / β) * t) • ν')
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν')) (t • γ')) P) :=
  thrm_series_rep_gen_vervaat_of_prob_general hα hβ hT hθ γ'
    (isFiniteBDLM_smul_restrict_pos_of_lintegral θ hfin)
    hE_meas hE_indep hE_law hV_meas hV_indep hV_law hY'_meas hY'_indep hY'_law hVY'_indep
    hE_VY'_indep

/-- **Atom-at-zero thinning and time-rescaling identity** (`GrabchakZhangArXiv.tex` lines 188–192):
when $u = \nu_1'(\{0\}) < 1$, conditioning $Y'_i$ on $Y'_i \neq 0$ produces
$\nu_1(\mathrm{d}y) = (1 - u)^{-1} \mathbf{1}_{\{\|y\| > 0\}} \nu_1'(\mathrm{d}y)$ and
$\nu = \theta \nu_1$, with $Y'_i \mathbf{1}_{[0, t/T]}(V'_i) \stackrel{d}{=}
Y_i \mathbf{1}_{[0, (1 - u) t / T]}(V_i)$ and $X'_t \stackrel{d}{=} X_{t(1 - u)}$. -/
theorem identDistrib_shotNoiseSeries_atom_zero_rescaled {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (γ' : Vec d)
    {ν₁' : Measure (Vec d)} [IsProbabilityMeasure ν₁'] (hu_lt : ν₁'.real {0} < 1)
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁') < ∞)
    {E' V' : ℕ → Ω → ℝ} {Y' : ℕ → Ω → Vec d}
    (hE'_meas : ∀ k, Measurable (E' k)) (hE'_indep : iIndepFun E' P)
    (hE'_law : ∀ k, HasLaw (E' k) (expMeasure 1) P)
    (hV'_meas : ∀ i, Measurable (V' i)) (hV'_indep : iIndepFun V' P)
    (hV'_law : ∀ i, HasLaw (V' i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY'_meas : ∀ i, Measurable (Y' i)) (hY'_indep : iIndepFun Y' P)
    (hY'_law : ∀ i, HasLaw (Y' i) ν₁' P)
    (hVY'_indep : IndepFun (fun ω i ↦ V' i ω) (fun ω i ↦ Y' i ω) P)
    (hE_VY'_indep : IndepFun (fun ω i ↦ E' i ω) (fun ω i ↦ (V' i ω, Y' i ω)) P)
    {E V : ℕ → Ω' → ℝ} {Y : ℕ → Ω' → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E Q)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) Q)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V Q)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) Q)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hY_law : ∀ i, HasLaw (Y i)
      ((ENNReal.ofReal (1 - ν₁'.real {0}))⁻¹ • ν₁'.restrict {y : Vec d | 0 < ‖y‖}) Q)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) Q)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) Q) :
    let u := ν₁'.real {0}
    let ν₁ := (ENNReal.ofReal (1 - u))⁻¹ • ν₁'.restrict {y : Vec d | 0 < ‖y‖}
    let ν := ENNReal.ofReal θ • ν₁
    let γ := (1 - u)⁻¹ • γ'
    IsProbabilityMeasure ν₁ ∧ IsFiniteBDLM α ν ∧ ν.real Set.univ = θ ∧
    (∀ t ∈ Icc 0 T, ∀ i : ℕ,
      IdentDistrib
        (fun ω ↦ if V' i ω ∈ Icc (0 : ℝ) (t / T) then Y' i ω else 0)
        (fun ω ↦ if V i ω ∈ Icc (0 : ℝ) ((1 - u) * t / T) then Y i ω else 0) P Q) ∧
    (∀ t ∈ Icc 0 T,
      IdentDistrib
        (shotNoiseSeries α β T θ γ' (partialSumSeq E') V' Y' t)
        (shotNoiseSeries α β T θ γ (partialSumSeq E) V Y ((1 - u) * t)) P Q) := by
  intro u ν₁ ν γ
  have hP := hE'_indep.isProbabilityMeasure
  have hQ := hE_indep.isProbabilityMeasure
  have hu_nn : 0 ≤ u := measureReal_nonneg
  have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1mu_le : 1 - u ≤ 1 := sub_le_self 1 hu_nn
  have hcomp_pos : ({y : Vec d | 0 < ‖y‖} : Set (Vec d))ᶜ = {0} := by
    ext y; simp [norm_pos_iff]
  have hν₁'_pos : ν₁' {y : Vec d | 0 < ‖y‖} = ENNReal.ofReal (1 - u) := by
    have hcompl : ν₁' {y : Vec d | 0 < ‖y‖} = 1 - ν₁' {0} := by
      rw [← compl_compl {y : Vec d | 0 < ‖y‖}, hcomp_pos,
        measure_compl (measurableSet_singleton 0) (measure_ne_top ν₁' _), measure_univ]
    have hu_eq : ENNReal.ofReal u = ν₁' {0} := by
      dsimp only [u]
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν₁' _)]
    rw [hcompl, ENNReal.ofReal_sub 1 hu_nn, ENNReal.ofReal_one, hu_eq]
  have hprob_ν₁ : IsProbabilityMeasure ν₁ := ⟨by
    dsimp [ν₁]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hν₁'_pos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1mu_pos).ne' ENNReal.ofReal_ne_top]⟩
  have hν_eq : ν = (ENNReal.ofReal (1 - u))⁻¹ •
      (ENNReal.ofReal θ • ν₁'.restrict {y : Vec d | 0 < ‖y‖}) := by
    dsimp [ν, ν₁]; rw [smul_comm]
  have hν'_bdlm : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁'.restrict {y : Vec d | 0 < ‖y‖}) :=
    isFiniteBDLM_smul_restrict_pos_of_lintegral θ hfin
  have hν_bdlm : IsFiniteBDLM α ν := by
    rw [hν_eq, ← ENNReal.ofReal_inv_of_pos h1mu_pos]
    exact isFiniteBDLM_smul hν'_bdlm
  have hν_univ : ν.real Set.univ = θ := by
    dsimp [ν]
    rw [Measure.real_def, smul_apply, smul_eq_mul, hprob_ν₁.measure_univ, mul_one,
      ENNReal.toReal_ofReal hθ.le]
  refine ⟨hprob_ν₁, hν_bdlm, hν_univ, fun t ht i ↦ ?_, fun t ht ↦ ?_⟩
  · have hm_L : Measurable fun ω ↦ if V' i ω ∈ Icc (0 : ℝ) (t / T) then Y' i ω else 0 :=
      Measurable.ite ((hV'_meas i) measurableSet_Icc) (hY'_meas i) measurable_const
    have hm_R : Measurable fun ω ↦
        if V i ω ∈ Icc (0 : ℝ) ((1 - u) * t / T) then Y i ω else 0 :=
      Measurable.ite ((hV_meas i) measurableSet_Icc) (hY_meas i) measurable_const
    refine ⟨hm_L.aemeasurable, hm_R.aemeasurable, ?_⟩
    have _ : IsProbabilityMeasure (P.map fun ω ↦
        if V' i ω ∈ Icc (0 : ℝ) (t / T) then Y' i ω else 0) :=
      (Measure.isProbabilityMeasure_map_iff hm_L.aemeasurable).mpr hP
    have _ : IsProbabilityMeasure (Q.map fun ω ↦
        if V i ω ∈ Icc (0 : ℝ) ((1 - u) * t / T) then Y i ω else 0) :=
      (Measure.isProbabilityMeasure_map_iff hm_R.aemeasurable).mpr hQ
    have hV'Y'_i : IndepFun (V' i) (Y' i) P :=
      hVY'_indep.comp (measurable_pi_apply i) (measurable_pi_apply i)
    have hVY_i : IndepFun (V i) (Y i) Q :=
      hVY_indep.comp (measurable_pi_apply i) (measurable_pi_apply i)
    have hnot0 : ∀ {B : Set (Vec d)}, MeasurableSet B → (0 : Vec d) ∉ B →
        (P.map fun ω ↦ if V' i ω ∈ Icc (0 : ℝ) (t / T) then Y' i ω else 0) B =
          (Q.map fun ω ↦ if V i ω ∈ Icc (0 : ℝ) ((1 - u) * t / T) then Y i ω else 0) B := by
      intro B hB h0B
      have hL_set : ((fun ω ↦ if V' i ω ∈ Icc (0 : ℝ) (t / T) then Y' i ω else 0) ⁻¹' B) =
          V' i ⁻¹' Icc (0 : ℝ) (t / T) ∩ Y' i ⁻¹' B := by
        ext ω; simp only [mem_preimage, mem_inter_iff]
        by_cases hV : V' i ω ∈ Icc (0 : ℝ) (t / T) <;> simp [hV, h0B]
      have hR_set :
          ((fun ω ↦ if V i ω ∈ Icc (0 : ℝ) ((1 - u) * t / T) then Y i ω else 0) ⁻¹' B) =
          V i ⁻¹' Icc (0 : ℝ) ((1 - u) * t / T) ∩ Y i ⁻¹' B := by
        ext ω; simp only [mem_preimage, mem_inter_iff]
        by_cases hV : V i ω ∈ Icc (0 : ℝ) ((1 - u) * t / T) <;> simp [hV, h0B]
      rw [Measure.map_apply hm_L hB, Measure.map_apply hm_R hB, hL_set, hR_set,
        (indepFun_iff_measure_inter_preimage_eq_mul.mp hV'Y'_i) _ _ measurableSet_Icc hB,
        (indepFun_iff_measure_inter_preimage_eq_mul.mp hVY_i) _ _ measurableSet_Icc hB,
        ← Measure.map_apply (hV'_meas i) measurableSet_Icc, (hV'_law i).map_eq,
        ← Measure.map_apply (hY'_meas i) hB, (hY'_law i).map_eq,
        ← Measure.map_apply (hV_meas i) measurableSet_Icc, (hV_law i).map_eq,
        ← Measure.map_apply (hY_meas i) hB, (hY_law i).map_eq]
      have hU_Icc : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
          TauCeti.Probability.uniformMeasure 0 1 (Icc 0 r) = ENNReal.ofReal r := by
        intro r hr0 hr1
        have hinter : Icc (0 : ℝ) r ∩ Ioc 0 1 = Ioc 0 r := by
          ext v; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1, h2.trans hr1⟩⟩
        rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
        simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
      have hB_pos : B ∩ {y : Vec d | 0 < ‖y‖} = B := by
        ext y; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
        intro hy; exact norm_pos_iff.mpr fun hy0 ↦ h0B (hy0 ▸ hy)
      rw [hU_Icc (t / T) (div_nonneg ht.1 hT.le) ((div_le_one hT).mpr ht.2),
        hU_Icc ((1 - u) * t / T) (div_nonneg (mul_nonneg h1mu_pos.le ht.1) hT.le)
          ((div_le_one hT).mpr (by nlinarith [ht.1, ht.2, h1mu_le]))]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hB, hB_pos, ← mul_assoc]
      have hr : ENNReal.ofReal ((1 - u) * t / T) * (ENNReal.ofReal (1 - ν₁'.real {0}))⁻¹ =
          ENNReal.ofReal (t / T) := by
        change ENNReal.ofReal ((1 - u) * t / T) * (ENNReal.ofReal (1 - u))⁻¹ =
          ENNReal.ofReal (t / T)
        rw [← ENNReal.ofReal_inv_of_pos h1mu_pos,
          ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg h1mu_pos.le ht.1) hT.le)]
        congr 1
        field_simp [h1mu_pos.ne']
      rw [hr]
    ext B hB
    by_cases h0B : (0 : Vec d) ∈ B
    · rw [← compl_compl B, measure_compl hB.compl (measure_ne_top _ _),
        measure_compl hB.compl (measure_ne_top _ _), hnot0 hB.compl (by simp [h0B]),
        measure_univ, measure_univ]
    · exact hnot0 hB h0B
  · have ht_sc : (1 - u) * t ∈ Icc 0 T :=
      ⟨mul_nonneg h1mu_pos.le ht.1, by nlinarith [ht.1, ht.2, h1mu_le]⟩
    have hlaw_L := (shotNoiseSeries_with_atom_zero hα hβ hT hθ γ' hfin hE'_meas hE'_indep hE'_law
      hV'_meas hV'_indep hV'_law hY'_meas hY'_indep hY'_law hVY'_indep hE_VY'_indep).2.2 t ht
    have hν₁_pos : ν₁.restrict {y : Vec d | 0 < ‖y‖} = ν₁ := by
      refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
      have hcomp_not : {y : Vec d | y ∉ {y : Vec d | 0 < ‖y‖}} = {0} := by
        ext y; simp [norm_pos_iff]
      rw [hcomp_not]; dsimp [ν₁]
      rw [smul_apply, Measure.restrict_apply (measurableSet_singleton 0)]
      have hemp : ({0} : Set (Vec d)) ∩ {y : Vec d | 0 < ‖y‖} = ∅ := by ext x; simp
      rw [hemp, measure_empty, smul_zero]
    have hν_bdlm' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}) := by
      rw [hν₁_pos]; exact hν_bdlm
    have hlaw_R := (thrm_series_rep_gen_vervaat_of_prob_general hα hβ hT hθ γ hν_bdlm'
      hE_meas hE_indep hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep
      hE_VY_indep).2.2 ((1 - u) * t) ht_sc
    have hmeas_L : Measurable (shotNoiseSeries α β T θ γ' (partialSumSeq E') V' Y' t) :=
      measurable_shotNoiseSeries α β T θ γ' (measurable_partialSumSeq hE'_meas) hV'_meas
        hY'_meas t
    have hmeas_R : Measurable (shotNoiseSeries α β T θ γ (partialSumSeq E) V Y ((1 - u) * t)) :=
      measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas _
    refine ⟨hmeas_L.aemeasurable, hmeas_R.aemeasurable, ?_⟩
    rw [hlaw_L.map_eq, hlaw_R.map_eq]
    have hdrift_eq : ((1 - u) * t) • γ = t • γ' := by
      dsimp [γ]; rw [smul_smul]; congr 1; field_simp [h1mu_pos.ne']
    have hmeas_eq : ENNReal.ofReal ((α / β) * ((1 - u) * t)) •
        (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}) =
        ENNReal.ofReal ((α / β) * t) • (ENNReal.ofReal θ • ν₁'.restrict {y : Vec d | 0 < ‖y‖}) := by
      dsimp only [ν] at hν_eq
      rw [hν₁_pos, hν_eq, smul_comm (ENNReal.ofReal _), smul_smul,
        ← ENNReal.ofReal_inv_of_pos h1mu_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr h1mu_pos.le),
        show (1 - u)⁻¹ * ((α / β) * ((1 - u) * t)) = (α / β) * t by field_simp [h1mu_pos.ne']]
    simp_rw [alphaStarLaw_def, hdrift_eq, hmeas_eq]

/-! ### 2. Canonical product-space non-vacuity witnesses -/

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P P') {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  have _ : IsProbabilityMeasure P' := hind.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro S
  have hm : ∀ i : S, AEMeasurable (fun ω ↦ f i.1 (π ω)) P := fun i ↦
    ((hf i.1).comp hπ.measurable).aemeasurable
  change iIndepFun (fun (i : S) ω ↦ f i.1 (π ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hmap1 : P.map (fun ω (i : S) ↦ f i.1 (π ω)) = P'.map (fun ω' (i : S) ↦ f i.1 ω') := by
    rw [← hπ.map_eq, Measure.map_map (measurable_pi_iff.mpr fun i ↦ hf i.1) hπ.measurable]
    rfl
  have hmap2 : ∀ i : S, P.map (fun ω ↦ f i.1 (π ω)) = P'.map (f i.1) := fun i ↦ by
    rw [← hπ.map_eq, Measure.map_map (hf i.1) hπ.measurable]; rfl
  simp_rw [hmap1, hmap2]
  exact ((iIndepFun_iff_finset.mp hind) S).map_fun_eq_pi_map fun i ↦ (hf i.1).aemeasurable

/-- **Non-vacuity witness for Theorem 2**: for every $\alpha, \beta, T > 0$, finite nonzero BDLM
$\nu$ on $\mathbb{R}^d$, and drift $\gamma \in \mathbb{R}^d$, there exist a probability space and
independent sequences `(E, V, Y)` satisfying all hypotheses and conclusions of Theorem 2. -/
theorem exists_shotNoise_series_rep_of_bdlm {d : ℕ} {α β T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) (hν_ne : ν ≠ 0) (γ : Vec d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (E k)) ∧ iIndepFun E P ∧
      (∀ k, HasLaw (E k) (expMeasure 1) P) ∧
      (∀ i, Measurable (V i)) ∧ iIndepFun V P ∧
      (∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      (∀ i, Measurable (Y i)) ∧ iIndepFun Y P ∧
      (∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P) ∧
      IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P ∧
      IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P ∧
      IsLevyProcessOn P T (shotNoiseSeries α β T (ν.real Set.univ) γ (partialSumSeq E) V Y) ∧
      (∀ t ∈ Icc 0 T,
        HasLaw (shotNoiseSeries α β T (ν.real Set.univ) γ (partialSumSeq E) V Y t)
          (alphaStarLaw α (ENNReal.ofReal ((α / β) * t) • ν)
            (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν)) (t • γ)) P) := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  let ν₁ : Measure (Vec d) := (ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν
  have _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_norm_bdlm hν_ne
  let Ω := (ℕ → ℝ≥0) × (ℕ → ℝ) × (ℕ → Vec d)
  let P_E : Measure (ℕ → ℝ≥0) := ProbabilityTheory.unitExpSeqLaw
  let P_V : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let P_Y : Measure (ℕ → Vec d) := Measure.infinitePi fun _ : ℕ ↦ ν₁
  let P : Measure Ω := P_E.prod (P_V.prod P_Y)
  have _ : IsProbabilityMeasure P := inferInstance
  let E : ℕ → Ω → ℝ := fun k ω ↦ (ω.1 k : ℝ)
  let V : ℕ → Ω → ℝ := fun k ω ↦ ω.2.1 k
  let Y : ℕ → Ω → Vec d := fun k ω ↦ ω.2.2 k
  have hE_meas : ∀ k, Measurable (E k) := fun k ↦
    measurable_coe_nnreal_real.comp ((measurable_pi_apply k).comp measurable_fst)
  have hV_meas : ∀ k, Measurable (V k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hmp_E : MeasurePreserving Prod.fst P P_E := measurePreserving_fst
  have hmp_V : MeasurePreserving (fun ω : Ω ↦ ω.2.1) P P_V :=
    (measurePreserving_fst (μ := P_V) (ν := P_Y)).comp measurePreserving_snd
  have hmp_Y : MeasurePreserving (fun ω : Ω ↦ ω.2.2) P P_Y :=
    (measurePreserving_snd (μ := P_V) (ν := P_Y)).comp measurePreserving_snd
  have hE_indep_base : iIndepFun (fun k (e : ℕ → ℝ≥0) ↦ (e k : ℝ)) P_E := by
    have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
    have h1 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦
      TauCeti.Probability.nnrealExpMeasure 1)
    rw [← ProbabilityTheory.unitExpSeqLaw_def] at h1
    exact h1.comp (fun _ ↦ NNReal.toReal) fun _ ↦ measurable_coe_nnreal_real
  have hE_indep : iIndepFun E P := iIndepFun_comp_measurePreserving hmp_E
    (fun k ↦ measurable_coe_nnreal_real.comp (measurable_pi_apply k)) hE_indep_base
  have hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P := fun k ↦ by
    have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
    have hev : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω k) (TauCeti.Probability.nnrealExpMeasure 1) P_E := by
      dsimp only [P_E]
      rw [ProbabilityTheory.unitExpSeqLaw_def]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦
        TauCeti.Probability.nnrealExpMeasure 1) k).hasLaw
    have hmap : (TauCeti.Probability.nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
      rw [TauCeti.Probability.nnrealExpMeasure_def,
        Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      exact Real.coe_toNNReal x hx.le
    have hE_base : HasLaw (fun e : ℕ → ℝ≥0 ↦ (e k : ℝ)) (expMeasure 1) P_E := by
      simpa only [hmap] using
        (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure 1)
          measurable_coe_nnreal_real.aemeasurable).fun_comp hev
    exact hE_base.fun_comp hmp_E.hasLaw
  have hV_indep : iIndepFun V P := iIndepFun_comp_measurePreserving hmp_V measurable_pi_apply
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P := fun i ↦
    (measurePreserving_eval_infinitePi _ i).hasLaw.fun_comp hmp_V.hasLaw
  have hY_indep : iIndepFun Y P := iIndepFun_comp_measurePreserving hmp_Y measurable_pi_apply
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hY_law : ∀ i, HasLaw (Y i) ν₁ P := fun i ↦
    (measurePreserving_eval_infinitePi _ i).hasLaw.fun_comp hmp_Y.hasLaw
  have hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hV_meas).aemeasurable
      (measurable_pi_iff.mpr hY_meas).aemeasurable]
    have heq : (fun ω : Ω ↦ (fun i ↦ V i ω, fun i ↦ Y i ω)) = Prod.snd := by ext ω <;> rfl
    have hV_eq : P.map (fun ω i ↦ V i ω) = P_V := hmp_V.map_eq
    have hY_eq : P.map (fun ω i ↦ Y i ω) = P_Y := hmp_Y.map_eq
    rw [heq, hV_eq, hY_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P :=
    indepFun_prod (measurable_pi_iff.mpr fun k ↦
        measurable_coe_nnreal_real.comp (measurable_pi_apply k))
      (measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k).comp measurable_fst |>.prodMk
          ((measurable_pi_apply k).comp measurable_snd))
  have hthm := thrm_series_rep_gen_vervaat_general hα hβ hT hν hν_ne γ hE_meas hE_indep hE_law
    hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep
  exact ⟨Ω, inferInstance, P, E, V, Y, inferInstance, hE_meas, hE_indep, hE_law,
    hV_meas, hV_indep, hV_law, hY_meas, hY_indep, hY_law, hVY_indep, hE_VY_indep,
    hthm.2.1, hthm.2.2⟩

/-- Concrete non-vacuity witness for Theorem 2 on $\mathbb{R}^1$ with $\nu = \delta_1$,
$\alpha = 1$, $T = 1$, $\gamma = 0$. -/
theorem exists_shotNoise_series_rep_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec 1),
      IsProbabilityMeasure P ∧
      IsLevyProcessOn P 1 (shotNoiseSeries 1 1 1 1 0 (partialSumSeq E) V Y) ∧
      HasLaw (shotNoiseSeries 1 1 1 1 0 (partialSumSeq E) V Y 1)
        (alphaStarLaw 1 (Measure.dirac (WithLp.toLp 2 ![1]))
          (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (by
            refine isFiniteBDLM_iff.mpr ⟨inferInstance, isBDLM_iff.mpr ⟨?_, ?_⟩⟩
            · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
            · have hm2 : MeasurableSet {x : Vec 1 | ‖x‖ ≤ 2} :=
                measurableSet_le measurable_norm measurable_const
              have hm2' : MeasurableSet {x : Vec 1 | 2 < ‖x‖} :=
                measurableSet_lt measurable_const measurable_norm
              rw [restrict_dirac' hm2, restrict_dirac' hm2']
              have hnorm : ‖(WithLp.toLp 2 ![1] : Vec 1)‖ = 1 := by
                rw [EuclideanSpace.norm_eq]; simp
              simp [hnorm])) 0) P := by
  let ν : Measure (Vec 1) := Measure.dirac (WithLp.toLp 2 ![1])
  have hν : IsFiniteBDLM 1 ν := by
    refine isFiniteBDLM_iff.mpr ⟨inferInstance, isBDLM_iff.mpr ⟨?_, ?_⟩⟩
    · simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _)]
    · have hm2 : MeasurableSet {x : Vec 1 | ‖x‖ ≤ 2} :=
        measurableSet_le measurable_norm measurable_const
      have hm2' : MeasurableSet {x : Vec 1 | 2 < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      rw [restrict_dirac' hm2, restrict_dirac' hm2']
      have hnorm : ‖(WithLp.toLp 2 ![1] : Vec 1)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      simp [hnorm]
  have hν_ne : ν ≠ 0 := by simp [ν]
  obtain ⟨Ω, _, P, E, V, Y, hP, _, _, _, _, _, _, _, _, _, _, _, hlevy, hlaw⟩ :=
    exists_shotNoise_series_rep_of_bdlm zero_lt_one zero_lt_one zero_lt_one hν hν_ne 0
  have huniv : ν.real Set.univ = 1 := by simp [ν]
  rw [huniv] at hlevy hlaw
  refine ⟨Ω, inferInstance, P, E, V, Y, hP, hlevy, ?_⟩
  have h1 := hlaw 1 ⟨zero_le_one, le_rfl⟩
  simpa only [div_one, mul_one, ENNReal.ofReal_one, one_smul, smul_zero] using h1

/-- Concrete non-vacuity witness for the $\alpha = 1$ product-of-uniforms series
`prodUniformShotNoiseSeries` on $\mathbb{R}^1$ with $\nu = \delta_1$. -/
theorem exists_prodUniformShotNoise_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec 1),
      IsProbabilityMeasure P ∧
      IsLevyProcessOn P 1 (prodUniformShotNoiseSeries 1 1 0 U V Y) ∧
      HasLaw (prodUniformShotNoiseSeries 1 1 0 U V Y 1)
        (alphaStarLaw 1 (Measure.dirac (WithLp.toLp 2 ![1]))
          (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (by
            refine isFiniteBDLM_iff.mpr ⟨inferInstance, isBDLM_iff.mpr ⟨?_, ?_⟩⟩
            · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
            · have hm2 : MeasurableSet {x : Vec 1 | ‖x‖ ≤ 2} :=
                measurableSet_le measurable_norm measurable_const
              have hm2' : MeasurableSet {x : Vec 1 | 2 < ‖x‖} :=
                measurableSet_lt measurable_const measurable_norm
              rw [restrict_dirac' hm2, restrict_dirac' hm2']
              have hnorm : ‖(WithLp.toLp 2 ![1] : Vec 1)‖ = 1 := by
                rw [EuclideanSpace.norm_eq]; simp
              simp [hnorm])) 0) P := by
  let ν : Measure (Vec 1) := Measure.dirac (WithLp.toLp 2 ![1])
  have hν : IsFiniteBDLM 1 ν := by
    refine isFiniteBDLM_iff.mpr ⟨inferInstance, isBDLM_iff.mpr ⟨?_, ?_⟩⟩
    · simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _)]
    · have hm2 : MeasurableSet {x : Vec 1 | ‖x‖ ≤ 2} :=
        measurableSet_le measurable_norm measurable_const
      have hm2' : MeasurableSet {x : Vec 1 | 2 < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      rw [restrict_dirac' hm2, restrict_dirac' hm2']
      have hnorm : ‖(WithLp.toLp 2 ![1] : Vec 1)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      simp [hnorm]
  have hν_ne : ν ≠ 0 := by simp [ν]
  let Ω := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → Vec 1)
  let P_U : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let P_V : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let P_Y : Measure (ℕ → Vec 1) := Measure.infinitePi fun _ : ℕ ↦ ν
  let P : Measure Ω := P_U.prod (P_V.prod P_Y)
  have _ : IsProbabilityMeasure P := inferInstance
  let U : ℕ → Ω → ℝ := fun k ω ↦ ω.1 k
  let V : ℕ → Ω → ℝ := fun k ω ↦ ω.2.1 k
  let Y : ℕ → Ω → Vec 1 := fun k ω ↦ ω.2.2 k
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hV_meas : ∀ k, Measurable (V k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hmp_U : MeasurePreserving Prod.fst P P_U := measurePreserving_fst
  have hmp_V : MeasurePreserving (fun ω : Ω ↦ ω.2.1) P P_V :=
    (measurePreserving_fst (μ := P_V) (ν := P_Y)).comp measurePreserving_snd
  have hmp_Y : MeasurePreserving (fun ω : Ω ↦ ω.2.2) P P_Y :=
    (measurePreserving_snd (μ := P_V) (ν := P_Y)).comp measurePreserving_snd
  have hU_indep : iIndepFun U P := iIndepFun_comp_measurePreserving hmp_U measurable_pi_apply
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P := fun k ↦
    (measurePreserving_eval_infinitePi _ k).hasLaw.fun_comp hmp_U.hasLaw
  have hV_indep : iIndepFun V P := iIndepFun_comp_measurePreserving hmp_V measurable_pi_apply
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P := fun i ↦
    (measurePreserving_eval_infinitePi _ i).hasLaw.fun_comp hmp_V.hasLaw
  have hY_indep : iIndepFun Y P := iIndepFun_comp_measurePreserving hmp_Y measurable_pi_apply
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have huniv : ν.real Set.univ = 1 := by simp [ν]
  have hν_eq : (ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν = ν := by simp [huniv]
  have hY_law : ∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P := fun i ↦ by
    rw [hν_eq]; exact (measurePreserving_eval_infinitePi _ i).hasLaw.fun_comp hmp_Y.hasLaw
  have hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hV_meas).aemeasurable
      (measurable_pi_iff.mpr hY_meas).aemeasurable]
    have heq : (fun ω : Ω ↦ (fun i ↦ V i ω, fun i ↦ Y i ω)) = Prod.snd := by ext ω <;> rfl
    rw [heq, hmp_V.map_eq, hmp_Y.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hU_VY_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ (V i ω, Y i ω)) P :=
    indepFun_prod (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)
      (measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k).comp measurable_fst |>.prodMk
          ((measurable_pi_apply k).comp measurable_snd))
  have hthm := thrm_series_rep_alpha_one zero_lt_one hν hν_ne 0 hU_meas hU_indep hU_law
    hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hU_VY_indep
  rw [huniv] at hthm
  refine ⟨Ω, inferInstance, P, U, V, Y, inferInstance, hthm.2.1, ?_⟩
  simpa only [ENNReal.ofReal_one, one_smul, smul_zero] using hthm.2.2 1 ⟨zero_le_one, le_rfl⟩

end

end Papers.arxiv_2305_18634
