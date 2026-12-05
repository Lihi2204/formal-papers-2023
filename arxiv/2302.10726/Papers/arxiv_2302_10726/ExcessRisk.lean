module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v1),
   https://arxiv.org/abs/2302.10726v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import Papers.arxiv_2302_10726.ExpMoment

import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2302_10726.Properties
import Papers.arxiv_2302_10726.Symmetrization
import Papers.arxiv_2302_10726.SymmetrizationEnvelope

/-!
# High-Probability Excess Risk Bound under Local Norms (Theorem `th:excess_risk`)

This module proves the main theorem (`th:excess_risk`) of Puchkin and Zhivotovskiy (2023),
*Exploring Local Norms in Exp-concave Statistical Learning* (`arXiv:2302.10726v1`, COLT 2023),
completely under standard Lean axioms:

* `exists_isPopMinimizer_of_isCompact`: existence of a population risk minimizer
  $w^* \in \mathcal{W}$ on any compact set $\mathcal{W}$ under `HasLocalNormCondition`.
* `ae_exists_isERM_of_isCompact`: almost sure existence of an empirical risk minimizer
  $\widehat{w} \in \mathcal{W}$ on compact $\mathcal{W}$ under `HasLocalNormCondition`.
* `excessRiskCoeff`, `excessRisk_high_prob_bound`, `excessRisk_high_prob_bound_of_selector`: for
  any compact convex $\mathcal{W} \subset \mathbb{R}^d$, under `HasLocalNormCondition P W f H σ L`,
  for every $\delta \in (0, 1)$, with probability at least $1 - \delta$ over $S \sim P^{\otimes n}$,
  every empirical risk minimizer
  $\widehat{w} \in \mathrm{argmin}_{w \in \mathcal{W}} \widehat{F}(w)$ satisfies
  $F(\widehat{w}) - \min_{w \in \mathcal{W}} F(w) \le C_{\mathrm{risk}}
  \frac{L^2 (d + \log(1 / \delta))}{\sigma n}$.

## Main declarations

* `Papers.arxiv_2302_10726.exists_isPopMinimizer_of_isCompact`: existence of `wStar` minimizing
  `populationRisk P f` on compact `W`.
* `Papers.arxiv_2302_10726.ae_exists_isERM_of_isCompact`: almost sure existence of an ERM on
  compact `W`.
* `Papers.arxiv_2302_10726.excessRiskCoeff`: explicit universal constant
  `128 * Real.exp 1 * expMomentCoeff`.
* `excessRisk_high_prob_bound`: high-probability excess risk bound producing a `MeasurableSet`
  event of probability at least
  `1 - ENNReal.ofReal δ` on which every `wHat` with `IsERM f W S wHat` satisfies the optimal
  `O(L^2 * (d + log(1/δ)) / (σ * n))` bound.
* `Papers.arxiv_2302_10726.excessRisk_high_prob_bound_of_selector`: selector version for any
  almost surely ERM estimator `wHat : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)`.

## Source correspondence

* `main.tex`:
  - : `exists_isPopMinimizer_of_isCompact`.
  - : `ae_exists_isERM_of_isCompact`.
  -  (lines 188–195) and Section  (lines 302–315):
    `excessRiskCoeff`, `excessRisk_high_prob_bound`, `excessRisk_high_prob_bound_of_selector`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Existence of Population and Empirical Risk Minimizers on Compact Sets -/

section MinimizerExistence

variable {d n : ℕ} {𝒵 : Type*}

/-- On a compact set `W`, `HasLocalNormCondition P W f H σ L` guarantees the existence of a
population risk minimizer `wStar ∈ W`. -/
theorem exists_isPopMinimizer_of_isCompact [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L) :
    ∃ wStar : EuclideanSpace ℝ (Fin d), IsPopMinimizer P f W wStar := by
  obtain ⟨_, _, hW_ne, _, _, _, _, _, _, _, _, _⟩ := hasLocalNormCondition_iff.mp h
  have hcont := continuousOn_populationRisk_of_hasLocalNormCondition h
  obtain ⟨wStar, hwStar, hmin⟩ := hW_comp.exists_isMinOn hW_ne hcont
  exact ⟨wStar, isPopMinimizer_iff.mpr ⟨hwStar, fun w hw ↦ hmin hw⟩⟩

/-- Samplewise existence of an empirical risk minimizer on a nonempty compact set `W` under
positive-semidefinite `H` and empirical $L_2$-Lipschitzness. -/
theorem exists_isERM_of_isCompact {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_comp : IsCompact W) (hW_ne : W.Nonempty) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵}
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v)) :
    ∃ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat := by
  have hcont := continuousOn_empiricalRisk_of_empiricalExpectation_sq_le hH hL hlip
  obtain ⟨wHat, hwHat, hmin⟩ := hW_comp.exists_isMinOn hW_ne hcont
  exact ⟨wHat, isERM_iff.mpr ⟨hwHat, fun w hw ↦ hmin hw⟩⟩

/-- Almost sure existence of an empirical risk minimizer on a compact set `W` under
`HasLocalNormCondition`. -/
theorem ae_exists_isERM_of_isCompact [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∃ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat := by
  obtain ⟨_, _, hW_ne, _, _, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  filter_upwards [hae] with S hS
  exact exists_isERM_of_isCompact hW_comp hW_ne (hH_psd S) hL.le hS.2

end MinimizerExistence

/-! ### 2. Main High-Probability Excess Risk Bound (Theorem `th:excess_risk`) -/

section MainTheorem

variable {d n : ℕ} {𝒵 : Type*}

/-- Explicit universal constant `128 * Real.exp 1 * expMomentCoeff` in Theorem `th:excess_risk`. -/
noncomputable def excessRiskCoeff : ℝ :=
  128 * Real.exp 1 * expMomentCoeff

/-- Definitional expansion of `excessRiskCoeff`. -/
theorem excessRiskCoeff_def :
    excessRiskCoeff = 128 * Real.exp 1 * expMomentCoeff := by rfl

/-- Positivity of `excessRiskCoeff`. -/
theorem excessRiskCoeff_pos : 0 < excessRiskCoeff := by
  rw [excessRiskCoeff_def]
  have := expMomentCoeff_pos
  positivity

private lemma integral_pi_rademacherMeasure_eq_expect_fin {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) :
    ∫ ω, Φ ω ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      𝔼 ε : Fin n → ℤˣ, Φ (fun i ↦ ((ε i : ℤ) : ℝ)) := by
  have h := ProbabilityTheory.integral_pi_rademacherMeasure_eq_expect (κ := Fin n) Φ
  dsimp only at h
  convert h

private lemma convexOn_exp_const_mul (lam : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (lam * x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := convexOn_exp.2 (Set.mem_univ (lam * x)) (Set.mem_univ (lam * y)) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have harg : lam * (a * x + b * y) = a * (lam * x) + b * (lam * y) := by ring
  rw [harg]
  exact h1

/-- **Theorem `th:excess_risk` (event form for all ERMs)**: assume `W ⊆ EuclideanSpace ℝ (Fin d)` is
compact and convex and `HasLocalNormCondition P W f H σ L` holds. Then for any population risk
minimizer `wStar` (`IsPopMinimizer P f W wStar`) and any confidence level `δ ∈ (0, 1)`, there exists
a measurable event `E` with `(Measure.pi fun _ : Fin n ↦ P) E ≥ 1 - ENNReal.ofReal δ` such that
for every `S ∈ E` and every empirical risk minimizer `wHat` of `S` (`IsERM f W S wHat`),
`populationRisk P f wHat - populationRisk P f wStar ≤
  excessRiskCoeff * L ^ 2 * (d + Real.log (1 / δ)) / (σ * n)`. -/
theorem excessRisk_high_prob_bound [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat - ProbabilityTheory.populationRisk P f wStar ≤
          excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n) := by
  let μ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨hP, hn, _, _, hσ, hL, _, _, _, _, hH_psd, _⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hcoeff := excessRiskCoeff_pos
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let t : ℝ := excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n)
  have ht_nn : 0 ≤ t := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Set.univ, MeasurableSet.univ, by simp, fun S _ wHat herm ↦ ?_⟩
    have hw_eq : wHat = wStar := Subsingleton.elim wHat wStar
    rw [hw_eq, sub_self]
    exact ht_nn
  · have hwStar : wStar ∈ W := (isPopMinimizer_iff.mp hmin).1
    let lam : ℝ := σ * n / (128 * Real.exp 1 * L ^ 2)
    have hlam_pos : 0 < lam := by positivity
    let Φ : ℝ → ℝ := fun x ↦ Real.exp (lam * x)
    have hΦ_conv : ConvexOn ℝ Set.univ Φ := convexOn_exp_const_mul lam
    have hΦ_mono : Monotone Φ := fun a b hab ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hlam_pos.le)
    have hsym := integral_comp_excessRiskSymEnvelope_le_offsetRademacherSup h hwStar hΦ_conv hΦ_mono
    let μR : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
    let innerExp : (Fin n → 𝒵) → ℝ := fun S ↦
      ∫ ε, Real.exp ((4 * lam) * offsetRademacherSup f W (H S) wStar σ S ε) ∂μR
    have h4lam : 4 * lam = σ * n / (32 * Real.exp 1 * L ^ 2) := by
      dsimp [lam]; ring
    have hrhs_eq : (∫ S, ∫ ε, Φ (4 * offsetRademacherSup f W (H S) wStar σ S ε) ∂μR ∂μ) =
        ∫ S, innerExp S ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      dsimp only [Φ, innerExp]; congr 1; ring
    let signVec (u : Fin n → ℤˣ) : Fin n → ℝ := fun i ↦ ((u i : ℤ) : ℝ)
    have hsign_abs : ∀ (u : Fin n → ℤˣ) (i : Fin n), |signVec u i| ≤ 1 := fun u i ↦ by
      rcases Int.units_eq_one_or (u i) with hu | hu <;> simp [signVec, hu]
    have hae_bdd := ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar
    have hint_u : ∀ u : Fin n → ℤˣ,
        Integrable (fun S ↦
          Real.exp ((4 * lam) * offsetRademacherSup f W (H S) wStar σ S (signVec u))) μ :=
      fun u ↦ integrable_comp_of_ae_mem_Icc
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        (fun a b hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by positivity)))
        (aestronglyMeasurable_offsetRademacherSup h hwStar (hsign_abs u))
        (a := 0) (b := 4 * L ^ 2 / σ) (by
          filter_upwards [hae_bdd] with S hbS
          have hb := offsetRademacherSup_bounds hn (hH_psd S) hσ hwStar hbS (hsign_abs u)
          exact ⟨hb.2.1, hb.2.2⟩)
    have hinner_int : Integrable innerExp μ := by
      have heq : innerExp = fun S ↦
          𝔼 u : Fin n → ℤˣ,
            Real.exp ((4 * lam) * offsetRademacherSup f W (H S) wStar σ S (signVec u)) := by
        ext S
        exact integral_pi_rademacherMeasure_eq_expect_fin _
      rw [heq]
      simp_rw [Fintype.expect_eq_sum_div_card]
      exact (integrable_finsetSum Finset.univ fun u _ ↦ hint_u u).div_const _
    have hinner_ae : ∀ᵐ S ∂μ, innerExp S ≤ Real.exp (expMomentCoeff * d) := by
      filter_upwards [ae_integral_exp_offsetRademacherSup_le_exp_mul hd h hwStar] with S hS
      simpa only [innerExp, h4lam] using hS
    have hmgf_le : ∫ S, Φ (excessRiskSymEnvelope P f W wStar S) ∂μ ≤
        Real.exp (expMomentCoeff * d) := by
      refine hsym.trans ?_
      rw [hrhs_eq]
      calc
        ∫ S, innerExp S ∂μ
            ≤ ∫ _S : Fin n → 𝒵, Real.exp (expMomentCoeff * d) ∂μ :=
            integral_mono_ae hinner_int (integrable_const _) hinner_ae
        _ = Real.exp (expMomentCoeff * d) := by rw [integral_const, probReal_univ, one_smul]
    let env : (Fin n → 𝒵) → ℝ := excessRiskSymEnvelope P f W wStar
    have henv_meas := aestronglyMeasurable_excessRiskSymEnvelope h hwStar
    let envM : (Fin n → 𝒵) → ℝ := henv_meas.aemeasurable.mk env
    have henvM_meas : Measurable envM := henv_meas.aemeasurable.measurable_mk
    have henvM_ae : env =ᵐ[μ] envM := henv_meas.aemeasurable.ae_eq_mk
    have hae_dom := ae_excessRisk_le_excessRiskSymEnvelope h hmin
    have hae_good : ∀ᵐ S ∂μ,
        envM S = env S ∧
        ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
          ProbabilityTheory.populationRisk P f wHat - ProbabilityTheory.populationRisk P f wStar ≤
            env S := by
      filter_upwards [henvM_ae, hae_dom] with S hEq hdom
      exact ⟨hEq.symm, hdom⟩
    let N : Set (Fin n → 𝒵) :=
      {S | ¬ (envM S = env S ∧
        ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
          ProbabilityTheory.populationRisk P f wHat - ProbabilityTheory.populationRisk P f wStar ≤
            env S)}
    have hN_null : μ N = 0 := ae_iff.mp hae_good
    obtain ⟨N', hN_sub, hN'_meas, hN'_null⟩ := exists_measurable_superset_of_null hN_null
    let E : Set (Fin n → 𝒵) := {S | envM S ≤ t} \ N'
    have hE_meas : MeasurableSet E :=
      (henvM_meas measurableSet_Iic).diff hN'_meas
    have hmarkov : μ {S | t < envM S} ≤ ENNReal.ofReal δ := by
      have hint_expM : Integrable (fun S ↦ Φ (envM S)) μ := by
        have hint_env := integrable_comp_of_ae_mem_Icc
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          hΦ_mono henv_meas (ae_excessRiskSymEnvelope_bounds h hwStar)
        exact hint_env.congr (henvM_ae.mono fun S hEq ↦ by
          dsimp only [Function.comp_def, Pi.mul_apply, id_eq, Φ]
          change Real.exp (lam * env S) = Real.exp (lam * envM S)
          rw [hEq])
      have hmul := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun S ↦ (Real.exp_pos (lam * envM S)).le) hint_expM (Real.exp (lam * t))
      have hsub_ge : {S | t < envM S} ⊆ {S | Real.exp (lam * t) ≤ Φ (envM S)} := fun S hS ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hS) hlam_pos.le)
      have hle_exp : ∫ S, Φ (envM S) ∂μ ≤ Real.exp (expMomentCoeff * d) :=
        (integral_congr_ae (henvM_ae.symm.mono fun S hEq ↦ by
          dsimp only [Φ]; rw [hEq])).trans_le hmgf_le
      have hreal_le : μ.real {S | t < envM S} ≤ δ := by
        have h1 : Real.exp (lam * t) * μ.real {S | t < envM S} ≤ Real.exp (expMomentCoeff * d) := by
          calc
            Real.exp (lam * t) * μ.real {S | t < envM S}
                ≤ Real.exp (lam * t) * μ.real {S | Real.exp (lam * t) ≤ Φ (envM S)} :=
                mul_le_mul_of_nonneg_left (measureReal_mono hsub_ge) (Real.exp_pos _).le
            _ ≤ ∫ S, Φ (envM S) ∂μ := hmul
            _ ≤ Real.exp (expMomentCoeff * d) := hle_exp
        have hlam_t : expMomentCoeff * d + Real.log (1 / δ) ≤ lam * t := by
          have hid : lam * t = expMomentCoeff * ((d : ℝ) + Real.log (1 / δ)) := by
            have he0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            dsimp only [lam, t]; rw [excessRiskCoeff_def]
            field_simp [hσ.ne', hL.ne', he0, hn_pos.ne']
          rw [hid, mul_add]
          have h1_le_coeff : 1 ≤ expMomentCoeff := by
            rw [expMomentCoeff_def]
            have : (0 : ℝ) ≤ 2048 * (1 + Real.exp 1) ^ 2 / Real.exp 1 := by positivity
            linarith
          nlinarith [hlog_pos]
        have hdiv := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr h1
        refine hdiv.trans ?_
        rw [← Real.exp_sub]
        have hexp_neg : Real.exp (expMomentCoeff * d - lam * t) ≤ Real.exp (-Real.log (1 / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
        refine hexp_neg.trans_eq ?_
        rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
      rw [← ofReal_measureReal (s := {S | t < envM S})]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hcompl_sub : Eᶜ ⊆ {S | t < envM S} ∪ N' := by
      intro S hSc
      by_cases hSN : S ∈ N'
      · exact Or.inr hSN
      · exact Or.inl (lt_of_not_ge fun (hle : envM S ≤ t) ↦ hSc ⟨hle, hSN⟩)
    have hcompl_le : μ Eᶜ ≤ ENNReal.ofReal δ := by
      calc
        μ Eᶜ ≤ μ ({S | t < envM S} ∪ N') := measure_mono hcompl_sub
        _ ≤ μ {S | t < envM S} + μ N' := measure_union_le _ _
        _ = μ {S | t < envM S} := by rw [hN'_null, add_zero]
        _ ≤ ENNReal.ofReal δ := hmarkov
    have hE_ge : 1 - ENNReal.ofReal δ ≤ μ E := by
      have hprob_eq : μ E = 1 - μ Eᶜ := by
        simpa [compl_compl] using prob_compl_eq_one_sub hE_meas.compl
      rw [hprob_eq]
      exact tsub_le_tsub_left hcompl_le 1
    refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ ?_⟩
    have hS_notN : S ∉ N := fun hSN ↦ hSE.2 (hN_sub hSN)
    have hS_prop : envM S = env S ∧
        ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
          ProbabilityTheory.populationRisk P f wHat - ProbabilityTheory.populationRisk P f wStar ≤
            env S := by
      by_contra hcon; exact hS_notN hcon
    have hle_env := hS_prop.2 wHat herm
    have henv_le_t : env S ≤ t := by
      rw [← hS_prop.1]; exact hSE.1
    exact hle_env.trans henv_le_t

/-- **Theorem `th:excess_risk` (selector version)**: for any almost surely ERM selector `wHat`
(without requiring measurability of `wHat`), the good-risk event has outer measure at least
`1 - ENNReal.ofReal δ` under `Measure.pi fun _ : Fin n ↦ P`. -/
theorem excessRisk_high_prob_bound_of_selector [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {wHat : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)}
    (hwHat_erm : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), IsERM f W S (wHat S))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P)
      {S | ProbabilityTheory.populationRisk P f (wHat S) -
        ProbabilityTheory.populationRisk P f wStar ≤
        excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n)} := by
  let μ := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨E, _, hE_ge, hE_bound⟩ := excessRisk_high_prob_bound hW_comp h hmin hδ0 hδ1
  let B : Set (Fin n → 𝒵) := {S | ¬ IsERM f W S (wHat S)}
  have hB_null : μ B = 0 := ae_iff.mp hwHat_erm
  have hE_sub : E ⊆ {S | ProbabilityTheory.populationRisk P f (wHat S) -
      ProbabilityTheory.populationRisk P f wStar ≤
      excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n)} ∪ B := by
    intro S hSE
    by_cases herm : IsERM f W S (wHat S)
    · exact Or.inl (hE_bound S hSE (wHat S) herm)
    · exact Or.inr herm
  calc
    1 - ENNReal.ofReal δ ≤ μ E := hE_ge
    _ ≤ μ ({S | ProbabilityTheory.populationRisk P f (wHat S) -
          ProbabilityTheory.populationRisk P f wStar ≤
          excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n)} ∪ B) :=
        measure_mono hE_sub
    _ ≤ μ {S | ProbabilityTheory.populationRisk P f (wHat S) -
          ProbabilityTheory.populationRisk P f wStar ≤
          excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n)} + μ B :=
        measure_union_le _ _
    _ = μ {S | ProbabilityTheory.populationRisk P f (wHat S) -
          ProbabilityTheory.populationRisk P f wStar ≤
          excessRiskCoeff * L ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / (σ * n)} := by
        rw [hB_null, add_zero]

end MainTheorem

end Papers.arxiv_2302_10726

end
