module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.System

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaslighting Game Formulation and Information-State Robustness

This module formalizes the dynamic gaslighting game (Section III-B) and the information-state
robustness analysis (Section IV-A, Lemmas 1–2 and Theorem 1) of Liu and Zhu (arXiv:2304.01134).

## Main declarations

* `Papers.arxiv_2304_01134.GaslightingEffort`, `Papers.arxiv_2304_01134.IsGaslightingEffort`:
  stage-wise observation probability densities designed by the gaslighter.
* `Papers.arxiv_2304_01134.gaslightLikelihoodRatio`, `Papers.arxiv_2304_01134.gaslightUpdate`,
  `Papers.arxiv_2304_01134.gaslightSeq`, `Papers.arxiv_2304_01134.gaslightDMCost`:
  gaslighted likelihood ratio, information-state operator `\Sigma^{*\circ}_k`, information-state
  recursion `\sigma^\circ_k`, and DM response cost `\mathcal{J}^\circ(u^\circ)`.
* `Papers.arxiv_2304_01134.GaslighterProblem`, `Papers.arxiv_2304_01134.IsGaslighterProblem`,
  `Papers.arxiv_2304_01134.gammaNorm`, `Papers.arxiv_2304_01134.gaslighterCost`:
  gaslighter's terminal cost `\Gamma`, design cost `H`, normalizer `\gamma`, and objective
  `\mathcal{I}(\phi^\circ)`.
* `Papers.arxiv_2304_01134.l1Dist`, `Papers.arxiv_2304_01134.infoStateDist`,
  `Papers.arxiv_2304_01134.infoStateUpdateLp`, `Papers.arxiv_2304_01134.gaslightUpdateLp`:
  $L^1(\mathbb{R}^n)$ metric on information states and canonical $L^1$ operator lifts.
* `Papers.arxiv_2304_01134.infoStateUpdate_robustness_fix_phi`,
  `Papers.arxiv_2304_01134.infoStateUpdate_robustness_fix_sigma`,
  `Papers.arxiv_2304_01134.infoState_deviation_one_step`,
  `Papers.arxiv_2304_01134.infoState_deviation_bound`:
  one-step Lipschitz/perturbation bounds and multi-stage accumulated deviation bound.

## Source correspondence

* Section III-B in `gaslighting.tex`: equations
  `\eqref{eq:information state update gaslighted}`, `\eqref{eq:cost of gaslighter}`, and
  `\eqref{eq:cost of DM}`.
* Section IV-A in `gaslighting.tex`: $L^1$ metric
  `\eqref{eq:L1 metric}`, Lemma 1, Lemma 2, and Theorem 1.

## Formalization Notes

None for this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### Gaslighting effort, gaslighted information-state operator, and game objectives -/

/-- A gaslighting effort over horizon `K` is a sequence of stage-wise observation functions
`φ^\circ_0, ..., φ^\circ_{K-1} : ℝ → ℝ` (indexing stages `1, ..., K`). -/
abbrev GaslightingEffort (K : ℕ) := Fin K → (ℝ → ℝ)

/-- Admissibility of a gaslighting effort: each stage function `φ^\circ_k` is a probability density
on `ℝ` (`φ^\circ_k ∈ \mathbb{P}`). -/
def IsGaslightingEffort {K : ℕ} (φo : GaslightingEffort K) : Prop :=
  ∀ k, IsProbDensity (φo k)

/-- Definitional characterization of `IsGaslightingEffort`. -/
lemma isGaslightingEffort_iff {K : ℕ} (φo : GaslightingEffort K) :
    IsGaslightingEffort φo ↔ ∀ k, IsProbDensity (φo k) :=
  Iff.rfl

/-- Gaslighted likelihood ratio $\Psi^\circ_k(x, y) = \phi(y - h(x)) / \phi^\circ_k(y)$ under
assumed observation density `φ` and designed observation density `φo`. -/
def gaslightLikelihoodRatio (φ : ℝ → ℝ) {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φo : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : ℝ :=
  φ (y - h x) / φo y

lemma gaslightLikelihoodRatio_def (φ : ℝ → ℝ) {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φo : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    gaslightLikelihoodRatio φ h φo x y = φ (y - h x) / φo y := rfl

lemma gaslightLikelihoodRatio_nonneg {φ φo : ℝ → ℝ} (hφ : ∀ v, 0 ≤ φ v)
    (hφo : ∀ v, 0 ≤ φo v) {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    0 ≤ gaslightLikelihoodRatio φ h φo x y :=
  div_nonneg (hφ _) (hφo _)

@[simp]
lemma gaslightLikelihoodRatio_eq_likelihoodRatio (φ : ℝ → ℝ) {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    gaslightLikelihoodRatio φ h φ x y = likelihoodRatio φ h x y := rfl

/-- Gaslighted information-state update operator $\Sigma^{*\circ}_k(u, y)\sigma(z)$ using
gaslighting density `φo` at a single stage. -/
def gaslightUpdate {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ξ, sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
    gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ

lemma gaslightUpdate_def {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    gaslightUpdate sys φo u y σ z =
      ∫ ξ, sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ := rfl

lemma gaslightUpdate_eq_div_kernel {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    gaslightUpdate sys φo u y σ z =
      (φo y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * σ ξ := by
  simp only [gaslightUpdate, infoStateKernel_def, gaslightLikelihoodRatio_def]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  ring

@[simp]
lemma gaslightUpdate_eq_infoStateUpdate {n m K : ℕ} (sys : ControlSystem n m K)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    gaslightUpdate sys sys.φ u y σ z = infoStateUpdate sys u y σ z := rfl

lemma gaslightUpdate_nonneg {n m K : ℕ} (sys : ControlSystem n m K) {φo : ℝ → ℝ}
    (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v) (hφo : ∀ v, 0 ≤ φo v)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : ∀ ξ, 0 ≤ σ ξ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaslightUpdate sys φo u y σ z := by
  refine integral_nonneg fun ξ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hψ _) (Real.exp_pos _).le)
    (gaslightLikelihoodRatio_nonneg hφ hφo sys.h _ _)) (hσ ξ)

/-- Joint measurability of the gaslighted update integrand in `(z, ξ)` for a measurable function
`σ` (without requiring `σ` to be nonnegative). -/
lemma measurable_gaslightIntegrand {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : Measurable σ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
        gaslightLikelihoodRatio sys.φ sys.h φo p.2 y * σ p.2) := by
  have hψm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (p.1 - sys.b p.2 u)) :=
    hsys.2.2.1.measurable.comp
      (measurable_fst.sub (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))
  have hLm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (sys.μ * sys.L p.2 u)) :=
    (measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
      (measurable_snd.prodMk measurable_const))).exp
  have hhm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gaslightLikelihoodRatio sys.φ sys.h φo p.2 y) :=
    (hsys.2.2.2.1.measurable.comp
      (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div_const (φo y)
  exact ((hψm.mul hLm).mul hhm).mul (hσ.comp measurable_snd)

private lemma gaslightIntegrand_lintegral_lt_top {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    ∫⁻ z : EuclideanSpace ℝ (Fin n), ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
      ‖sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ‖ₑ ∂volume ∂volume < ⊤ := by
  have hm_abs : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
        gaslightLikelihoodRatio sys.φ sys.h φo p.2 y * σ p.2‖ₑ) :=
    (measurable_gaslightIntegrand sys hsys φo u y hσ_meas).eNorm
  rw [lintegral_lintegral_swap hm_abs.aemeasurable]
  have hinner : ∀ ξ, ∫⁻ z : EuclideanSpace ℝ (Fin n),
      ‖sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ‖ₑ ∂volume =
      ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|) := by
    intro ξ
    have hfactor : (fun z ↦ ‖sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ‖ₑ) =
        fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
          ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
            gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hsys.2.2.1.nonneg _), abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y),
        ← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]
      congr 1
      ring
    have hmψ : Measurable (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u))) :=
      (hsys.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
    rw [hfactor, lintegral_mul_const _ hmψ]
    have hψ1 : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume = 1 := by
      have hsh : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume =
          ∫⁻ w, ENNReal.ofReal (sys.ψ w) ∂volume := by
        simpa [sub_eq_add_neg] using
          lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (sys.ψ w)) (-sys.b ξ u)
      rw [hsh, ← ofReal_integral_eq_lintegral_ofReal hsys.2.2.1.integrable
        (ae_of_all _ hsys.2.2.1.nonneg), hsys.2.2.1.integral_eq_one, ENNReal.ofReal_one]
    rw [hψ1, one_mul]
  simp_rw [hinner]
  let C := (φo y)⁻¹ * φHat * l
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.mpr (hφo_nn y))
    (le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0))) (le_trans (Real.exp_pos _).le (hl 0 0))
  have hle : ∀ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
      gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|) ≤
      ENNReal.ofReal C * ENNReal.ofReal |σ ξ| := by
    intro ξ
    rw [← ENNReal.ofReal_mul hC_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlr : gaslightLikelihoodRatio sys.φ sys.h φo ξ y ≤ (φo y)⁻¹ * φHat := by
      rw [gaslightLikelihoodRatio_def, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hφHat _) (inv_nonneg.mpr (hφo_nn y))
    calc
      Real.exp (sys.μ * sys.L ξ u) * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|
        ≤ l * ((φo y)⁻¹ * φHat) * |σ ξ| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hl ξ u) hlr
              (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)
              (le_trans (Real.exp_pos _).le (hl 0 0)))
            (abs_nonneg _)
      _ = C * |σ ξ| := by simp only [C]; ring
  calc
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|) ∂volume
      ≤ ∫⁻ ξ, ENNReal.ofReal C * ENNReal.ofReal |σ ξ| ∂volume := lintegral_mono hle
    _ = ENNReal.ofReal C * ∫⁻ ξ, ENNReal.ofReal |σ ξ| ∂volume :=
        lintegral_const_mul _ (continuous_abs.measurable.comp hσ_meas).ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [← ofReal_integral_eq_lintegral_ofReal hσ_int.abs (ae_of_all _ fun ξ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_lt_top)

/-- Gaslighted information-state update maps arbitrary integrable functions `σ ∈ L¹(ℝⁿ)` to
measurable integrable functions when `φ` and `exp(μ L)` are bounded above. -/
theorem gaslightUpdate_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    Integrable (gaslightUpdate sys φo u y σ) volume ∧ Measurable (gaslightUpdate sys φo u y σ) := by
  have hjoint := measurable_gaslightIntegrand sys hsys φo u y hσ_meas
  have hmeas_out : Measurable (gaslightUpdate sys φo u y σ) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨⟨hmeas_out.aestronglyMeasurable, ?_⟩, hmeas_out⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hbound := gaslightIntegrand_lintegral_lt_top sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int
  have hpoint : ∀ z, ‖gaslightUpdate sys φo u y σ z‖ₑ ≤
      ∫⁻ ξ, ‖sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ‖ₑ ∂volume :=
    fun z ↦ eNorm_integral_le_lintegral_eNorm _
  exact lt_of_le_of_lt (lintegral_mono hpoint) hbound

/-- For a.e. `z`, the integrand of `gaslightUpdate` is integrable in `ξ` for any integrable
`σ`. -/
lemma gaslightUpdate_ae_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    ∀ᵐ z ∂volume, Integrable (fun ξ ↦ sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
      gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ) volume := by
  have hjoint := measurable_gaslightIntegrand sys hsys φo u y hσ_meas
  have hlt := gaslightIntegrand_lintegral_lt_top sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int
  have hae_lt : ∀ᵐ z ∂volume, ∫⁻ ξ, ‖sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
      gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ‖ₑ ∂volume < ⊤ :=
    ae_lt_top (hjoint.eNorm.lintegral_prod_right') hlt.ne
  filter_upwards [hae_lt] with z hz
  refine ⟨(hjoint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rwa [hasFiniteIntegral_iff_eNorm]

/-- The ungaslighted update operator `infoStateUpdate` also preserves integrability for arbitrary
(possibly signed) integrable `σ`. -/
theorem infoStateUpdate_integrable_of_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    Integrable (infoStateUpdate sys u y σ) volume ∧ Measurable (infoStateUpdate sys u y σ) :=
  gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y hσ_meas hσ_int

/-- Gaslighted information-state sequence starting from an arbitrary initial function `σ₀`. -/
def gaslightSeqFrom {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => σ₀
  | k + 1 =>
    if hk : k < K then
      gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (gaslightSeqFrom sys φo u σ₀ y k)
    else
      gaslightSeqFrom sys φo u σ₀ y k

@[simp]
lemma gaslightSeqFrom_zero {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) :
    gaslightSeqFrom sys φo u σ₀ y 0 = σ₀ := rfl

lemma gaslightSeqFrom_succ_of_lt {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ)
    {k : ℕ} (hk : k < K) :
    gaslightSeqFrom sys φo u σ₀ y (k + 1) =
      gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (gaslightSeqFrom sys φo u σ₀ y k) := by
  simp [gaslightSeqFrom, hk]

/-- Ungaslighted information-state sequence starting from an arbitrary initial function `σ₀`. -/
def infoStateSeqFrom {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => σ₀
  | k + 1 =>
    if hk : k < K then
      infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (infoStateSeqFrom sys u σ₀ y k)
    else
      infoStateSeqFrom sys u σ₀ y k

@[simp]
lemma infoStateSeqFrom_zero {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) :
    infoStateSeqFrom sys u σ₀ y 0 = σ₀ := rfl

lemma infoStateSeqFrom_succ_of_lt {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    infoStateSeqFrom sys u σ₀ y (k + 1) =
      infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (infoStateSeqFrom sys u σ₀ y k) := by
  simp [infoStateSeqFrom, hk]

lemma gaslightSeqFrom_eq_infoStateSeqFrom {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) :
    ∀ k, gaslightSeqFrom sys (fun _ ↦ sys.φ) u σ₀ y k = infoStateSeqFrom sys u σ₀ y k
  | 0 => rfl
  | k + 1 => by
    simp only [gaslightSeqFrom, infoStateSeqFrom]
    split_ifs with hk
    · rw [gaslightSeqFrom_eq_infoStateSeqFrom sys u σ₀ y k]
      rfl
    · exact gaslightSeqFrom_eq_infoStateSeqFrom sys u σ₀ y k

lemma infoStateSeqFrom_rho_eq_infoStateSeq {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (y : Fin K → ℝ) :
    ∀ k, infoStateSeqFrom sys u sys.ρ y k = infoStateSeq sys u y k
  | 0 => rfl
  | k + 1 => by
    simp only [infoStateSeqFrom, infoStateSeq]
    split_ifs with hk
    · rw [infoStateSeqFrom_rho_eq_infoStateSeq sys u y k]
    · exact infoStateSeqFrom_rho_eq_infoStateSeq sys u y k

/-- Gaslighted information-state recursion `\sigma^\circ_0, \dots, \sigma^\circ_K` starting from
`sys.ρ`. -/
def gaslightSeq {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (y : Fin K → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
  gaslightSeqFrom sys φo u sys.ρ y

@[simp]
lemma gaslightSeq_zero {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (y : Fin K → ℝ) :
    gaslightSeq sys φo u y 0 = sys.ρ := rfl

lemma gaslightSeq_succ_of_lt {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (y : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    gaslightSeq sys φo u y (k + 1) =
      gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (gaslightSeq sys φo u y k) :=
  gaslightSeqFrom_succ_of_lt sys φo u sys.ρ y hk

lemma gaslightSeq_eq_infoStateSeq {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (y : Fin K → ℝ) (k : ℕ) :
    gaslightSeq sys (fun _ ↦ sys.φ) u y k = infoStateSeq sys u y k :=
  (gaslightSeqFrom_eq_infoStateSeqFrom sys u sys.ρ y k).trans
    (infoStateSeqFrom_rho_eq_infoStateSeq sys u y k)

lemma gaslightSeqFrom_nonneg {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ₀ : ∀ x, 0 ≤ σ₀ x)
    (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v) (hφo : ∀ k v, 0 ≤ φo k v)
    (y : Fin K → ℝ) :
    ∀ k z, 0 ≤ gaslightSeqFrom sys φo u σ₀ y k z
  | 0, z => hσ₀ z
  | k + 1, z => by
    simp only [gaslightSeqFrom]
    split_ifs with hk
    · exact gaslightUpdate_nonneg sys hψ hφ (hφo _) _ _
        (gaslightSeqFrom_nonneg sys φo u hσ₀ hψ hφ hφo y k) z
    · exact gaslightSeqFrom_nonneg sys φo u hσ₀ hψ hφ hφo y k z

lemma gaslightSeq_nonneg {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (hρ : ∀ x, 0 ≤ sys.ρ x) (hψ : ∀ w, 0 ≤ sys.ψ w)
    (hφ : ∀ v, 0 ≤ sys.φ v) (hφo : ∀ k v, 0 ≤ φo k v) (y : Fin K → ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaslightSeq sys φo u y k z :=
  gaslightSeqFrom_nonneg sys φo u hρ hψ hφ hφo y k z

lemma gaslightSeqFrom_integrable {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hφo : ∀ k v, 0 ≤ φo k v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ₀_meas : Measurable σ₀)
    (hσ₀_int : Integrable σ₀ volume) (y : Fin K → ℝ) :
    ∀ k, Integrable (gaslightSeqFrom sys φo u σ₀ y k) volume ∧
      Measurable (gaslightSeqFrom sys φo u σ₀ y k)
  | 0 => ⟨hσ₀_int, hσ₀_meas⟩
  | k + 1 => by
    have ih := gaslightSeqFrom_integrable sys φo u hsys hφo hφHat hl hσ₀_meas hσ₀_int y k
    simp only [gaslightSeqFrom]
    split_ifs with hk
    · exact gaslightUpdate_integrable sys hsys (hφo ⟨k, hk⟩) hφHat hl _ _ ih.2 ih.1
    · exact ih

lemma infoStateSeqFrom_integrable {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ₀_meas : Measurable σ₀)
    (hσ₀_int : Integrable σ₀ volume) (y : Fin K → ℝ) (k : ℕ) :
    Integrable (infoStateSeqFrom sys u σ₀ y k) volume ∧
      Measurable (infoStateSeqFrom sys u σ₀ y k) := by
  rw [← gaslightSeqFrom_eq_infoStateSeqFrom sys u σ₀ y k]
  exact gaslightSeqFrom_integrable sys (fun _ ↦ sys.φ) u hsys (fun _ ↦ hsys.2.2.2.1.nonneg)
    hφHat hl hσ₀_meas hσ₀_int y k

lemma gaslightSeq_integrable {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hφo : ∀ k v, 0 ≤ φo k v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (y : Fin K → ℝ) (k : ℕ) :
    Integrable (gaslightSeq sys φo u y k) volume ∧ Measurable (gaslightSeq sys φo u y k) :=
  gaslightSeqFrom_integrable sys φo u hsys hφo hφHat hl hsys.2.1.measurable
    hsys.2.1.integrable y k

/-- DM's response objective `\mathcal{J}^\circ(u^\circ)` under gaslighting effort `φo`. -/
def gaslightDMCost {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) : ℝ :=
  ∫ ω, (∫ z, gaslightSeq sys φo u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) ∂(refMeasure sys)

lemma gaslightDMCost_def {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) :
    gaslightDMCost sys φo u =
      ∫ ω, (∫ z, gaslightSeq sys φo u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
        ∂(refMeasure sys) := rfl

@[simp]
lemma gaslightDMCost_eq_infoStateCost {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) :
    gaslightDMCost sys (fun _ ↦ sys.φ) u = infoStateCost sys u := by
  have hseq : ∀ y, gaslightSeq sys (fun _ ↦ sys.φ) u y K = infoStateSeq sys u y K :=
    fun y ↦ gaslightSeq_eq_infoStateSeq sys u y K
  rw [gaslightDMCost]
  simp_rw [hseq]
  rfl

/-- Data of the gaslighter's design problem: terminal cost `Γ : ℝⁿ → ℝ` and design effort cost
`H : (ℝ → ℝ) → ℝ`. -/
@[ext]
structure GaslighterProblem (n : ℕ) where
  /-- Terminal state cost `Γ(x_K)`. -/
  Γ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Stage-wise observation design cost `H(φ^\circ_i)`. -/
  H : (ℝ → ℝ) → ℝ

/-- Standing regularity assumptions on the gaslighter's problem relative to a system `sys`:
`Γ` is measurable, `H` takes nonnegative values on probability densities, and `H(φ) = 0`. -/
def IsGaslighterProblem {n m K : ℕ} (sys : ControlSystem n m K)
    (gp : GaslighterProblem n) : Prop :=
  Measurable gp.Γ ∧ (∀ φo, IsProbDensity φo → 0 ≤ gp.H φo) ∧ gp.H sys.φ = 0

lemma isGaslighterProblem_iff {n m K : ℕ} (sys : ControlSystem n m K) (gp : GaslighterProblem n) :
    IsGaslighterProblem sys gp ↔
      Measurable gp.Γ ∧ (∀ φo, IsProbDensity φo → 0 ≤ gp.H φo) ∧ gp.H sys.φ = 0 :=
  Iff.rfl

/-- Baseline normalizing constant `\gamma := \mathbb{E}^u[\exp(\mu \Gamma(x_K))]` under the
ungaslighted policy `u`. -/
def gammaNorm {n m K : ℕ} (sys : ControlSystem n m K) (Γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : CausalControl m K) : ℝ :=
  ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(controlledMeasure sys u)

lemma gammaNorm_def {n m K : ℕ} (sys : ControlSystem n m K) (Γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : CausalControl m K) :
    gammaNorm sys Γ u =
      ∫ ω, Real.exp (sys.μ * Γ (stateTraj sys u ω (Fin.last K))) ∂(controlledMeasure sys u) := rfl

/-- Gaslighter's objective `\mathcal{I}(\phi^\circ)` under DM reaction `uo` and baseline DM
control `u`. -/
def gaslighterCost {n m K : ℕ} (sys : ControlSystem n m K) (Γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : (ℝ → ℝ) → ℝ) (uo u : CausalControl m K) (φo : GaslightingEffort K) : ℝ :=
  (∫ ω, Real.exp (sys.μ * Γ (stateTraj sys uo ω (Fin.last K))) ∂(controlledMeasure sys uo)) -
    gammaNorm sys Γ u + ∑ i : Fin K, H (φo i)

lemma gaslighterCost_def {n m K : ℕ} (sys : ControlSystem n m K) (Γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : (ℝ → ℝ) → ℝ) (uo u : CausalControl m K) (φo : GaslightingEffort K) :
    gaslighterCost sys Γ H uo u φo =
      (∫ ω, Real.exp (sys.μ * Γ (stateTraj sys uo ω (Fin.last K))) ∂(controlledMeasure sys uo)) -
        gammaNorm sys Γ u + ∑ i : Fin K, H (φo i) := rfl

/-! ### L¹ metric on information states and canonical L¹ operator lifts -/

/-- Canonical $L^1(\mathbb{R}^n)$ metric $d(\sigma^1, \sigma^2) = \|\sigma^1 - \sigma^2\|_{L^1}$
on `EuclideanSpace ℝ (Fin n) →₁[volume] ℝ`. -/
def l1Dist {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) : ℝ :=
  ‖σ₁ - σ₂‖

lemma l1Dist_def {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    l1Dist σ₁ σ₂ = ‖σ₁ - σ₂‖ := rfl

lemma l1Dist_eq_dist {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    l1Dist σ₁ σ₂ = dist σ₁ σ₂ :=
  (dist_eq_norm σ₁ σ₂).symm

lemma l1Dist_nonneg {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    0 ≤ l1Dist σ₁ σ₂ :=
  norm_nonneg _

lemma l1Dist_triangle {n : ℕ} (σ₁ σ₂ σ₃ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    l1Dist σ₁ σ₃ ≤ l1Dist σ₁ σ₂ + l1Dist σ₂ σ₃ := by
  simpa only [l1Dist_eq_dist] using dist_triangle σ₁ σ₂ σ₃

lemma l1Dist_eq_integral {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    l1Dist σ₁ σ₂ = ∫ z, |σ₁ z - σ₂ z| := by
  rw [l1Dist_def, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub σ₁ σ₂] with z hz
  rw [hz, Pi.sub_apply, Real.norm_eq_abs]

/-- Pointwise $L^1$ integral distance $d(\sigma^1, \sigma^2) = \int_{\mathbb{R}^n} |\sigma^1(z) -
\sigma^2(z)|\,dz$. -/
def infoStateDist {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ z, |σ₁ z - σ₂ z|

lemma infoStateDist_def {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    infoStateDist σ₁ σ₂ = ∫ z, |σ₁ z - σ₂ z| := rfl

lemma infoStateDist_nonneg {n : ℕ} (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ infoStateDist σ₁ σ₂ :=
  integral_nonneg fun _ ↦ abs_nonneg _

lemma infoStateDist_self {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    infoStateDist σ σ = 0 := by
  simp [infoStateDist]

lemma infoStateDist_triangle {n : ℕ} {σ₁ σ₂ σ₃ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : Integrable σ₁ volume) (h₂ : Integrable σ₂ volume) (h₃ : Integrable σ₃ volume) :
    infoStateDist σ₁ σ₃ ≤ infoStateDist σ₁ σ₂ + infoStateDist σ₂ σ₃ := by
  have hle : ∀ z, |σ₁ z - σ₃ z| ≤ |σ₁ z - σ₂ z| + |σ₂ z - σ₃ z| := fun z ↦ abs_sub_le _ _ _
  have hi12 : Integrable (fun z ↦ |σ₁ z - σ₂ z|) volume := (h₁.sub h₂).abs
  have hi23 : Integrable (fun z ↦ |σ₂ z - σ₃ z|) volume := (h₂.sub h₃).abs
  calc
    infoStateDist σ₁ σ₃ ≤ ∫ z, (|σ₁ z - σ₂ z| + |σ₂ z - σ₃ z|) :=
      integral_mono ((h₁.sub h₃).abs) (hi12.add hi23) hle
    _ = infoStateDist σ₁ σ₂ + infoStateDist σ₂ σ₃ := integral_add hi12 hi23

lemma l1Dist_toL1_eq_infoStateDist {n : ℕ} {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : Integrable σ₁ volume) (h₂ : Integrable σ₂ volume) :
    l1Dist (h₁.toL1 σ₁) (h₂.toL1 σ₂) = infoStateDist σ₁ σ₂ := by
  rw [l1Dist_def, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
  simp only [Pi.sub_apply, Real.norm_eq_abs, infoStateDist]

private lemma norm_toL1_eq_integral_abs {n : ℕ} {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : Integrable σ volume) :
    ‖hσ.toL1 σ‖ = ∫ z, |σ z| := by
  simpa [Real.norm_eq_abs] using L1.norm_of_fun_eq_integral_norm hσ

/-- Canonical lift of `gaslightUpdate` to `EuclideanSpace ℝ (Fin n) →₁[volume] ℝ` under
boundedness of `φ` and `exp(μ L)`. -/
def gaslightUpdateLp {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
    {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    EuclideanSpace ℝ (Fin n) →₁[volume] ℝ :=
  (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y (L1.measurable_coeFn σ)
    (L1.integrable_coeFn σ)).1.toL1 (gaslightUpdate sys φo u y σ)

/-- Canonical lift of `infoStateUpdate` to `EuclideanSpace ℝ (Fin n) →₁[volume] ℝ` under
boundedness of `φ` and `exp(μ L)`. -/
def infoStateUpdateLp {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    EuclideanSpace ℝ (Fin n) →₁[volume] ℝ :=
  gaslightUpdateLp sys hsys hsys.2.2.2.1.nonneg hφHat hl u y σ

lemma gaslightUpdateLp_coeFn {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
    {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    (gaslightUpdateLp sys hsys hφo_nn hφHat hl u y σ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      gaslightUpdate sys φo u y σ :=
  Integrable.coeFn_toL1 _

lemma gaslightUpdateLp_toL1 {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
    {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    gaslightUpdateLp sys hsys hφo_nn hφHat hl u y (hσ_int.toL1 σ) =
      (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u y σ) := by
  change Integrable.toL1 _ _ = Integrable.toL1 _ _
  rw [Integrable.toL1_eq_toL1_iff]
  have hae_z := gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y
    (L1.measurable_coeFn (hσ_int.toL1 σ)) (L1.integrable_coeFn (hσ_int.toL1 σ))
  have hae_z' := gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int
  filter_upwards [hae_z, hae_z'] with z _ _
  change gaslightUpdate sys φo u y (hσ_int.toL1 σ) z = gaslightUpdate sys φo u y σ z
  simp only [gaslightUpdate_def]
  refine integral_congr_ae ?_
  filter_upwards [Integrable.coeFn_toL1 hσ_int] with ξ hξ
  rw [hξ]

lemma infoStateUpdateLp_toL1 {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    infoStateUpdateLp sys hsys hφHat hl u y (hσ_int.toL1 σ) =
      (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_meas hσ_int).1.toL1
        (infoStateUpdate sys u y σ) :=
  gaslightUpdateLp_toL1 sys hsys hsys.2.2.2.1.nonneg hφHat hl u y hσ_meas hσ_int

/-! ### Robustness of information states -/

private lemma measurable_infoStateKernel_prod {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      infoStateKernel sys u y p.1 p.2) := by
  simp only [infoStateKernel_def]
  have hψm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (p.1 - sys.b p.2 u)) :=
    hsys.2.2.1.measurable.comp
      (measurable_fst.sub (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))
  have hLm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (sys.μ * sys.L p.2 u)) :=
    (measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
      (measurable_snd.prodMk measurable_const))).exp
  have hφm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys.φ (y - sys.h p.2)) :=
    hsys.2.2.2.1.measurable.comp
      (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))
  exact (hψm.mul hLm).mul hφm

private lemma integrable_prod_infoStateKernel_abs_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      infoStateKernel sys u y p.1 p.2 * |f p.2|) (volume.prod volume) := by
  have hm_prod : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      infoStateKernel sys u y p.1 p.2 * |f p.2|) :=
    (measurable_infoStateKernel_prod sys hsys u y).mul
      ((continuous_abs.measurable.comp hf_meas).comp measurable_snd)
  refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hswap : ∫⁻ p, ‖infoStateKernel sys u y p.1 p.2 * |f p.2|‖ₑ ∂(volume.prod volume) =
      ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (infoStateKernel sys u y z ξ * |f ξ|) ∂volume ∂volume := by
    rw [lintegral_prod _ hm_prod.eNorm.aemeasurable,
      lintegral_lintegral_swap hm_prod.eNorm.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ lintegral_congr_ae (ae_of_all _ fun z ↦ ?_))
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
      (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ) (abs_nonneg _))]
  rw [hswap]
  have hinner : ∀ ξ, ∫⁻ z, ENNReal.ofReal (infoStateKernel sys u y z ξ * |f ξ|) ∂volume =
      ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |f ξ|) := by
    intro ξ
    have hfac : (fun z ↦ ENNReal.ofReal (infoStateKernel sys u y z ξ * |f ξ|)) =
        fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
          ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |f ξ|) := by
      ext z
      simp only [infoStateKernel_def, infoStateKernelMarginal_def]
      rw [← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]
      congr 1
      ring
    have hmψ : Measurable (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u))) :=
      (hsys.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
    rw [hfac, lintegral_mul_const _ hmψ]
    have hψ1 : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume = 1 := by
      have hsh : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume =
          ∫⁻ w, ENNReal.ofReal (sys.ψ w) ∂volume := by
        simpa [sub_eq_add_neg] using
          lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (sys.ψ w)) (-sys.b ξ u)
      rw [hsh, ← ofReal_integral_eq_lintegral_ofReal hsys.2.2.1.integrable
        (ae_of_all _ hsys.2.2.1.nonneg), hsys.2.2.1.integral_eq_one, ENNReal.ofReal_one]
    rw [hψ1, one_mul]
  simp_rw [hinner]
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hle : ∀ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |f ξ|) ≤
      ENNReal.ofReal (φHat * l) * ENNReal.ofReal |f ξ| := fun ξ ↦ by
    rw [← ENNReal.ofReal_mul (mul_nonneg hφHat_nn hl_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm_le : infoStateKernelMarginal sys u y ξ ≤ φHat * l := by
      rw [infoStateKernelMarginal_def, mul_comm φHat l]
      exact mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn
    exact mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
  calc
    ∫⁻ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |f ξ|) ∂volume
      ≤ ∫⁻ ξ, ENNReal.ofReal (φHat * l) * ENNReal.ofReal |f ξ| ∂volume := lintegral_mono hle
    _ = ENNReal.ofReal (φHat * l) * ∫⁻ ξ, ENNReal.ofReal |f ξ| ∂volume :=
        lintegral_const_mul _ (continuous_abs.measurable.comp hf_meas).ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [← ofReal_integral_eq_lintegral_ofReal hf_int.abs (ae_of_all _ fun ξ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_lt_top)

private lemma integral_infoStateKernel_abs_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    (∫ z, ∫ ξ, infoStateKernel sys u y z ξ * |f ξ|) =
      ∫ ξ, infoStateKernelMarginal sys u y ξ * |f ξ| := by
  have hint_prod :=
    integrable_prod_infoStateKernel_abs_mul sys hsys hφHat hl u y hf_meas hf_int
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [integral_mul_const, integral_infoStateKernel sys hsys.2.2.1]

private lemma infoStateKernelMarginal_abs_mul_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    ∫ ξ, infoStateKernelMarginal sys u y ξ * |f ξ| ≤ φHat * l * ∫ ξ, |f ξ| := by
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hint_const : Integrable (fun ξ ↦ (φHat * l) * |f ξ|) volume := hf_int.abs.const_mul _
  have hint_left : Integrable (fun ξ ↦ infoStateKernelMarginal sys u y ξ * |f ξ|) volume := by
    refine hint_const.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have hm_marg : Measurable (infoStateKernelMarginal sys u y) := by
        have heq : infoStateKernelMarginal sys u y =
            fun ξ ↦ Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ) := by
          ext ξ; exact infoStateKernelMarginal_def sys u y ξ
        rw [heq]
        exact ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_id.prodMk measurable_const))).exp).mul
          (hsys.2.2.2.1.measurable.comp (measurable_const.sub hsys.2.2.2.2.2.2.1))
      exact (hm_marg.mul (continuous_abs.measurable.comp hf_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_abs, infoStateKernelMarginal_def,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hsys.2.2.2.1.nonneg _))]
      have hm_le : Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ) ≤ φHat * l := by
        rw [mul_comm φHat l]
        exact mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn
      exact mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
  calc
    ∫ ξ, infoStateKernelMarginal sys u y ξ * |f ξ|
      ≤ ∫ ξ, (φHat * l) * |f ξ| := by
        refine integral_mono hint_left hint_const fun ξ ↦ ?_
        have hm_le : infoStateKernelMarginal sys u y ξ ≤ φHat * l := by
          rw [infoStateKernelMarginal_def, mul_comm φHat l]
          exact mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn
        exact mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
    _ = φHat * l * ∫ ξ, |f ξ| := integral_const_mul _ _

/-- **Robustness of information states with fixed observation density**: for any integrable
`σ₁, σ₂`, `d(Σ*(u, y)σ₁, Σ*(u, y)σ₂) ≤ (φ y)⁻¹ * φHat * l * d(σ₁, σ₂)`. -/
theorem infoStateUpdate_robustness_fix_phi {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume) :
    infoStateDist (infoStateUpdate sys u y σ₁) (infoStateUpdate sys u y σ₂) ≤
      (sys.φ y)⁻¹ * φHat * l * infoStateDist σ₁ σ₂ := by
  by_cases hy : sys.φ y = 0
  · have hzero : ∀ σ, infoStateUpdate sys u y σ = 0 := fun σ ↦ by
      ext z
      rw [infoStateUpdate_eq_div_kernel, hy, inv_zero, zero_mul, Pi.zero_apply]
    simp [hzero, hy, infoStateDist]
  · have hprod_sub := integrable_prod_infoStateKernel_abs_mul sys hsys hφHat hl u y
      (hσ₁_meas.sub hσ₂_meas) (hσ₁_int.sub hσ₂_int)
    have hae₁ := gaslightUpdate_ae_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
      hσ₁_meas hσ₁_int
    have hae₂ := gaslightUpdate_ae_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
      hσ₂_meas hσ₂_int
    have hk₁ : ∀ᵐ z ∂volume, Integrable (fun ξ ↦ infoStateKernel sys u y z ξ * σ₁ ξ) volume := by
      filter_upwards [hae₁] with z hz
      have hmul := hz.const_mul (sys.φ y)
      convert hmul using 1
      ext ξ
      simp only [infoStateKernel_def, gaslightLikelihoodRatio_def]
      rw [div_eq_inv_mul]
      field_simp
    have hk₂ : ∀ᵐ z ∂volume, Integrable (fun ξ ↦ infoStateKernel sys u y z ξ * σ₂ ξ) volume := by
      filter_upwards [hae₂] with z hz
      have hmul := hz.const_mul (sys.φ y)
      convert hmul using 1
      ext ξ
      simp only [infoStateKernel_def, gaslightLikelihoodRatio_def]
      rw [div_eq_inv_mul]
      field_simp
    have hpoint : ∀ᵐ z ∂volume,
        |infoStateUpdate sys u y σ₁ z - infoStateUpdate sys u y σ₂ z| ≤
          (sys.φ y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| := by
      filter_upwards [hk₁, hk₂] with z hz₁ hz₂
      rw [infoStateUpdate_eq_div_kernel, infoStateUpdate_eq_div_kernel, ← mul_sub,
        ← integral_sub hz₁ hz₂, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))
      calc
        |∫ ξ, (infoStateKernel sys u y z ξ * σ₁ ξ - infoStateKernel sys u y z ξ * σ₂ ξ)|
          = |∫ ξ, infoStateKernel sys u y z ξ * (σ₁ ξ - σ₂ ξ)| := by
            congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
        _ ≤ ∫ ξ, |infoStateKernel sys u y z ξ * (σ₁ ξ - σ₂ ξ)| := abs_integral_le_integral_abs
        _ = ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
            integral_congr_ae (ae_of_all _ fun ξ ↦ by
              dsimp only
              rw [abs_mul, abs_of_nonneg
                (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ)])
    have hu₁ := (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      hσ₁_meas hσ₁_int).1
    have hu₂ := (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      hσ₂_meas hσ₂_int).1
    have hint_rhs : Integrable (fun z ↦ (sys.φ y)⁻¹ *
        ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|) volume :=
      hprod_sub.integral_prod_left.const_mul _
    have hswap := integral_infoStateKernel_abs_mul sys hsys hφHat hl u y
      (hσ₁_meas.sub hσ₂_meas) (hσ₁_int.sub hσ₂_int)
    have hmarg := infoStateKernelMarginal_abs_mul_le sys hsys hφHat hl u y
      (hσ₁_meas.sub hσ₂_meas) (hσ₁_int.sub hσ₂_int)
    calc
      infoStateDist (infoStateUpdate sys u y σ₁) (infoStateUpdate sys u y σ₂)
        ≤ ∫ z, (sys.φ y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
          integral_mono_ae (hu₁.sub hu₂).abs hint_rhs hpoint
      _ = (sys.φ y)⁻¹ * ∫ z, ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
          integral_const_mul _ _
      _ = (sys.φ y)⁻¹ * ∫ ξ, infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ| := by
          simpa only [Pi.sub_apply] using congrArg ((sys.φ y)⁻¹ * ·) hswap
      _ ≤ (sys.φ y)⁻¹ * (φHat * l * ∫ ξ, |σ₁ ξ - σ₂ ξ|) :=
          mul_le_mul_of_nonneg_left (by simpa only [Pi.sub_apply] using hmarg)
            (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))
      _ = (sys.φ y)⁻¹ * φHat * l * infoStateDist σ₁ σ₂ := by
          simp only [infoStateDist]; ring

/-- Canonical `L¹` robustness bound with fixed observation density. -/
theorem infoStateUpdateLp_robustness_fix_phi {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ₁ σ₂ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) :
    l1Dist (infoStateUpdateLp sys hsys hφHat hl u y σ₁)
        (infoStateUpdateLp sys hsys hφHat hl u y σ₂) ≤
      (sys.φ y)⁻¹ * φHat * l * l1Dist σ₁ σ₂ := by
  have h1 := l1Dist_toL1_eq_infoStateDist
    (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      (L1.measurable_coeFn σ₁) (L1.integrable_coeFn σ₁)).1
    (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      (L1.measurable_coeFn σ₂) (L1.integrable_coeFn σ₂)).1
  have h2 := l1Dist_eq_integral σ₁ σ₂
  change l1Dist ((infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      (L1.measurable_coeFn σ₁) (L1.integrable_coeFn σ₁)).1.toL1 _)
    ((infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      (L1.measurable_coeFn σ₂) (L1.integrable_coeFn σ₂)).1.toL1 _) ≤ _
  rw [h1, h2]
  exact infoStateUpdate_robustness_fix_phi sys hsys hφHat hl u y
    (L1.measurable_coeFn σ₁) (L1.integrable_coeFn σ₁)
    (L1.measurable_coeFn σ₂) (L1.integrable_coeFn σ₂)

/-- **Robustness of information states with fixed information state**: for any `φo ≥ 0` and
integrable `σ` with `∫ |σ| ≤ ζ`,
`d(Σ*∘(u, y)σ, Σ*(u, y)σ) ≤ φHat * l * ζ * |(φo y)⁻¹ - (φ y)⁻¹|`. -/
theorem infoStateUpdate_robustness_fix_sigma {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) (hζ : ∫ ξ, |σ ξ| ≤ ζ) :
    infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) ≤
      φHat * l * ζ * |(φo y)⁻¹ - (sys.φ y)⁻¹| := by
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hprod_abs := integrable_prod_infoStateKernel_abs_mul sys hsys hφHat hl u y hσ_meas hσ_int
  have hpoint : ∀ z,
      |gaslightUpdate sys φo u y σ z - infoStateUpdate sys u y σ z| ≤
        |(φo y)⁻¹ - (sys.φ y)⁻¹| * ∫ ξ, infoStateKernel sys u y z ξ * |σ ξ| := by
    intro z
    rw [gaslightUpdate_eq_div_kernel, infoStateUpdate_eq_div_kernel, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |∫ ξ, infoStateKernel sys u y z ξ * σ ξ|
        ≤ ∫ ξ, |infoStateKernel sys u y z ξ * σ ξ| := abs_integral_le_integral_abs
      _ = ∫ ξ, infoStateKernel sys u y z ξ * |σ ξ| :=
          integral_congr_ae (ae_of_all _ fun ξ ↦ by
            dsimp only
            rw [abs_mul, abs_of_nonneg
              (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ)])
  have hg := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1
  have hu := (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_meas hσ_int).1
  have hint_rhs : Integrable (fun z ↦ |(φo y)⁻¹ - (sys.φ y)⁻¹| *
      ∫ ξ, infoStateKernel sys u y z ξ * |σ ξ|) volume :=
    hprod_abs.integral_prod_left.const_mul _
  calc
    infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)
      ≤ ∫ z, |(φo y)⁻¹ - (sys.φ y)⁻¹| * ∫ ξ, infoStateKernel sys u y z ξ * |σ ξ| :=
        integral_mono (hg.sub hu).abs hint_rhs hpoint
    _ = |(φo y)⁻¹ - (sys.φ y)⁻¹| * ∫ z, ∫ ξ, infoStateKernel sys u y z ξ * |σ ξ| :=
        integral_const_mul _ _
    _ = |(φo y)⁻¹ - (sys.φ y)⁻¹| * ∫ ξ, infoStateKernelMarginal sys u y ξ * |σ ξ| := by
        rw [integral_infoStateKernel_abs_mul sys hsys hφHat hl u y hσ_meas hσ_int]
    _ ≤ |(φo y)⁻¹ - (sys.φ y)⁻¹| * (φHat * l * ∫ ξ, |σ ξ|) :=
        mul_le_mul_of_nonneg_left
          (infoStateKernelMarginal_abs_mul_le sys hsys hφHat hl u y hσ_meas hσ_int)
          (abs_nonneg _)
    _ ≤ |(φo y)⁻¹ - (sys.φ y)⁻¹| * (φHat * l * ζ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hζ (mul_nonneg hφHat_nn hl_nn)) (abs_nonneg _)
    _ = φHat * l * ζ * |(φo y)⁻¹ - (sys.φ y)⁻¹| := by ring

/-- Canonical `L¹` robustness bound with fixed information state. -/
theorem infoStateUpdateLp_robustness_fix_sigma {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    {σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ} (hζ : ‖σ‖ ≤ ζ) :
    l1Dist (gaslightUpdateLp sys hsys hφo_nn hφHat hl u y σ)
        (infoStateUpdateLp sys hsys hφHat hl u y σ) ≤
      φHat * l * ζ * |(φo y)⁻¹ - (sys.φ y)⁻¹| := by
  have h1 := l1Dist_toL1_eq_infoStateDist
    (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y
      (L1.measurable_coeFn σ) (L1.integrable_coeFn σ)).1
    (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      (L1.measurable_coeFn σ) (L1.integrable_coeFn σ)).1
  have hnorm : ∫ ξ, |(σ : EuclideanSpace ℝ (Fin n) → ℝ) ξ| ≤ ζ := by
    simpa [L1.norm_eq_integral_norm, Real.norm_eq_abs] using hζ
  change l1Dist ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y
      (L1.measurable_coeFn σ) (L1.integrable_coeFn σ)).1.toL1 _)
    ((infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y
      (L1.measurable_coeFn σ) (L1.integrable_coeFn σ)).1.toL1 _) ≤ _
  rw [h1]
  exact infoStateUpdate_robustness_fix_sigma sys hsys hφo_nn hφHat hl u y
    (L1.measurable_coeFn σ) (L1.integrable_coeFn σ) hnorm

/-- Observation likelihood reciprocal deviation
$Y_k(y) = |(\phi^\circ_k(y))^{-1} - (\phi(y))^{-1}|$. -/
def obsInvDeviation (φo φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  |(φo y)⁻¹ - (φ y)⁻¹|

lemma obsInvDeviation_def (φo φ : ℝ → ℝ) (y : ℝ) :
    obsInvDeviation φo φ y = |(φo y)⁻¹ - (φ y)⁻¹| := rfl

lemma obsInvDeviation_nonneg (φo φ : ℝ → ℝ) (y : ℝ) :
    0 ≤ obsInvDeviation φo φ y :=
  abs_nonneg _

/-- One-step inequality for `d_k = d(σ^\circ_k, σ_k)`:
$d_{k+1} \le \frac{c}{\phi(y_{k+1})} d_k + c \zeta Y_{k+1}(y_{k+1})$ with $c = \hat\phi l$. -/
theorem infoState_deviation_one_step {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : GaslightingEffort K) (u : CausalControl m K)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
    (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
    (y : Fin K → ℝ) {k : ℕ} (hk : k < K)
    (hζ : ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y k ξ| ≤ ζ) :
    infoStateDist (gaslightSeqFrom sys φo u σo₀ y (k + 1))
        (infoStateSeqFrom sys u σ₀ y (k + 1)) ≤
      (φHat * l / sys.φ (y ⟨k, hk⟩)) *
          infoStateDist (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k) +
        φHat * l * ζ * obsInvDeviation (φo ⟨k, hk⟩) sys.φ (y ⟨k, hk⟩) := by
  have hg_k := gaslightSeqFrom_integrable sys φo u hsys hφo_nn hφHat hl hσo₀_meas hσo₀_int y k
  have hs_k := infoStateSeqFrom_integrable sys u hsys hφHat hl hσ₀_meas hσ₀_int y k
  have hg_step := gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl
    (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩) hg_k.2 hg_k.1
  have hmid_step := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl
    (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩) hg_k.2 hg_k.1
  have hs_step := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl
    (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩) hs_k.2 hs_k.1
  rw [gaslightSeqFrom_succ_of_lt sys φo u σo₀ y hk, infoStateSeqFrom_succ_of_lt sys u σ₀ y hk]
  have htri := infoStateDist_triangle hg_step.1 hmid_step.1 hs_step.1
  have hlem2 := infoStateUpdate_robustness_fix_sigma sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl
    (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩) hg_k.2 hg_k.1 hζ
  have hlem1 := infoStateUpdate_robustness_fix_phi sys hsys hφHat hl
    (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩) hg_k.2 hg_k.1 hs_k.2 hs_k.1
  have hrew : (sys.φ (y ⟨k, hk⟩))⁻¹ * φHat * l = φHat * l / sys.φ (y ⟨k, hk⟩) := by
    rw [div_eq_inv_mul, mul_assoc]
  rw [hrew] at hlem1
  rw [obsInvDeviation_def]
  linarith

/-- Accumulated multi-stage information-state deviation upper bound $\tilde{d}_k(y_1, \dots, y_k)$:
$\frac{c^k d_0}{\prod_{j=0}^{k-1} \phi(y_j)} + \sum_{i=0}^{k-1} \frac{c^{k - i} \zeta Y_i(y_i)}{
\prod_{j=i+1}^{k-1} \phi(y_j)}$. -/
def infoStateDeviationBound (φ : ℝ → ℝ) (c ζ d₀ : ℝ) {K : ℕ} (φo : GaslightingEffort K)
    (y : Fin K → ℝ) (k : ℕ) (hk : k ≤ K) : ℝ :=
  (c ^ k * d₀) / (∏ j : Fin k, φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) +
    ∑ i : Fin k,
      (c ^ (k - i.1) * ζ * obsInvDeviation (φo ⟨i.1, lt_of_lt_of_le i.2 hk⟩) φ
        (y ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) /
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1),
        φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩))

@[simp]
lemma infoStateDeviationBound_zero (φ : ℝ → ℝ) (c ζ d₀ : ℝ) {K : ℕ} (φo : GaslightingEffort K)
    (y : Fin K → ℝ) (h0 : 0 ≤ K) :
    infoStateDeviationBound φ c ζ d₀ φo y 0 h0 = d₀ := by
  simp [infoStateDeviationBound]

lemma infoStateDeviationBound_succ (φ : ℝ → ℝ) (c ζ d₀ : ℝ) {K : ℕ} (φo : GaslightingEffort K)
    (y : Fin K → ℝ) {k : ℕ} (hk : k + 1 ≤ K) :
    infoStateDeviationBound φ c ζ d₀ φo y (k + 1) hk =
      (c / φ (y ⟨k, hk⟩)) *
          infoStateDeviationBound φ c ζ d₀ φo y k (Nat.le_of_lt hk) +
        c * ζ * obsInvDeviation (φo ⟨k, hk⟩) φ (y ⟨k, hk⟩) := by
  simp only [infoStateDeviationBound]
  rw [mul_add]
  have hd0 : (c / φ (y ⟨k, hk⟩)) *
      ((c ^ k * d₀) / ∏ j : Fin k, φ (y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt hk)⟩)) =
      (c ^ (k + 1) * d₀) / ∏ j : Fin (k + 1), φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    rw [Fin.prod_univ_castSucc, div_mul_div_comm]
    have hnum : c * (c ^ k * d₀) = c ^ (k + 1) * d₀ := by rw [pow_succ']; ring
    have hden : φ (y ⟨k, hk⟩) * ∏ x : Fin k, φ (y ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_lt hk)⟩) =
        (∏ x : Fin k, φ (y ⟨x.castSucc.1, lt_of_lt_of_le x.castSucc.2 hk⟩)) *
          φ (y ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩) := by
      rw [mul_comm]
      rfl
    rw [hnum, hden]
  have hsum : (c / φ (y ⟨k, hk⟩)) * ∑ i : Fin k,
        (c ^ (k - i.1) * ζ * obsInvDeviation (φo ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) φ
          (y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩)) /
        (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1),
          φ (y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt hk)⟩)) +
      c * ζ * obsInvDeviation (φo ⟨k, hk⟩) φ (y ⟨k, hk⟩) =
      ∑ i : Fin (k + 1),
        (c ^ (k + 1 - i.1) * ζ * obsInvDeviation (φo ⟨i.1, lt_of_lt_of_le i.2 hk⟩) φ
          (y ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) /
        (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.1 < j.1),
          φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
    rw [Finset.mul_sum, Fin.sum_univ_castSucc]
    have hfirst : (∑ i : Fin k,
        (c / φ (y ⟨k, hk⟩)) *
          ((c ^ (k - i.1) * ζ *
            obsInvDeviation (φo ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) φ
              (y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩)) /
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1),
            φ (y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt hk)⟩)))) =
        ∑ i : Fin k,
          (c ^ (k + 1 - i.castSucc.1) * ζ *
            obsInvDeviation (φo ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) φ
              (y ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩)) /
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.castSucc.1 < j.1),
            φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_mul_div_comm]
      have hpow : c * (c ^ (k - i.1) * ζ *
          obsInvDeviation (φo ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) φ
            (y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩)) =
          c ^ (k + 1 - i.castSucc.1) * ζ *
            obsInvDeviation (φo ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) φ
              (y ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hk⟩) := by
        have hsub : k + 1 - i.1 = k - i.1 + 1 := Nat.sub_add_comm (Nat.le_of_lt i.2)
        simp only [Fin.val_castSucc]
        rw [hsub, pow_succ']
        ring
      have hprod : φ (y ⟨k, hk⟩) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1),
            φ (y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt hk)⟩)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.castSucc.1 < j.1),
            φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
        let s' : Finset (Fin (k + 1)) :=
          Finset.univ.filter (fun j : Fin (k + 1) ↦ i.castSucc.1 < j.1)
        have hmem_last : Fin.last k ∈ s' := by
          simp [s', i.2]
        rw [← Finset.mul_prod_erase s' _ hmem_last]
        congr 1
        refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc,
            true_and, s']
          exact ⟨Fin.castSucc_ne_last j, hj⟩
        · intro a _ b _ hab
          exact Fin.castSucc_inj.mp hab
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc,
            true_and, s'] at hj
          refine ⟨⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) ?_⟩, ?_, ?_⟩
          · intro hjk
            exact hj.1 (Fin.ext hjk)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hj.2
          · ext; rfl
        · intro j _
          rfl
      rw [hpow, hprod]
    have hlast : c * ζ * obsInvDeviation (φo ⟨k, hk⟩) φ (y ⟨k, hk⟩) =
        (c ^ (k + 1 - (Fin.last k).1) * ζ *
          obsInvDeviation (φo ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩) φ
            (y ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩)) /
        (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ (Fin.last k).1 < j.1),
          φ (y ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
      have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦ (Fin.last k).1 < j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        exact Nat.lt_succ_iff.mp j.2
      rw [hfilt, Finset.prod_empty, div_one]
      simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_one]
    rw [hfirst, hlast]
  rw [add_assoc, hd0, ← hsum, ← add_assoc]

/-- **Information-state deviation bound**: given observations `y : Fin K → ℝ` and gaslighting
effort `φo`, the $L^1$ deviation between `gaslightSeqFrom` and `infoStateSeqFrom` at stage
`k ≤ K` satisfies
`d(σ^\circ_k, σ_k) ≤ infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo y k hk`,
regardless of the causal control `u`. -/
theorem infoState_deviation_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : GaslightingEffort K) (u : CausalControl m K)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
    (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
    (y : Fin K → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ K),
      (∀ j : Fin K, j.1 < k → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ) →
      infoStateDist (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k) ≤
        infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo y k hk
  | 0, hk, _ => by simp
  | k + 1, hk, hζ => by
    have ih := infoState_deviation_bound sys hsys φo u hφo_nn hφHat hl hσo₀_meas hσo₀_int
      hσ₀_meas hσ₀_int y k (Nat.le_of_lt hk) fun j hj ↦ hζ j (Nat.lt_succ_of_lt hj)
    have hstep := infoState_deviation_one_step sys hsys φo u hφo_nn hφHat hl hσo₀_meas hσo₀_int
      hσ₀_meas hσ₀_int y hk (hζ ⟨k, hk⟩ (Nat.lt_succ_self k))
    have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
    have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
    have hcoeff : 0 ≤ φHat * l / sys.φ (y ⟨k, hk⟩) :=
      div_nonneg (mul_nonneg hφHat_nn hl_nn) (hsys.2.2.2.1.nonneg _)
    rw [infoStateDeviationBound_succ sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo y hk]
    calc
      infoStateDist (gaslightSeqFrom sys φo u σo₀ y (k + 1))
          (infoStateSeqFrom sys u σ₀ y (k + 1))
        ≤ (φHat * l / sys.φ (y ⟨k, hk⟩)) *
            infoStateDist (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k) +
          φHat * l * ζ * obsInvDeviation (φo ⟨k, hk⟩) sys.φ (y ⟨k, hk⟩) := hstep
      _ ≤ (φHat * l / sys.φ (y ⟨k, hk⟩)) *
            infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo y k
              (Nat.le_of_lt hk) +
          φHat * l * ζ * obsInvDeviation (φo ⟨k, hk⟩) sys.φ (y ⟨k, hk⟩) := by
          linarith [mul_le_mul_of_nonneg_left ih hcoeff]

/-- Specialization of `infoState_deviation_bound` to `gaslightSeq` and `infoStateSeq` starting
from the common initial density `sys.ρ` (where `d₀ = 0`). -/
theorem gaslightSeq_deviation_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : GaslightingEffort K) (u : CausalControl m K)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (y : Fin K → ℝ) (k : ℕ) (hk : k ≤ K)
    (hζ : ∀ j : Fin K, j.1 < k → ∫ ξ, |gaslightSeq sys φo u y j.1 ξ| ≤ ζ) :
    infoStateDist (gaslightSeq sys φo u y k) (infoStateSeq sys u y k) ≤
      infoStateDeviationBound sys.φ (φHat * l) ζ 0 φo y k hk := by
  have h := infoState_deviation_bound sys hsys φo u hφo_nn hφHat hl
    hsys.2.1.measurable hsys.2.1.integrable hsys.2.1.measurable hsys.2.1.integrable y k hk hζ
  simpa [gaslightSeq, infoStateSeqFrom_rho_eq_infoStateSeq, infoStateDist_self] using h

/-- Canonical `L¹` accumulated information-state deviation bound expressed in terms of `l1Dist` on
`EuclideanSpace ℝ (Fin n) →₁[volume] ℝ`. -/
theorem infoState_deviation_bound_lp {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : GaslightingEffort K) (u : CausalControl m K)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
    (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
    (y : Fin K → ℝ) (k : ℕ) (hk : k ≤ K)
    (hζ : ∀ j : Fin K, j.1 < k →
      ‖(gaslightSeqFrom_integrable sys φo u hsys hφo_nn hφHat hl hσo₀_meas hσo₀_int y j.1).1.toL1
        (gaslightSeqFrom sys φo u σo₀ y j.1)‖ ≤ ζ) :
    l1Dist
        ((gaslightSeqFrom_integrable sys φo u hsys hφo_nn hφHat hl hσo₀_meas hσo₀_int y k).1.toL1
          (gaslightSeqFrom sys φo u σo₀ y k))
        ((infoStateSeqFrom_integrable sys u hsys hφHat hl hσ₀_meas hσ₀_int y k).1.toL1
          (infoStateSeqFrom sys u σ₀ y k)) ≤
      infoStateDeviationBound sys.φ (φHat * l) ζ
        (l1Dist (hσo₀_int.toL1 σo₀) (hσ₀_int.toL1 σ₀)) φo y k hk := by
  rw [l1Dist_toL1_eq_infoStateDist, l1Dist_toL1_eq_infoStateDist]
  refine infoState_deviation_bound sys hsys φo u hφo_nn hφHat hl hσo₀_meas hσo₀_int
    hσ₀_meas hσ₀_int y k hk fun j hj ↦ ?_
  simpa [norm_toL1_eq_integral_abs] using hζ j hj

/-- Existence of a positive uniform $L^1$-norm bound `ζ > 0` for any finite gaslighted
information-state trajectory `gaslightSeqFrom sys φo u σo₀ y`. -/
lemma exists_gaslightSeqFrom_l1_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K)
    (σo₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin K → ℝ) (k : ℕ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ j : Fin K, j.1 < k → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ := by
  let f : Fin K → ℝ := fun j ↦ ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ|
  refine ⟨1 + ∑ j : Fin K, f j, ?_, fun j _ ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ j : Fin K, f j :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  · have hle : f j ≤ ∑ i : Fin K, f i :=
      Finset.single_le_sum (fun i _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith

end

end Papers.arxiv_2304_01134
