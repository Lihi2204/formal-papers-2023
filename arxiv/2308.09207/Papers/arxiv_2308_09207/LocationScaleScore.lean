module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.LocationScaleResidualLemmas
public import Papers.arxiv_2308_09207.StochasticOrder

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Location–Scale Conditional Score Estimation Theorems (Section 4.2, Theorems 6–8)

Formalization of Section 4.2 and Section 4.3 from Harvey Klyne and Rajen D. Shah, *Average
partial effect estimation
using double machine learning* (`main_aos.tex`):

- **Model quantities (`\eqref{eq:rho_est}`)**: `locScaleScoreEst`, `locScaleRelMeanErr`,
  `locScaleRelScaleErr`, `locScaleCondErrorA_rho`, `locScaleCondErrorA_m`,
  `locScaleCondErrorA_sigma`, `locScaleCondErrorA_epsHat`.
- **Theorem 6**: `known_family_score_rate`, proving
  `A_ρ^{(n)} = O_𝒫(A_m^{(n)} + A_σ^{(n)})` when `ρ_e` is known and Lipschitz with `E[ρ_e(ε)²] < ∞`.
- **Theorem 7**: `subgaussian_locScale_score_rate`, proving
  `A_ρ^{(n)} = O_𝒫(A_m^{(n)} + A_σ^{(n)} + A_{\hat ε}^{(n)})` for sub-Gaussian residuals with
  Lipschitz score and high-probability scale-error control `|u_σ| ≤ (18 √C_ρ C_ε)⁻¹`.
- **Theorem 8**: `location_only_score_rate`, proving
  `A_ρ^{(n)} = O_𝒫(A_m^{(n)} + A_{\hat ε}^{(n)})` in the homoscedastic location-only model
  (`σ_P ≡ 1`, `hatσ ≡ 1`) with zero moment assumptions on `ε_P`.

## Source correspondence

- `main_aos.tex`:
  - Section 4.2 (`\eqref{eq:rho_est}` and lines 766–778): `locScaleScoreEst`,
    `locScaleRelMeanErr`, `locScaleRelScaleErr`, `locScaleCondErrorA_rho`,
    `locScaleCondErrorA_m`, `locScaleCondErrorA_sigma`, `locScaleCondErrorA_epsHat`.
  - Section 4.2.1 (`\label{thm:knownscoreestimation}`, lines 796–816, proof lines 1775–1847):
    `known_family_score_rate`.
  - Section 4.2.2 (`\label{thm:subgscoreestimation}`, lines 827–852, proof lines 1875–1916):
    `subgaussian_locScale_score_rate`.
  - Section 4.3 (`\label{thm:homscoreestimation}`, lines 866–880, proof lines 1918–1940):
    `location_only_score_rate`.

## Source notes

1. In `subgaussian_locScale_score_rate` and `known_family_score_rate`, positive estimated scale
   `0 < hatσ p n ω z` is guarded explicitly alongside `σ_P / hatσ = O_𝒫(1)` (matching the text
   "non-negative scale estimates" in line 751 and positivity in line 1817).
2. In `subgaussian_locScale_score_rate`, the conditional score
   approximation and shift lemmas use the Jacobian-corrected `estResidualScore`
   (`LocationScaleScoreCore.lean`, `LocationScaleResidualLemmas.lean`); here
   `C_σ := (18 √C_ρ C_ε)⁻¹` satisfies `C_σ ≤ 1 / 18 < 1` automatically via Cramér–Rao
   (`one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore`).
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

/-! ### 1. Location–Scale Estimators, Relative Errors, and Conditional MSEs -/

section Definitions

/-- Estimated conditional score in the location–scale model (`\eqref{eq:rho_est}`):
`\hat\rho(x, z) = (\hat\sigma(z))⁻¹ * \hat\rho_{\hat\varepsilon}((x - \hat m(z)) / \hat\sigma(z))`.
-/
noncomputable def locScaleScoreEst {𝒵 : Type*} (mHat σHat : 𝒵 → ℝ) (ρHatEps : ℝ → ℝ)
    (x : ℝ) (z : 𝒵) : ℝ :=
  (σHat z)⁻¹ * ρHatEps ((x - mHat z) / σHat z)

/-- Definitional unfolding of `locScaleScoreEst`. -/
theorem locScaleScoreEst_def {𝒵 : Type*} (mHat σHat : 𝒵 → ℝ) (ρHatEps : ℝ → ℝ) :
    locScaleScoreEst mHat σHat ρHatEps =
      fun x z ↦ (σHat z)⁻¹ * ρHatEps ((x - mHat z) / σHat z) := by
  rfl

/-- Pointwise evaluation of `locScaleScoreEst`. -/
@[simp, grind =]
theorem locScaleScoreEst_apply {𝒵 : Type*} (mHat σHat : 𝒵 → ℝ) (ρHatEps : ℝ → ℝ)
    (x : ℝ) (z : 𝒵) :
    locScaleScoreEst mHat σHat ρHatEps x z = (σHat z)⁻¹ * ρHatEps ((x - mHat z) / σHat z) := by
  rfl

/-- Relative conditional-mean estimation error `u_m(z) = (\hat m(z) - m_P(z)) / \sigma_P(z)`. -/
noncomputable def locScaleRelMeanErr {𝒵 : Type*} (m_P σ_P mHat : 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  (mHat z - m_P z) / σ_P z

/-- Definitional unfolding of `locScaleRelMeanErr`. -/
theorem locScaleRelMeanErr_def {𝒵 : Type*} (m_P σ_P mHat : 𝒵 → ℝ) :
    locScaleRelMeanErr m_P σ_P mHat = fun z ↦ (mHat z - m_P z) / σ_P z := by
  rfl

/-- Pointwise evaluation of `locScaleRelMeanErr`. -/
@[simp, grind =]
theorem locScaleRelMeanErr_apply {𝒵 : Type*} (m_P σ_P mHat : 𝒵 → ℝ) (z : 𝒵) :
    locScaleRelMeanErr m_P σ_P mHat z = (mHat z - m_P z) / σ_P z := by
  rfl

/-- Relative conditional-scale estimation error
`u_\sigma(z) = (\hat\sigma(z) - \sigma_P(z)) / \sigma_P(z)`. -/
noncomputable def locScaleRelScaleErr {𝒵 : Type*} (σ_P σHat : 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  (σHat z - σ_P z) / σ_P z

/-- Definitional unfolding of `locScaleRelScaleErr`. -/
theorem locScaleRelScaleErr_def {𝒵 : Type*} (σ_P σHat : 𝒵 → ℝ) :
    locScaleRelScaleErr σ_P σHat = fun z ↦ (σHat z - σ_P z) / σ_P z := by
  rfl

/-- Pointwise evaluation of `locScaleRelScaleErr`. -/
@[simp, grind =]
theorem locScaleRelScaleErr_apply {𝒵 : Type*} (σ_P σHat : 𝒵 → ℝ) (z : 𝒵) :
    locScaleRelScaleErr σ_P σHat z = (σHat z - σ_P z) / σ_P z := by
  rfl

/-- Conditional mean-squared conditional-score estimation error
`A_\rho^{(n)} = E_P[(\rho_P(X, Z) - \hat\rho^{(n)}(X, Z))² | D^{(n)}]` in the location–scale
model `X = m_P(Z) + \sigma_P(Z) \varepsilon_P` with `\varepsilon_P ~ \mu_e` independent of
`Z ~ P_Z`. -/
noncomputable def locScaleCondErrorA_rho {𝒵 : Type*} [MeasurableSpace 𝒵]
    (μ_e : Measure ℝ) (P_Z : Measure 𝒵) (ρ_e : ℝ → ℝ) (m_P σ_P mHat σHat : 𝒵 → ℝ)
    (ρHatEps : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ez : ℝ × 𝒵, ENNReal.ofReal
    (((σ_P ez.2)⁻¹ * ρ_e ez.1 -
      locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2)
    ∂(μ_e.prod P_Z)

/-- Definitional unfolding of `locScaleCondErrorA_rho`. -/
theorem locScaleCondErrorA_rho_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (μ_e : Measure ℝ) (P_Z : Measure 𝒵) (ρ_e : ℝ → ℝ) (m_P σ_P mHat σHat : 𝒵 → ℝ)
    (ρHatEps : ℝ → ℝ) :
    locScaleCondErrorA_rho μ_e P_Z ρ_e m_P σ_P mHat σHat ρHatEps =
      ∫⁻ ez : ℝ × 𝒵, ENNReal.ofReal
        (((σ_P ez.2)⁻¹ * ρ_e ez.1 -
          locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2)
        ∂(μ_e.prod P_Z) := by
  rfl

/-- Conditional mean-squared relative conditional-mean error
`A_m^{(n)} = E_P[u_m(Z)² | D^{(n)}]`. -/
noncomputable def locScaleCondErrorA_m {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P_Z : Measure 𝒵) (m_P σ_P mHat : 𝒵 → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (locScaleRelMeanErr m_P σ_P mHat z ^ 2) ∂P_Z

/-- Definitional unfolding of `locScaleCondErrorA_m`. -/
theorem locScaleCondErrorA_m_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P_Z : Measure 𝒵) (m_P σ_P mHat : 𝒵 → ℝ) :
    locScaleCondErrorA_m P_Z m_P σ_P mHat =
      ∫⁻ z, ENNReal.ofReal (locScaleRelMeanErr m_P σ_P mHat z ^ 2) ∂P_Z := by
  rfl

/-- Conditional mean-squared relative conditional-scale error
`A_\sigma^{(n)} = E_P[u_\sigma(Z)² | D^{(n)}]`. -/
noncomputable def locScaleCondErrorA_sigma {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P_Z : Measure 𝒵) (σ_P σHat : 𝒵 → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (locScaleRelScaleErr σ_P σHat z ^ 2) ∂P_Z

/-- Definitional unfolding of `locScaleCondErrorA_sigma`. -/
theorem locScaleCondErrorA_sigma_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P_Z : Measure 𝒵) (σ_P σHat : 𝒵 → ℝ) :
    locScaleCondErrorA_sigma P_Z σ_P σHat =
      ∫⁻ z, ENNReal.ofReal (locScaleRelScaleErr σ_P σHat z ^ 2) ∂P_Z := by
  rfl

/-- Conditional mean-squared univariate residual-score error
`A_{\hat\varepsilon}^{(n)} =`
`E_P[(\rho_{\hat\varepsilon}(\hat\varepsilon) - \hat\rho_{\hat\varepsilon}(\hat\varepsilon))² |`
`D^{(n)}]`,
with `\hat\varepsilon = (\varepsilon - u_m(Z)) / (1 + u_\sigma(Z))` and
`\rho_{\hat\varepsilon} = estResidualScore P_Z p_e u_m u_\sigma`. -/
noncomputable def locScaleCondErrorA_epsHat {𝒵 : Type*} [MeasurableSpace 𝒵]
    (μ_e : Measure ℝ) (P_Z : Measure 𝒵) (p_e : ℝ → ℝ) (m_P σ_P mHat σHat : 𝒵 → ℝ)
    (ρHatEps : ℝ → ℝ) : ℝ≥0∞ :=
  let u_m := locScaleRelMeanErr m_P σ_P mHat
  let u_σ := locScaleRelScaleErr σ_P σHat
  let ρ_hat := estResidualScore P_Z p_e u_m u_σ
  ∫⁻ ez : ℝ × 𝒵, ENNReal.ofReal
    ((ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
      ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)
    ∂(μ_e.prod P_Z)

/-- Definitional unfolding of `locScaleCondErrorA_epsHat`. -/
theorem locScaleCondErrorA_epsHat_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (μ_e : Measure ℝ) (P_Z : Measure 𝒵) (p_e : ℝ → ℝ) (m_P σ_P mHat σHat : 𝒵 → ℝ)
    (ρHatEps : ℝ → ℝ) :
    locScaleCondErrorA_epsHat μ_e P_Z p_e m_P σ_P mHat σHat ρHatEps =
      let u_m := locScaleRelMeanErr m_P σ_P mHat
      let u_σ := locScaleRelScaleErr σ_P σHat
      let ρ_hat := estResidualScore P_Z p_e u_m u_σ
      ∫⁻ ez : ℝ × 𝒵, ENNReal.ofReal
        ((ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)
        ∂(μ_e.prod P_Z) := by
  rfl

end Definitions

/-! ### 2. Helpers for `IsBigORateUniformENNReal` Zero-Error and Good-Event Reduction -/

section Helpers

private lemma integrable_of_integral_eq_one_lss {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma isProbabilityMeasure_withDensity_lss {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hint_p := integrable_of_integral_eq_one_lss hint
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun x ↦ (hpos x).le), hint,
    ENNReal.ofReal_one]

private lemma ae_zero_of_lintegral_sq_eq_zero {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} {u : 𝒵 → ℝ} (hu : Measurable u)
    (hzero : ∫⁻ z, ENNReal.ofReal (u z ^ 2) ∂P_Z = 0) :
    u =ᵐ[P_Z] 0 := by
  have h1 : (fun z ↦ ENNReal.ofReal (u z ^ 2)) =ᵐ[P_Z] 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hu.pow_const 2))).mp hzero
  filter_upwards [h1] with z hz
  change ENNReal.ofReal (u z ^ 2) = 0 at hz
  rw [ENNReal.ofReal_eq_zero] at hz
  exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))

private lemma estResidualDensity_eq_of_ae_zero {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z] {p_e : ℝ → ℝ}
    {u_m u_σ : 𝒵 → ℝ} (hum_ae : u_m =ᵐ[P_Z] 0) (huσ_ae : u_σ =ᵐ[P_Z] 0) (t : ℝ) :
    estResidualDensity P_Z p_e u_m u_σ t = p_e t := by
  rw [estResidualDensity_apply]
  have hae : (fun z ↦ (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)) =ᵐ[P_Z]
      fun _ ↦ p_e t := by
    filter_upwards [hum_ae, huσ_ae] with z hm hσ
    simp [hm, hσ]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma estResidualScore_eq_of_ae_zero {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z] {p_e : ℝ → ℝ}
    {u_m u_σ : 𝒵 → ℝ} (hum_ae : u_m =ᵐ[P_Z] 0) (huσ_ae : u_σ =ᵐ[P_Z] 0) (t : ℝ) :
    estResidualScore P_Z p_e u_m u_σ t = univariateScore p_e t := by
  have heq : estResidualDensity P_Z p_e u_m u_σ = p_e :=
    funext (estResidualDensity_eq_of_ae_zero hum_ae huσ_ae)
  rw [estResidualScore_apply, univariateScore_apply, heq, univariateScore_apply]

private lemma integrable_ofReal_sq_to_real_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} {M : ℝ} (hg : Measurable g)
    (hg_bdd : ∀ x, ‖g x‖ ≤ M) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
  have hint : Integrable (fun x ↦ g x ^ 2) μ :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hg_bdd x) 2)
  exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm

private lemma integrable_locScale_err_sq_of_bdd {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsFiniteMeasure P_Z] {u : 𝒵 → ℝ} {M : ℝ} (hu : Measurable u)
    (hu_bdd : ∀ z, |u z| ≤ M) :
    Integrable (fun z ↦ u z ^ 2) P_Z :=
  Integrable.of_bound (hu.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd z) 2)

private lemma locScale_sq_add_three_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma locScale_sq_add_two_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma bigORateUniformENNReal_of_good_event {κ Ω : Type*}
    [MeasurableSpace Ω] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {A V : κ → ℕ → Ω → ℝ≥0∞}
    (hV_ne_top : ∀ p n ω, V p n ω ≠ ⊤)
    (hA_zero : ∀ p n ω, V p n ω = 0 → A p n ω = 0)
    (hgood : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
      (P p).real {ω | ENNReal.ofReal K * V p n ω < A p n ω} < ε) :
    IsBigORateUniformENNReal P A V := by
  classical
  rw [isBigORateUniformENNReal_iff]
  let R : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦ if V p n ω = 0 then 0 else A p n ω / V p n ω
  refine ⟨R, fun p n ω ↦ ?_, ?_⟩
  · by_cases h0 : V p n ω = 0
    · simp [R, h0, hA_zero p n ω h0]
    · simp only [R, h0, ↓reduceIte]
      exact (ENNReal.mul_div_cancel' (fun h ↦ absurd h h0)
        (fun h ↦ absurd h (hV_ne_top p n ω))).symm
  · rw [isBigOUniformENNReal_iff]
    intro ε hε
    obtain ⟨K, hK, N, hN⟩ := hgood ε hε
    refine ⟨K, hK, N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
    intro ω hω
    change ENNReal.ofReal K < R p n ω at hω
    change ENNReal.ofReal K * V p n ω < A p n ω
    by_cases h0 : V p n ω = 0
    · simp only [R, h0, ↓reduceIte] at hω
      exact absurd hω not_lt_zero
    · simp only [R, h0, ↓reduceIte] at hω
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl (hV_ne_top p n ω))).mp hω

private lemma locScaleCondErrorA_rho_eq_zero_of_errors_zero {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z]
    {p_e : ℝ → ℝ} (hp : Continuous p_e) (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    {m_P σ_P mHat σHat : 𝒵 → ℝ} {ρHatEps : ℝ → ℝ}
    (hmP : Measurable m_P) (hσP : Measurable σ_P)
    (hmHat : Measurable mHat) (hσHat : Measurable σHat) (hρHat : Measurable ρHatEps)
    (hσP_pos : ∀ z, 0 < σ_P z)
    (hAm0 : locScaleCondErrorA_m P_Z m_P σ_P mHat = 0)
    (hAσ0 : locScaleCondErrorA_sigma P_Z σ_P σHat = 0)
    (hAeps0 : locScaleCondErrorA_epsHat (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x)))
      P_Z p_e m_P σ_P mHat σHat ρHatEps = 0) :
    locScaleCondErrorA_rho (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x)))
      P_Z (univariateScore p_e) m_P σ_P mHat σHat ρHatEps = 0 := by
  set μ_e : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_lss hpos hint
  set u_m := locScaleRelMeanErr m_P σ_P mHat
  set u_σ := locScaleRelScaleErr σ_P σHat
  have hum_meas : Measurable u_m := (hmHat.sub hmP).div hσP
  have huσ_meas : Measurable u_σ := (hσHat.sub hσP).div hσP
  have hum_ae : u_m =ᵐ[P_Z] 0 := ae_zero_of_lintegral_sq_eq_zero hum_meas hAm0
  have huσ_ae : u_σ =ᵐ[P_Z] 0 := ae_zero_of_lintegral_sq_eq_zero huσ_meas hAσ0
  have hm_ae : ∀ᵐ z ∂P_Z, mHat z = m_P z := by
    filter_upwards [hum_ae] with z hm
    have h0 : (mHat z - m_P z) / σ_P z = 0 := hm
    rw [div_eq_zero_iff] at h0
    exact sub_eq_zero.mp (h0.resolve_right (hσP_pos z).ne')
  have hσ_ae : ∀ᵐ z ∂P_Z, σHat z = σ_P z := by
    filter_upwards [huσ_ae] with z hσ
    have h0 : (σHat z - σ_P z) / σ_P z = 0 := hσ
    rw [div_eq_zero_iff] at h0
    exact sub_eq_zero.mp (h0.resolve_right (hσP_pos z).ne')
  have hrho_hat_eq : estResidualScore P_Z p_e u_m u_σ = univariateScore p_e :=
    funext (estResidualScore_eq_of_ae_zero hum_ae huσ_ae)
  have hmeas_epsHat : Measurable (fun ez : ℝ × 𝒵 ↦
      ENNReal.ofReal ((estResidualScore P_Z p_e u_m u_σ ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)) := by
    rw [hrho_hat_eq, univariateScore_def]
    have hT : Measurable (fun ez : ℝ × 𝒵 ↦ (ez.1 - u_m ez.2) / (1 + u_σ ez.2)) :=
      (measurable_fst.sub (hum_meas.comp measurable_snd)).div
        (measurable_const.add (huσ_meas.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      ((((((measurable_deriv p_e).div hp.measurable).comp hT).sub (hρHat.comp hT))).pow_const 2)
  have h_ae_eps0 : (fun ez : ℝ × 𝒵 ↦
      ENNReal.ofReal ((estResidualScore P_Z p_e u_m u_σ ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)) =ᵐ[μ_e.prod P_Z] 0 :=
    (lintegral_eq_zero_iff hmeas_epsHat).mp hAeps0
  have h_ae_z_prod : ∀ᵐ ez : ℝ × 𝒵 ∂(μ_e.prod P_Z), mHat ez.2 = m_P ez.2 ∧ σHat ez.2 = σ_P ez.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hm_ae.and hσ_ae)
  rw [locScaleCondErrorA_rho_def, lintegral_eq_zero_iff']
  · filter_upwards [h_ae_eps0, h_ae_z_prod] with ez h_eps ⟨hmz, hσz⟩
    change ENNReal.ofReal
      ((estResidualScore P_Z p_e u_m u_σ ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) = 0 at h_eps
    rw [hrho_hat_eq, ENNReal.ofReal_eq_zero] at h_eps
    have hdiff0 : univariateScore p_e ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) =
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h_eps (sq_nonneg _)))
    have humz0 : u_m ez.2 = 0 := by simp [u_m, hmz]
    have huσz0 : u_σ ez.2 = 0 := by simp [u_σ, hσz]
    have harg0 : (ez.1 - u_m ez.2) / (1 + u_σ ez.2) = ez.1 := by simp [humz0, huσz0]
    rw [harg0] at hdiff0
    have harg1 : (m_P ez.2 + σ_P ez.2 * ez.1 - mHat ez.2) / σHat ez.2 = ez.1 := by
      rw [hmz, hσz]; field_simp [(hσP_pos ez.2).ne']; ring
    change ENNReal.ofReal (((σ_P ez.2)⁻¹ * univariateScore p_e ez.1 -
      locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2) = 0
    rw [locScaleScoreEst_apply, harg1, hσz, hdiff0, sub_self, sq, mul_zero, ENNReal.ofReal_zero]
  · refine ENNReal.measurable_ofReal.aemeasurable.comp_measurable ?_
    have hρe_m : Measurable (univariateScore p_e) := by
      rw [univariateScore_def]
      exact (measurable_deriv p_e).div hp.measurable
    exact ((((hσP.inv.comp measurable_snd).mul (hρe_m.comp measurable_fst)).sub
      ((hσHat.inv.comp measurable_snd).mul (hρHat.comp
        ((((hmP.comp measurable_snd).add ((hσP.comp measurable_snd).mul measurable_fst)).sub
          (hmHat.comp measurable_snd)).div (hσHat.comp measurable_snd)))))).pow_const 2

private lemma integrable_of_lintegral_ofReal_sq_ne_top {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} {u : 𝒵 → ℝ} (hu : Measurable u)
    (hne : ∫⁻ z, ENNReal.ofReal (u z ^ 2) ∂P_Z ≠ ⊤) :
    Integrable (fun z ↦ u z ^ 2) P_Z := by
  refine ⟨(hu.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
  exact lt_top_iff_ne_top.mpr hne

private lemma lintegral_locScale_known_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z] {μ_e : Measure ℝ} [IsProbabilityMeasure μ_e]
    {ρ_e : ℝ → ℝ} {m_P σ_P mHat σHat : 𝒵 → ℝ} {c_σ M C_ρ E₂ R₂ : ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : ∀ z, c_σ ≤ σ_P z) (hhatσ_pos : ∀ z, 0 < σHat z)
    (hσ_ratio : ∀ z, σ_P z / σHat z ≤ M)
    (hum_bdd : ∀ z, |(mHat z - m_P z) / σ_P z| ≤ M)
    (hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y|)
    (hmP : Measurable m_P) (hσP : Measurable σ_P)
    (hmHat : Measurable mHat) (hσHat : Measurable σHat)
    (hε_sq : Integrable (fun e : ℝ ↦ e ^ 2) μ_e) (hε_sq_le : ∫ e : ℝ, e ^ 2 ∂μ_e ≤ E₂)
    (hρ_sq : Integrable (fun e : ℝ ↦ ρ_e e ^ 2) μ_e) (hρ_sq_le : ∫ e : ℝ, ρ_e e ^ 2 ∂μ_e ≤ R₂)
    (hAm_ne_top : locScaleCondErrorA_m P_Z m_P σ_P mHat ≠ ⊤)
    (hAσ_ne_top : locScaleCondErrorA_sigma P_Z σ_P σHat ≠ ⊤) :
    locScaleCondErrorA_rho μ_e P_Z ρ_e m_P σ_P mHat σHat ρ_e ≤
      ENNReal.ofReal (2 * (C_ρ / c_σ) ^ 2 + (M / c_σ) ^ 2 *
        (8 * R₂ + (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (E₂ + M ^ 2))) *
        (locScaleCondErrorA_m P_Z m_P σ_P mHat + locScaleCondErrorA_sigma P_Z σ_P σHat) := by
  have hum_meas : Measurable (locScaleRelMeanErr m_P σ_P mHat) := (hmHat.sub hmP).div hσP
  have huσ_meas : Measurable (locScaleRelScaleErr σ_P σHat) := (hσHat.sub hσP).div hσP
  have hum_sq_int : Integrable (fun z ↦ locScaleRelMeanErr m_P σ_P mHat z ^ 2) P_Z :=
    integrable_of_lintegral_ofReal_sq_ne_top hum_meas hAm_ne_top
  have huσ_sq_int : Integrable (fun z ↦ locScaleRelScaleErr σ_P σHat z ^ 2) P_Z :=
    integrable_of_lintegral_ofReal_sq_ne_top huσ_meas hAσ_ne_top
  have hIndep : (Prod.fst : ℝ × 𝒵 → ℝ) ⟂ᵢ[μ_e.prod P_Z] (Prod.snd : ℝ × 𝒵 → 𝒵) :=
    indepFun_prod measurable_id measurable_id
  have hε_sq_prod : Integrable (fun ez : ℝ × 𝒵 ↦ ez.1 ^ 2) (μ_e.prod P_Z) :=
    hε_sq.comp_fst P_Z
  have hε_sq_prod_le : ∫ ez : ℝ × 𝒵, ez.1 ^ 2 ∂(μ_e.prod P_Z) ≤ E₂ := by
    rw [integral_fun_fst (fun e : ℝ ↦ e ^ 2), probReal_univ, one_smul]; exact hε_sq_le
  have hρ_sq_prod : Integrable (fun ez : ℝ × 𝒵 ↦ ρ_e ez.1 ^ 2) (μ_e.prod P_Z) :=
    hρ_sq.comp_fst P_Z
  have hρ_sq_prod_le : ∫ ez : ℝ × 𝒵, ρ_e ez.1 ^ 2 ∂(μ_e.prod P_Z) ≤ R₂ := by
    rw [integral_fun_fst (fun e : ℝ ↦ ρ_e e ^ 2), probReal_univ, one_smul]; exact hρ_sq_le
  have huσ_sq_prod : Integrable (fun ez : ℝ × 𝒵 ↦
      ((σHat ez.2 - σ_P ez.2) / σ_P ez.2) ^ 2) (μ_e.prod P_Z) :=
    huσ_sq_int.comp_snd μ_e
  obtain ⟨hlhs_int, hlhs_le⟩ := knownScore_sq_error_le (ε := Prod.fst) (Z := Prod.snd)
    hcσ hσ_ge hhatσ_pos hσ_ratio hum_bdd hρ_lip hmP hσP hmHat hσHat
    measurable_fst.aemeasurable measurable_snd.aemeasurable hIndep
    hε_sq_prod hε_sq_prod_le hρ_sq_prod hρ_sq_prod_le huσ_sq_prod
  have hAm_eq : locScaleCondErrorA_m P_Z m_P σ_P mHat =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, ((mHat ez.2 - m_P ez.2) / σ_P ez.2) ^ 2 ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_m_def,
      ← ofReal_integral_eq_lintegral_ofReal hum_sq_int (.of_forall fun _ ↦ sq_nonneg _),
      ← one_smul ℝ (∫ x, locScaleRelMeanErr m_P σ_P mHat x ^ 2 ∂P_Z), ← probReal_univ (μ := μ_e),
      ← integral_fun_snd (fun z ↦ locScaleRelMeanErr m_P σ_P mHat z ^ 2)]
    rfl
  have hAσ_eq : locScaleCondErrorA_sigma P_Z σ_P σHat =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, ((σHat ez.2 - σ_P ez.2) / σ_P ez.2) ^ 2 ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_sigma_def,
      ← ofReal_integral_eq_lintegral_ofReal huσ_sq_int (.of_forall fun _ ↦ sq_nonneg _),
      ← one_smul ℝ (∫ x, locScaleRelScaleErr σ_P σHat x ^ 2 ∂P_Z), ← probReal_univ (μ := μ_e),
      ← integral_fun_snd (fun z ↦ locScaleRelScaleErr σ_P σHat z ^ 2)]
    rfl
  have hArho_eq : locScaleCondErrorA_rho μ_e P_Z ρ_e m_P σ_P mHat σHat ρ_e =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
        (σHat ez.2)⁻¹ * ρ_e ((m_P ez.2 + σ_P ez.2 * ez.1 - mHat ez.2) / σHat ez.2)) ^ 2
        ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_rho_def]
    simp_rw [locScaleScoreEst_apply]
    exact (ofReal_integral_eq_lintegral_ofReal hlhs_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hE2_nn : 0 ≤ E₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hε_sq_le
  have hR2_nn : 0 ≤ R₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hρ_sq_le
  rw [hArho_eq, hAm_eq, hAσ_eq,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlhs_le

private lemma lintegral_locScale_subg_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z] {p_e : ℝ → ℝ}
    {m_P σ_P mHat σHat : 𝒵 → ℝ} {ρHatEps : ℝ → ℝ} {c_σ M C_m C_ρ C_ε : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hCε : 0 < C_ε)
    (hsub_e : HasSubgaussianMGF (id : ℝ → ℝ) ⟨C_ε ^ 2, sq_nonneg C_ε⟩
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))))
    (hcσ : 0 < c_σ) (hσ_ge : ∀ z, c_σ ≤ σ_P z) (hhatσ_pos : ∀ z, 0 < σHat z)
    (hσ_inv : ∀ z, (σHat z)⁻¹ ≤ M)
    (hmP : Measurable m_P) (hσP : Measurable σ_P) (hmHat : Measurable mHat)
    (hσHat : Measurable σHat) (hρHat : Measurable ρHatEps)
    (hCm : ∀ z, |locScaleRelMeanErr m_P σ_P mHat z| ≤ C_m)
    (hCσ : ∀ z, |locScaleRelScaleErr σ_P σHat z| ≤ (18 * Real.sqrt C_ρ * C_ε)⁻¹)
    (hAm_ne_top : locScaleCondErrorA_m P_Z m_P σ_P mHat ≠ ⊤)
    (hAσ_ne_top : locScaleCondErrorA_sigma P_Z σ_P σHat ≠ ⊤)
    (hAeps_ne_top : locScaleCondErrorA_epsHat
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x)))
      P_Z p_e m_P σ_P mHat σHat ρHatEps ≠ ⊤) :
    let C_σ : ℝ := (18 * Real.sqrt C_ρ * C_ε)⁻¹
    let K_approx : ℝ := 18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) *
      ((4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ)) +
        4 * C_ρ ^ 2 * (1 + C_σ) ^ 2)
    let K_σ : ℝ := 1 / (1 - C_σ)
    let B_D : ℝ := 8 * (397 * C_ρ ^ 2 + 576 * C_ρ ^ 4 * K_σ ^ 4 * C_σ ^ 4 * (3 * C_ε) ^ 4 +
      576 * C_ρ ^ 4 * K_σ ^ 4 * C_m ^ 4)
    let K_shift : ℝ := 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D * ((3 * C_ε) ^ 2 + 1)
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    locScaleCondErrorA_rho μ_e P_Z (univariateScore p_e) m_P σ_P mHat σHat ρHatEps ≤
      ENNReal.ofReal (4 * max M 0 ^ 2 * max (2 * C_ρ + K_approx + K_shift) 1) *
        (locScaleCondErrorA_m P_Z m_P σ_P mHat + locScaleCondErrorA_sigma P_Z σ_P σHat +
          locScaleCondErrorA_epsHat μ_e P_Z p_e m_P σ_P mHat σHat ρHatEps) := by
  intro C_σ K_approx K_σ B_D K_shift μ_e
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_lss hpos hint
  set ρ_e := univariateScore p_e
  set u_m := locScaleRelMeanErr m_P σ_P mHat
  set u_σ := locScaleRelScaleErr σ_P σHat
  set ρ_hat := estResidualScore P_Z p_e u_m u_σ
  have hum_meas : Measurable u_m := (hmHat.sub hmP).div hσP
  have huσ_meas : Measurable u_σ := (hσHat.sub hσP).div hσP
  have hsmall : Real.sqrt C_ρ * C_σ * C_ε ≤ 1 / 18 := by
    have h1 : Real.sqrt C_ρ * C_σ * C_ε = 1 / 18 := by
      dsimp [C_σ]
      have hs : Real.sqrt C_ρ ≠ 0 := (Real.sqrt_pos.mpr hCρ_pos).ne'
      field_simp [hs, hCε.ne']
    linarith
  have hcr : 1 ≤ Real.sqrt C_ρ * C_ε :=
    one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore hp hp' hpos hint hCρ
      ⟨aemeasurable_id, by simp⟩ hsub_e hCε.le
  have hCσ_nn : 0 ≤ C_σ := by dsimp [C_σ]; positivity
  have hCσ_le : C_σ ≤ 1 / 18 := by
    have h1 : C_σ * 1 ≤ C_σ * (Real.sqrt C_ρ * C_ε) := mul_le_mul_of_nonneg_left hcr hCσ_nn
    linarith
  have hCσ_lt : C_σ < 1 := by linarith
  have huσ_pos (z : 𝒵) : 0 < 1 + u_σ z := by linarith [neg_le_of_abs_le (hCσ z)]
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hρ_meas : Measurable ρ_e := hρ_cont.measurable
  have hp_bdd : ∀ x, |p_e x| ≤ 2 * Real.sqrt (2 * C_ρ) := fun x ↦ by
    rw [abs_of_pos (hpos x)]
    exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ x
  have hρhat_diff : Differentiable ℝ ρ_hat :=
    differentiable_estResidualScore hp hp' hpos hp_bdd
      (abs_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ)
      (abs_deriv_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ)
      hum_meas huσ_meas hCσ hCσ_lt
  have hρhat_meas : Measurable ρ_hat := hρhat_diff.continuous.measurable
  -- Eighth moment bound for `μ_e` via Lemma `lem:subgmoment`
  have he8_int : Integrable (fun t : ℝ ↦ t ^ 8) μ_e := by
    have hexp_half := hasSubgaussianMGF_integrable_exp_sq_div hsub_e hCε
      (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num)
    refine (hexp_half.const_mul ((4 : ℕ)! * (4 * C_ε ^ 2) ^ 4)).mono'
      (measurable_id.pow_const 8).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow := Real.pow_div_factorial_le_exp (t ^ 2 / (4 * C_ε ^ 2)) (by positivity) 4
    have hexp_eq : (1 / 2 : ℝ) * (id t) ^ 2 / (2 * C_ε ^ 2) = t ^ 2 / (4 * C_ε ^ 2) := by
      simp only [id_eq]; field_simp [hCε.ne']; ring
    rw [hexp_eq]
    rw [div_pow, div_le_iff₀ (by positivity)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (4 * C_ε ^ 2) ^ 4)
    have hcancel : (t ^ 2) ^ 4 / (4 * C_ε ^ 2) ^ 4 * (4 * C_ε ^ 2) ^ 4 = t ^ 8 := by
      rw [div_mul_cancel₀ _ (by positivity)]; ring
    linarith
  have he8_le : ∫ t : ℝ, t ^ 8 ∂μ_e ≤ (3 * C_ε) ^ 8 := by
    have hgam := hasSubgaussianMGF_integral_abs_rpow_le_mul_Gamma hsub_e hCε
      (show (0 : ℝ) < 8 by norm_num)
    have hlhs : ∫ t : ℝ, t ^ 8 ∂μ_e = ∫ t : ℝ, |id t| ^ (8 : ℝ) ∂μ_e :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; simp only [id_eq]
        rw [show (8 : ℝ) = ((2 * 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, sq_abs]
        ring)
    rw [hlhs]
    refine hgam.trans ?_
    rw [show (8 : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      show ((3 : ℕ) : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    have hnum : (8 : ℝ) * 2 ^ 4 * ((3 : ℕ)! : ℝ) ≤ 3 ^ 8 := by norm_num [Nat.factorial]
    calc (8 : ℝ) * 2 ^ 4 * C_ε ^ 8 * ((3 : ℕ)! : ℝ)
        = (8 * 2 ^ 4 * ((3 : ℕ)! : ℝ)) * C_ε ^ 8 := by ring
      _ ≤ 3 ^ 8 * C_ε ^ 8 := mul_le_mul_of_nonneg_right hnum (pow_nonneg hCε.le 8)
  -- Bounds on each of the four pieces
  have hAm_int : Integrable (fun z ↦ u_m z ^ 2) P_Z :=
    integrable_of_lintegral_ofReal_sq_ne_top hum_meas hAm_ne_top
  have hAσ_int : Integrable (fun z ↦ u_σ z ^ 2) P_Z :=
    integrable_of_lintegral_ofReal_sq_ne_top huσ_meas hAσ_ne_top
  have hAeps_int : Integrable (fun ez : ℝ × 𝒵 ↦
      (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod P_Z) := by
    have hT : Measurable (fun ez : ℝ × 𝒵 ↦ (ez.1 - u_m ez.2) / (1 + u_σ ez.2)) :=
      (measurable_fst.sub (hum_meas.comp measurable_snd)).div
        (measurable_const.add (huσ_meas.comp measurable_snd))
    have hm : Measurable (fun ez : ℝ × 𝒵 ↦
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) :=
      ((hρhat_meas.comp hT).sub (hρHat.comp hT)).pow_const 2
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hAeps_ne_top
  -- Piece 1: `∫ (u_σ(Z) * ρ_e(ε))^2 ≤ (2 * C_ρ) * A_σ`
  have hsub_ρ : HasSubgaussianMGF ρ_e ⟨2 * C_ρ, by positivity⟩ μ_e :=
    hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hCρ
  have hρ2_int : Integrable (fun e : ℝ ↦ ρ_e e ^ 2) μ_e := (hsub_ρ.memLp 2).integrable_sq
  have hρ2_le : ∫ e : ℝ, ρ_e e ^ 2 ∂μ_e ≤ 2 * C_ρ :=
    (hasSubgaussianMGF_integral_sq_le hsub_ρ).trans_eq rfl
  have hP1_int : Integrable (fun ez : ℝ × 𝒵 ↦ (u_σ ez.2 * ρ_e ez.1) ^ 2) (μ_e.prod P_Z) :=
    (hρ2_int.mul_prod hAσ_int).congr (.of_forall fun ez ↦ by dsimp only; ring)
  have hP1_le : ∫ ez : ℝ × 𝒵, (u_σ ez.2 * ρ_e ez.1) ^ 2 ∂(μ_e.prod P_Z) ≤
      2 * C_ρ * ∫ z, u_σ z ^ 2 ∂P_Z := by
    have heq : (fun ez : ℝ × 𝒵 ↦ (u_σ ez.2 * ρ_e ez.1) ^ 2) =
        fun ez ↦ ρ_e ez.1 ^ 2 * u_σ ez.2 ^ 2 := funext fun ez ↦ by ring
    rw [heq, integral_prod_mul (fun e ↦ ρ_e e ^ 2) (fun z ↦ u_σ z ^ 2)]
    exact mul_le_mul_of_nonneg_right hρ2_le (integral_nonneg fun _ ↦ sq_nonneg _)
  -- Piece 2: `∫ (ρ_e(ε) - ρ_hat(ε))^2 ≤ K_approx * (A_m + A_σ)`
  obtain ⟨hP2_int_1d, hP2_le_1d⟩ := estResidualScore_approx_sq_le (μZ := P_Z)
    hp hp' hpos hint hCρ hCε hsub_e hum_meas huσ_meas hCm hCσ hsmall
  have hP2_int : Integrable (fun ez : ℝ × 𝒵 ↦ (ρ_e ez.1 - ρ_hat ez.1) ^ 2) (μ_e.prod P_Z) :=
    hP2_int_1d.comp_fst P_Z
  have hP2_le : ∫ ez : ℝ × 𝒵, (ρ_e ez.1 - ρ_hat ez.1) ^ 2 ∂(μ_e.prod P_Z) ≤
      K_approx * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) := by
    rw [integral_fun_fst (fun e ↦ (ρ_e e - ρ_hat e) ^ 2), probReal_univ, one_smul]
    have hAm0 : 0 ≤ ∫ z, u_m z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hAσ0 : 0 ≤ ∫ z, u_σ z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hc1 : 0 ≤ 4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ) := by positivity
    have hc2 : 0 ≤ 4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 := by positivity
    have hpref : 0 ≤ 18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) := by
      positivity
    refine hP2_le_1d.trans ?_
    calc 18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) *
          ((4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ)) *
              (∫ z, u_σ z ^ 2 ∂P_Z) +
            4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂P_Z))
        ≤ 18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) *
            ((4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ)) *
                (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
              4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hAm0) hc1)
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hAσ0) hc2)) hpref
      _ = K_approx * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) := by
            dsimp [K_approx]; ring
  -- Piece 3: `∫ (ρ_hat(ε) - ρ_hat(\hatε))^2 ≤ K_shift * (A_m + A_σ)`
  obtain ⟨hP3_int, hP3_le_0⟩ := estResidualScore_shift_sq_le (μZ := P_Z)
    hp hp' hpos hint hCρ (by positivity : 0 ≤ 3 * C_ε) he8_int he8_le
    hum_meas huσ_meas hCm hCσ hCσ_lt
  have hP3_le : ∫ ez : ℝ × 𝒵,
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z) ≤
      K_shift * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) := by
    have hAm0 : 0 ≤ ∫ z, u_m z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hAσ0 : 0 ≤ ∫ z, u_σ z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hBD0 : 0 ≤ B_D := by dsimp [B_D]; positivity
    have hpref : 0 ≤ 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D := by
      dsimp [K_σ]; positivity
    refine hP3_le_0.trans ?_
    calc 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D *
          ((3 * C_ε) ^ 2 * (∫ z, u_σ z ^ 2 ∂P_Z) + ∫ z, u_m z ^ 2 ∂P_Z)
        ≤ 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D *
            ((3 * C_ε) ^ 2 * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
              (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hAm0) (by positivity))
              (le_add_of_nonneg_right hAσ0)) hpref
      _ = K_shift * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) := by
            dsimp [K_shift]; ring
  -- Combine all four pieces
  have hhat_arg (ez : ℝ × 𝒵) :
      (m_P ez.2 + σ_P ez.2 * ez.1 - mHat ez.2) / σHat ez.2 =
        (ez.1 - u_m ez.2) / (1 + u_σ ez.2) := by
    have hσP_pos : 0 < σ_P ez.2 := hcσ.trans_le (hσ_ge ez.2)
    have h1u : 1 + u_σ ez.2 = σHat ez.2 / σ_P ez.2 := by
      dsimp [u_σ, locScaleRelScaleErr]; field_simp [hσP_pos.ne']; ring
    dsimp [u_m, locScaleRelMeanErr]
    rw [h1u]
    field_simp [hσP_pos.ne', (hhatσ_pos ez.2).ne']
    ring
  have hinv_coeff (z : 𝒵) : (σ_P z)⁻¹ - (σHat z)⁻¹ = (σHat z)⁻¹ * u_σ z := by
    have hσP_pos : 0 < σ_P z := hcσ.trans_le (hσ_ge z)
    dsimp [u_σ, locScaleRelScaleErr]
    field_simp [hσP_pos.ne', (hhatσ_pos z).ne']
  have hpt_le (ez : ℝ × 𝒵) :
      ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2 ≤
      4 * max M 0 ^ 2 *
        ((u_σ ez.2 * ρ_e ez.1) ^ 2 + (ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
          (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 +
          (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
            ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) := by
    rw [locScaleScoreEst_apply, hhat_arg]
    have hsplit : (σ_P ez.2)⁻¹ * ρ_e ez.1 -
        (σHat ez.2)⁻¹ * ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) =
        (σHat ez.2)⁻¹ * (u_σ ez.2 * ρ_e ez.1 + (ρ_e ez.1 - ρ_hat ez.1) +
          (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) +
          (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
            ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)))) := by
      have hc := hinv_coeff ez.2
      calc (σ_P ez.2)⁻¹ * ρ_e ez.1 -
            (σHat ez.2)⁻¹ * ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))
          = ((σ_P ez.2)⁻¹ - (σHat ez.2)⁻¹) * ρ_e ez.1 +
              (σHat ez.2)⁻¹ * (ρ_e ez.1 - ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) := by
              ring
        _ = (σHat ez.2)⁻¹ * (u_σ ez.2 * ρ_e ez.1) +
              (σHat ez.2)⁻¹ * (ρ_e ez.1 - ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) := by
              rw [hc]; ring
        _ = _ := by ring
    rw [hsplit, mul_pow]
    have hinv_sq : (σHat ez.2)⁻¹ ^ 2 ≤ max M 0 ^ 2 := by
      have h1 : (σHat ez.2)⁻¹ ≤ max M 0 := (hσ_inv ez.2).trans (le_max_left M 0)
      exact pow_le_pow_left₀ (inv_pos.mpr (hhatσ_pos ez.2)).le h1 2
    have h4 := locScale_sq_add_three_le (u_σ ez.2 * ρ_e ez.1) (ρ_e ez.1 - ρ_hat ez.1)
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)))
      (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)))
    calc (σHat ez.2)⁻¹ ^ 2 * _ ^ 2
        ≤ max M 0 ^ 2 * (4 * _) := mul_le_mul hinv_sq h4 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum_int : Integrable (fun ez : ℝ × 𝒵 ↦ 4 * max M 0 ^ 2 *
      ((u_σ ez.2 * ρ_e ez.1) ^ 2 + (ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 +
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)) (μ_e.prod P_Z) :=
    (((hP1_int.add hP2_int).add hP3_int).add hAeps_int).const_mul _
  have hlhs_meas : Measurable (fun ez : ℝ × 𝒵 ↦
      ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2) := by
    simp_rw [locScaleScoreEst_apply]
    exact ((((hσP.inv.comp measurable_snd).mul (hρ_meas.comp measurable_fst)).sub
      ((hσHat.inv.comp measurable_snd).mul (hρHat.comp
        ((((hmP.comp measurable_snd).add ((hσP.comp measurable_snd).mul measurable_fst)).sub
          (hmHat.comp measurable_snd)).div (hσHat.comp measurable_snd)))))).pow_const 2
  have hlhs_int : Integrable (fun ez : ℝ × 𝒵 ↦
      ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2)
      (μ_e.prod P_Z) :=
    hsum_int.mono' hlhs_meas.aestronglyMeasurable (.of_forall fun ez ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le ez)
  have hlhs_le : ∫ ez : ℝ × 𝒵, ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2 ∂(μ_e.prod P_Z) ≤
      4 * max M 0 ^ 2 * max (2 * C_ρ + K_approx + K_shift) 1 *
        (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z +
          ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
            ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
    have hAm0 : 0 ≤ ∫ z, u_m z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hAσ0 : 0 ≤ ∫ z, u_σ z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hAeps0 : 0 ≤ ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hK_nn : 0 ≤ 2 * C_ρ + K_approx + K_shift := by
      dsimp [K_approx, K_shift, B_D, K_σ]; positivity
    have h12_int : Integrable (fun ez : ℝ × 𝒵 ↦
        (u_σ ez.2 * ρ_e ez.1) ^ 2 + (ρ_e ez.1 - ρ_hat ez.1) ^ 2) (μ_e.prod P_Z) :=
      hP1_int.add hP2_int
    have h123_int : Integrable (fun ez : ℝ × 𝒵 ↦
        (u_σ ez.2 * ρ_e ez.1) ^ 2 + (ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
          (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod P_Z) :=
      h12_int.add hP3_int
    calc ∫ ez : ℝ × 𝒵, ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
            locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2
            ∂(μ_e.prod P_Z)
        ≤ ∫ ez : ℝ × 𝒵, 4 * max M 0 ^ 2 *
            ((u_σ ez.2 * ρ_e ez.1) ^ 2 + (ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
              (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 +
              (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
                ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) ∂(μ_e.prod P_Z) :=
          integral_mono hlhs_int hsum_int hpt_le
      _ = 4 * max M 0 ^ 2 *
            (∫ ez : ℝ × 𝒵, (u_σ ez.2 * ρ_e ez.1) ^ 2 ∂(μ_e.prod P_Z) +
              ∫ ez : ℝ × 𝒵, (ρ_e ez.1 - ρ_hat ez.1) ^ 2 ∂(μ_e.prod P_Z) +
              ∫ ez : ℝ × 𝒵, (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2
                ∂(μ_e.prod P_Z) +
              ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
                ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
          rw [integral_const_mul, integral_add h123_int hAeps_int,
            integral_add h12_int hP3_int, integral_add hP1_int hP2_int]
      _ ≤ 4 * max M 0 ^ 2 *
            (2 * C_ρ * ∫ z, u_σ z ^ 2 ∂P_Z +
              K_approx * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
              K_shift * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
              ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
                ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
          gcongr
      _ ≤ 4 * max M 0 ^ 2 *
            (max (2 * C_ρ + K_approx + K_shift) 1 *
              (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
              max (2 * C_ρ + K_approx + K_shift) 1 *
                ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
                  ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · calc 2 * C_ρ * ∫ z, u_σ z ^ 2 ∂P_Z +
                  K_approx * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
                  K_shift * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z)
                ≤ 2 * C_ρ * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
                    K_approx * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) +
                    K_shift * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) := by
                  gcongr; exact le_add_of_nonneg_left hAm0
              _ = (2 * C_ρ + K_approx + K_shift) * (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) := by
                  ring
              _ ≤ max (2 * C_ρ + K_approx + K_shift) 1 *
                    (∫ z, u_m z ^ 2 ∂P_Z + ∫ z, u_σ z ^ 2 ∂P_Z) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ 1) (add_nonneg hAm0 hAσ0)
          · exact le_mul_of_one_le_left hAeps0 (le_max_right _ 1)
      _ = _ := by ring
  have hArho_eq : locScaleCondErrorA_rho μ_e P_Z ρ_e m_P σ_P mHat σHat ρHatEps =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, ((σ_P ez.2)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat σHat ρHatEps (m_P ez.2 + σ_P ez.2 * ez.1) ez.2) ^ 2
        ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_rho_def]
    exact (ofReal_integral_eq_lintegral_ofReal hlhs_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hAm_eq : locScaleCondErrorA_m P_Z m_P σ_P mHat =
      ENNReal.ofReal (∫ z, u_m z ^ 2 ∂P_Z) := by
    rw [locScaleCondErrorA_m_def]
    exact (ofReal_integral_eq_lintegral_ofReal hAm_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hAσ_eq : locScaleCondErrorA_sigma P_Z σ_P σHat =
      ENNReal.ofReal (∫ z, u_σ z ^ 2 ∂P_Z) := by
    rw [locScaleCondErrorA_sigma_def]
    exact (ofReal_integral_eq_lintegral_ofReal hAσ_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hAeps_eq : locScaleCondErrorA_epsHat μ_e P_Z p_e m_P σ_P mHat σHat ρHatEps =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_epsHat_def]
    exact (ofReal_integral_eq_lintegral_ofReal hAeps_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [hArho_eq, hAm_eq, hAσ_eq, hAeps_eq,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlhs_le

private lemma lintegral_locScale_locOnly_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z] {p_e : ℝ → ℝ}
    {m_P mHat : 𝒵 → ℝ} {ρHatEps : ℝ → ℝ} {C_m C_ρ : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hmP : Measurable m_P) (hmHat : Measurable mHat) (hρHat : Measurable ρHatEps)
    (hCm : ∀ z, |locScaleRelMeanErr m_P (fun _ ↦ 1) mHat z| ≤ C_m)
    (hAm_ne_top : locScaleCondErrorA_m P_Z m_P (fun _ ↦ 1) mHat ≠ ⊤)
    (hAeps_ne_top : locScaleCondErrorA_epsHat
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x)))
      P_Z p_e m_P (fun _ ↦ 1) mHat (fun _ ↦ 1) ρHatEps ≠ ⊤) :
    let K_approx : ℝ := 8 * C_ρ ^ 2 * Real.exp (18 * C_ρ * C_m ^ 2)
    let K_shift : ℝ := 147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    locScaleCondErrorA_rho μ_e P_Z (univariateScore p_e) m_P (fun _ ↦ 1) mHat (fun _ ↦ 1) ρHatEps ≤
      ENNReal.ofReal (3 * max (K_approx + K_shift) 1) *
        (locScaleCondErrorA_m P_Z m_P (fun _ ↦ 1) mHat +
          locScaleCondErrorA_epsHat μ_e P_Z p_e m_P (fun _ ↦ 1) mHat (fun _ ↦ 1) ρHatEps) := by
  intro K_approx K_shift μ_e
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_lss hpos hint
  set ρ_e := univariateScore p_e
  set u_m := locScaleRelMeanErr m_P (fun _ ↦ 1) mHat
  set u_σ : 𝒵 → ℝ := locScaleRelScaleErr (fun _ ↦ 1) (fun _ ↦ 1)
  have huσ0 : u_σ = fun _ ↦ 0 := funext fun z ↦ by simp [u_σ]
  set ρ_hat := estResidualScore P_Z p_e u_m u_σ
  have hum_meas : Measurable u_m := (hmHat.sub hmP).div measurable_const
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hρ_meas : Measurable ρ_e := hρ_cont.measurable
  have hp_bdd : ∀ x, |p_e x| ≤ 2 * Real.sqrt (2 * C_ρ) := fun x ↦ by
    rw [abs_of_pos (hpos x)]
    exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ x
  have hρhat_diff : Differentiable ℝ ρ_hat := by
    rw [show ρ_hat = estResidualScore P_Z p_e u_m (fun _ ↦ 0) by simp [ρ_hat, huσ0]]
    exact differentiable_estResidualScore hp hp' hpos hp_bdd
      (abs_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ)
      (abs_deriv_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ)
      hum_meas measurable_const (fun _ ↦ by simp) zero_lt_one
  have hρhat_meas : Measurable ρ_hat := hρhat_diff.continuous.measurable
  have hAm_int : Integrable (fun z ↦ u_m z ^ 2) P_Z :=
    integrable_of_lintegral_ofReal_sq_ne_top hum_meas hAm_ne_top
  have hAeps_int : Integrable (fun ez : ℝ × 𝒵 ↦
      (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod P_Z) := by
    have hT : Measurable (fun ez : ℝ × 𝒵 ↦ (ez.1 - u_m ez.2) / (1 + u_σ ez.2)) := by
      simp only [huσ0, add_zero, div_one]
      exact measurable_fst.sub (hum_meas.comp measurable_snd)
    have hm : Measurable (fun ez : ℝ × 𝒵 ↦
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) :=
      ((hρhat_meas.comp hT).sub (hρHat.comp hT)).pow_const 2
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hAeps_ne_top
  obtain ⟨hP1_int_1d, hP1_le_1d⟩ := estResidualScore_approx_sq_le_locationOnly (μZ := P_Z)
    hp hp' hpos hint hCρ hum_meas hCm
  obtain ⟨hP2_int_0, hP2_le_0⟩ := estResidualScore_shift_sq_le_locationOnly (μZ := P_Z)
    hp hp' hpos hint hCρ hum_meas hCm
  have hP1_int : Integrable (fun ez : ℝ × 𝒵 ↦ (ρ_e ez.1 - ρ_hat ez.1) ^ 2) (μ_e.prod P_Z) := by
    rw [show ρ_hat = estResidualScore P_Z p_e u_m (fun _ ↦ 0) by simp [ρ_hat, huσ0]]
    exact hP1_int_1d.comp_fst P_Z
  have hP1_le : ∫ ez : ℝ × 𝒵, (ρ_e ez.1 - ρ_hat ez.1) ^ 2 ∂(μ_e.prod P_Z) ≤
      K_approx * ∫ z, u_m z ^ 2 ∂P_Z := by
    have heq : ∫ ez : ℝ × 𝒵, (ρ_e ez.1 - ρ_hat ez.1) ^ 2 ∂(μ_e.prod P_Z) =
        ∫ e, (ρ_e e - estResidualScore P_Z p_e u_m (fun _ ↦ 0) e) ^ 2 ∂μ_e := by
      rw [show ρ_hat = estResidualScore P_Z p_e u_m (fun _ ↦ 0) by simp [ρ_hat, huσ0],
        integral_fun_fst (fun e ↦ (ρ_e e - estResidualScore P_Z p_e u_m (fun _ ↦ 0) e) ^ 2),
        probReal_univ, one_smul]
    rw [heq]
    exact hP1_le_1d
  have hP2_int : Integrable (fun ez : ℝ × 𝒵 ↦
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod P_Z) := by
    simpa only [ρ_hat, huσ0, add_zero, div_one] using hP2_int_0
  have hP2_le : ∫ ez : ℝ × 𝒵,
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z) ≤
      K_shift * ∫ z, u_m z ^ 2 ∂P_Z := by
    simpa only [ρ_hat, huσ0, add_zero, div_one] using hP2_le_0
  have hpt_le (ez : ℝ × 𝒵) :
      ((1 : ℝ)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat (fun _ ↦ 1) ρHatEps (m_P ez.2 + 1 * ez.1) ez.2) ^ 2 ≤
      3 * ((ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 +
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) := by
    have harg : (m_P ez.2 + 1 * ez.1 - mHat ez.2) / 1 = (ez.1 - u_m ez.2) / (1 + u_σ ez.2) := by
      simp [u_m, u_σ]; ring
    rw [locScaleScoreEst_apply, inv_one, one_mul, one_mul, harg]
    have hsplit : ρ_e ez.1 - ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) =
        (ρ_e ez.1 - ρ_hat ez.1) +
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) +
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) := by ring
    rw [hsplit]
    exact locScale_sq_add_two_le _ _ _
  have hsum_int : Integrable (fun ez : ℝ × 𝒵 ↦ 3 *
      ((ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 +
        (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
          ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2)) (μ_e.prod P_Z) :=
    ((hP1_int.add hP2_int).add hAeps_int).const_mul 3
  have hlhs_meas : Measurable (fun ez : ℝ × 𝒵 ↦
      ((1 : ℝ)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat (fun _ ↦ 1) ρHatEps (m_P ez.2 + 1 * ez.1) ez.2) ^ 2) := by
    simp only [locScaleScoreEst_apply, inv_one, one_mul, div_one]
    exact ((hρ_meas.comp measurable_fst).sub
      (hρHat.comp (((hmP.comp measurable_snd).add measurable_fst).sub
        (hmHat.comp measurable_snd)))).pow_const 2
  have hlhs_int : Integrable (fun ez : ℝ × 𝒵 ↦
      ((1 : ℝ)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat (fun _ ↦ 1) ρHatEps (m_P ez.2 + 1 * ez.1) ez.2) ^ 2)
      (μ_e.prod P_Z) :=
    hsum_int.mono' hlhs_meas.aestronglyMeasurable (.of_forall fun ez ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le ez)
  have hlhs_le : ∫ ez : ℝ × 𝒵, ((1 : ℝ)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat (fun _ ↦ 1) ρHatEps (m_P ez.2 + 1 * ez.1) ez.2) ^ 2
        ∂(μ_e.prod P_Z) ≤
      3 * max (K_approx + K_shift) 1 *
        (∫ z, u_m z ^ 2 ∂P_Z +
          ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
            ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
    have hAm0 : 0 ≤ ∫ z, u_m z ^ 2 ∂P_Z := integral_nonneg fun _ ↦ sq_nonneg _
    have hAeps0 : 0 ≤ ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hK_nn : 0 ≤ K_approx + K_shift := by dsimp [K_approx, K_shift]; positivity
    have h12_int : Integrable (fun ez : ℝ × 𝒵 ↦
        (ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
          (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod P_Z) :=
      hP1_int.add hP2_int
    calc ∫ ez : ℝ × 𝒵, ((1 : ℝ)⁻¹ * ρ_e ez.1 -
            locScaleScoreEst mHat (fun _ ↦ 1) ρHatEps (m_P ez.2 + 1 * ez.1) ez.2) ^ 2
            ∂(μ_e.prod P_Z)
        ≤ ∫ ez : ℝ × 𝒵, 3 * ((ρ_e ez.1 - ρ_hat ez.1) ^ 2 +
            (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 +
            (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
              ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) ∂(μ_e.prod P_Z) :=
          integral_mono hlhs_int hsum_int hpt_le
      _ = 3 * (∫ ez : ℝ × 𝒵, (ρ_e ez.1 - ρ_hat ez.1) ^ 2 ∂(μ_e.prod P_Z) +
            ∫ ez : ℝ × 𝒵, (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2
              ∂(μ_e.prod P_Z) +
            ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
              ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
          rw [integral_const_mul, integral_add h12_int hAeps_int, integral_add hP1_int hP2_int]
      _ ≤ 3 * (K_approx * ∫ z, u_m z ^ 2 ∂P_Z + K_shift * ∫ z, u_m z ^ 2 ∂P_Z +
            ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
              ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
          gcongr
      _ ≤ 3 * (max (K_approx + K_shift) 1 * ∫ z, u_m z ^ 2 ∂P_Z +
            max (K_approx + K_shift) 1 *
              ∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
                ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · have h1 := le_max_left (K_approx + K_shift) 1
            nlinarith
          · exact le_mul_of_one_le_left hAeps0 (le_max_right _ 1)
      _ = _ := by ring
  have hArho_eq : locScaleCondErrorA_rho μ_e P_Z ρ_e m_P (fun _ ↦ 1) mHat (fun _ ↦ 1) ρHatEps =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, ((1 : ℝ)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst mHat (fun _ ↦ 1) ρHatEps (m_P ez.2 + 1 * ez.1) ez.2) ^ 2
        ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_rho_def]
    exact (ofReal_integral_eq_lintegral_ofReal hlhs_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hAm_eq : locScaleCondErrorA_m P_Z m_P (fun _ ↦ 1) mHat =
      ENNReal.ofReal (∫ z, u_m z ^ 2 ∂P_Z) := by
    rw [locScaleCondErrorA_m_def]
    exact (ofReal_integral_eq_lintegral_ofReal hAm_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hAeps_eq : locScaleCondErrorA_epsHat μ_e P_Z p_e m_P (fun _ ↦ 1) mHat (fun _ ↦ 1) ρHatEps =
      ENNReal.ofReal (∫ ez : ℝ × 𝒵, (ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2)) -
        ρHatEps ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod P_Z)) := by
    rw [locScaleCondErrorA_epsHat_def]
    exact (ofReal_integral_eq_lintegral_ofReal hAeps_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [hArho_eq, hAm_eq, hAeps_eq,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlhs_le

end Helpers

/-! ### 3. Section 4.2 & Section 4.3 Main Theorems (Theorems 6–8) -/

section MainTheorems

/-- **Theorem 6 (`\label{thm:knownscoreestimation}`, Known-Family Location–Scale Score Rate)**:
in a location–scale family `X = m_P(Z) + σ_P(Z) ε` with known residual law `μ_e` having `C²`
positive density `p_e`, `C_ρ`-Lipschitz score `ρ_e` with finite second moment, finite residual
second moment, `σ_P(z) ≥ c_σ > 0`, finite conditional nuisance MSEs, and
`sup_z (σ_P(z) / \hatσ^{(n)}(z)) = O_𝒫(1)`, `sup_z |u_m^{(n)}(z)| = O_𝒫(1)`, the plug-in score
estimator `locScaleScoreEst mHat σHat ρ_e` satisfies
`A_ρ^{(n)} = O_𝒫(A_m^{(n)} + A_σ^{(n)})`. -/
theorem known_family_score_rate {κ Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, IsProbabilityMeasure (P_Z p)]
    {p_e : ℝ → ℝ} (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    {C_ρ c_σ : ℝ} (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hρ_sq : Integrable (fun e : ℝ ↦ univariateScore p_e e ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))))
    (hε_sq : Integrable (fun e : ℝ ↦ e ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))))
    {m_P σ_P : κ → 𝒵 → ℝ} {mHat σHat : κ → ℕ → Ω → 𝒵 → ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : ∀ p z, c_σ ≤ σ_P p z)
    (hmP : ∀ p, Measurable (m_P p)) (hσP : ∀ p, Measurable (σ_P p))
    (hmHat : ∀ p n ω, Measurable (mHat p n ω)) (hσHat : ∀ p n ω, Measurable (σHat p n ω))
    (hhatσ_pos : ∀ p n ω z, 0 < σHat p n ω z)
    (hAm_fin : ∀ p n ω, locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω) ≠ ⊤)
    (hAσ_fin : ∀ p n ω, locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω) ≠ ⊤)
    (hσ_ratio_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : 𝒵, ENNReal.ofReal (σ_P p z / σHat p n ω z)))
    (hum_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|)) :
    let μ_e : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let ρ_e : ℝ → ℝ := univariateScore p_e
    let A_ρ : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_rho μ_e (P_Z p) ρ_e (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) ρ_e
    let A_m : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω)
    let A_σ : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω)
    IsBigORateUniformENNReal P A_ρ (fun p n ω ↦ A_m p n ω + A_σ p n ω) := by
  intro μ_e ρ_e A_ρ A_m A_σ
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_lss hpos hint
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y| :=
    abs_univariateScore_sub_le hp hp' hpos hCρ
  set E₂ : ℝ := ∫ e : ℝ, e ^ 2 ∂μ_e
  set R₂ : ℝ := ∫ e : ℝ, ρ_e e ^ 2 ∂μ_e
  refine bigORateUniformENNReal_of_good_event
    (fun p n ω ↦ ENNReal.add_ne_top.mpr ⟨hAm_fin p n ω, hAσ_fin p n ω⟩)
    (fun p n ω hV0 ↦ ?_) (fun ε hε ↦ ?_)
  · obtain ⟨hAm0, hAσ0⟩ := add_eq_zero.mp hV0
    have hum_ae : locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) =ᵐ[P_Z p] 0 :=
      ae_zero_of_lintegral_sq_eq_zero (((hmHat p n ω).sub (hmP p)).div (hσP p)) hAm0
    have huσ_ae : locScaleRelScaleErr (σ_P p) (σHat p n ω) =ᵐ[P_Z p] 0 :=
      ae_zero_of_lintegral_sq_eq_zero (((hσHat p n ω).sub (hσP p)).div (hσP p)) hAσ0
    have hm_ae : ∀ᵐ z ∂(P_Z p), mHat p n ω z = m_P p z := by
      filter_upwards [hum_ae] with z hz
      have hσ_pos : 0 < σ_P p z := hcσ.trans_le (hσ_ge p z)
      have h0 : (mHat p n ω z - m_P p z) / σ_P p z = 0 := hz
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right hσ_pos.ne')
    have hσ_ae : ∀ᵐ z ∂(P_Z p), σHat p n ω z = σ_P p z := by
      filter_upwards [huσ_ae] with z hz
      have hσ_pos : 0 < σ_P p z := hcσ.trans_le (hσ_ge p z)
      have h0 : (σHat p n ω z - σ_P p z) / σ_P p z = 0 := hz
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right hσ_pos.ne')
    have h_ae_z_prod : ∀ᵐ ez : ℝ × 𝒵 ∂(μ_e.prod (P_Z p)),
        mHat p n ω ez.2 = m_P p ez.2 ∧ σHat p n ω ez.2 = σ_P p ez.2 :=
      Measure.quasiMeasurePreserving_snd.ae (hm_ae.and hσ_ae)
    have hρ_meas : Measurable ρ_e := (continuous_univariateScore hp hp' hpos).measurable
    rw [show A_ρ p n ω = ∫⁻ ez : ℝ × 𝒵, ENNReal.ofReal (((σ_P p ez.2)⁻¹ * ρ_e ez.1 -
        locScaleScoreEst (mHat p n ω) (σHat p n ω) ρ_e (m_P p ez.2 + σ_P p ez.2 * ez.1) ez.2) ^ 2)
        ∂(μ_e.prod (P_Z p)) from rfl, lintegral_eq_zero_iff']
    · filter_upwards [h_ae_z_prod] with ez ⟨hmz, hσz⟩
      have hσ_pos : 0 < σ_P p ez.2 := hcσ.trans_le (hσ_ge p ez.2)
      have harg : (m_P p ez.2 + σ_P p ez.2 * ez.1 - mHat p n ω ez.2) / σ_P p ez.2 = ez.1 := by
        rw [hmz]; field_simp [hσ_pos.ne']; ring
      simp [locScaleScoreEst_apply, hσz, harg]
    · exact (ENNReal.measurable_ofReal.comp
        ((((((hσP p).inv.comp measurable_snd).mul (hρ_meas.comp measurable_fst)).sub
          (((hσHat p n ω).inv.comp measurable_snd).mul (hρ_meas.comp
            (((((hmP p).comp measurable_snd).add
              ((hσP p).comp measurable_snd |>.mul measurable_fst)).sub
              ((hmHat p n ω).comp measurable_snd)).div
              ((hσHat p n ω).comp measurable_snd)))))).pow_const 2)
        ).aemeasurable
  · obtain ⟨M₁, hM₁, N₁, hN₁⟩ := (isBigOUniformENNReal_iff P _).mp hσ_ratio_O (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂, N₂, hN₂⟩ := (isBigOUniformENNReal_iff P _).mp hum_O (ε / 2) (half_pos hε)
    let M : ℝ := max M₁ M₂
    have hM_pos : 0 < M := lt_of_lt_of_le hM₁ (le_max_left _ _)
    let K : ℝ := 2 * (C_ρ / c_σ) ^ 2 + (M / c_σ) ^ 2 *
      (8 * R₂ + (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (E₂ + M ^ 2)) + 1
    have hE2 : 0 ≤ E₂ := integral_nonneg fun _ ↦ sq_nonneg _
    have hR2 : 0 ≤ R₂ := integral_nonneg fun _ ↦ sq_nonneg _
    have hK_pos : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hK_pos, max N₁ N₂, fun n hn p ↦ ?_⟩
    have hsub : {ω | ENNReal.ofReal K * (A_m p n ω + A_σ p n ω) < A_ρ p n ω} ⊆
        {ω | ENNReal.ofReal M₁ < ⨆ z : 𝒵, ENNReal.ofReal (σ_P p z / σHat p n ω z)} ∪
        {ω | ENNReal.ofReal M₂ <
          ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hσ_ratio (z : 𝒵) : σ_P p z / σHat p n ω z ≤ M := by
        have h1 := (le_iSup (fun z : 𝒵 ↦ ENNReal.ofReal (σ_P p z / σHat p n ω z)) z).trans hnot.1
        have h2 := (ENNReal.ofReal_le_ofReal_iff hM₁.le).mp h1
        exact h2.trans (le_max_left _ _)
      have hum_bdd (z : 𝒵) : |(mHat p n ω z - m_P p z) / σ_P p z| ≤ M := by
        have h1 := (le_iSup (fun z : 𝒵 ↦
          ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|) z).trans hnot.2
        have h2 := (ENNReal.ofReal_le_ofReal_iff hM₂.le).mp h1
        exact h2.trans (le_max_right _ _)
      have hle := lintegral_locScale_known_le (P_Z := P_Z p) (μ_e := μ_e)
        hcσ (hσ_ge p) (hhatσ_pos p n ω) hσ_ratio hum_bdd hρ_lip (hmP p) (hσP p)
        (hmHat p n ω) (hσHat p n ω) hε_sq le_rfl hρ_sq le_rfl (hAm_fin p n ω) (hAσ_fin p n ω)
      have hK_le : A_ρ p n ω ≤ ENNReal.ofReal K * (A_m p n ω + A_σ p n ω) := by
        refine hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        dsimp only [K]; linarith
      exact not_lt_of_ge hK_le hω
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by
      linarith [hN₁ n (le_trans (le_max_left _ _) hn) p,
        hN₂ n (le_trans (le_max_right _ _) hn) p])

/-- **Theorem 7 (`\label{thm:subgscoreestimation}`, Sub-Gaussian Location–Scale Score Rate)**:
in a location–scale family `X = m_P(Z) + σ_P(Z) ε_P` with `C_ε`-sub-Gaussian residual law `μ_{e,P}`
(varying with `P`), `C²` positive density `p_{e,P}`, uniformly `C_ρ`-Lipschitz score `ρ_{e,P}`
(`C_ρ > 0`), `σ_P(z) ≥ c_σ > 0`, finite conditional MSEs,
`sup_z (σ_P(z) / \hatσ^{(n)}(z)) = O_𝒫(1)`, `sup_z |u_m^{(n)}(z)| = O_𝒫(1)`, and high-probability
scale error control `lim_{n → ∞} sup_p P_p(∃ z, |u_σ^{(n)}(z)| > (18 √C_ρ C_ε)⁻¹) = 0`, any
estimated residual score estimator `ρHatEps` satisfies
`A_ρ^{(n)} = O_𝒫(A_m^{(n)} + A_σ^{(n)} + A_{\hatε}^{(n)})`. -/
theorem subgaussian_locScale_score_rate {κ Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, IsProbabilityMeasure (P_Z p)]
    {p_e : κ → ℝ → ℝ} (hp : ∀ p, Differentiable ℝ (p_e p))
    (hp' : ∀ p, Differentiable ℝ (deriv (p_e p)))
    (hpos : ∀ p x, 0 < p_e p x) (hint : ∀ p, ∫ x, p_e p x = 1)
    {C_ρ C_ε c_σ : ℝ} (hCρ_pos : 0 < C_ρ)
    (hCρ : ∀ p x, |deriv (univariateScore (p_e p)) x| ≤ C_ρ)
    (hCε : 0 < C_ε)
    (hsub_e : ∀ p, HasSubgaussianMGF (id : ℝ → ℝ) ⟨C_ε ^ 2, sq_nonneg C_ε⟩
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e p x))))
    {m_P σ_P : κ → 𝒵 → ℝ} {mHat σHat : κ → ℕ → Ω → 𝒵 → ℝ}
    {ρHatEps : κ → ℕ → Ω → ℝ → ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : ∀ p z, c_σ ≤ σ_P p z)
    (hmP : ∀ p, Measurable (m_P p)) (hσP : ∀ p, Measurable (σ_P p))
    (hmHat : ∀ p n ω, Measurable (mHat p n ω)) (hσHat : ∀ p n ω, Measurable (σHat p n ω))
    (hρHat : ∀ p n ω, Measurable (ρHatEps p n ω))
    (hhatσ_pos : ∀ p n ω z, 0 < σHat p n ω z)
    (hAm_fin : ∀ p n ω, locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω) ≠ ⊤)
    (hAσ_fin : ∀ p n ω, locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω) ≠ ⊤)
    (hAeps_fin : ∀ p n ω, locScaleCondErrorA_epsHat
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e p x)))
      (P_Z p) (p_e p) (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) (ρHatEps p n ω) ≠ ⊤)
    (hσ_ratio_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : 𝒵, ENNReal.ofReal (σ_P p z / σHat p n ω z)))
    (hum_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|))
    (huσ_small : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
      (P p).real {ω | ENNReal.ofReal (18 * Real.sqrt C_ρ * C_ε)⁻¹ <
        ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|} < δ) :
    let μ_e : κ → Measure ℝ := fun p ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (p_e p x))
    let A_ρ : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_rho (μ_e p) (P_Z p) (univariateScore (p_e p))
        (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) (ρHatEps p n ω)
    let A_m : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_m (P_Z p) (m_P p) (σ_P p) (mHat p n ω)
    let A_σ : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_sigma (P_Z p) (σ_P p) (σHat p n ω)
    let A_eps : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_epsHat (μ_e p) (P_Z p) (p_e p)
        (m_P p) (σ_P p) (mHat p n ω) (σHat p n ω) (ρHatEps p n ω)
    IsBigORateUniformENNReal P A_ρ (fun p n ω ↦ A_m p n ω + A_σ p n ω + A_eps p n ω) := by
  intro μ_e A_ρ A_m A_σ A_eps
  set C_σ : ℝ := (18 * Real.sqrt C_ρ * C_ε)⁻¹
  refine bigORateUniformENNReal_of_good_event
    (fun p n ω ↦ ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hAm_fin p n ω, hAσ_fin p n ω⟩, hAeps_fin p n ω⟩)
    (fun p n ω hV0 ↦ ?_) (fun ε hε ↦ ?_)
  · have _ : IsProbabilityMeasure (μ_e p) := isProbabilityMeasure_withDensity_lss (hpos p) (hint p)
    obtain ⟨hAmσ0, hAeps0⟩ := add_eq_zero.mp hV0
    obtain ⟨hAm0, hAσ0⟩ := add_eq_zero.mp hAmσ0
    exact locScaleCondErrorA_rho_eq_zero_of_errors_zero (hp p).continuous (hpos p) (hint p)
      (hmP p) (hσP p) (hmHat p n ω) (hσHat p n ω) (hρHat p n ω)
      (fun z ↦ hcσ.trans_le (hσ_ge p z)) hAm0 hAσ0 hAeps0
  · obtain ⟨M₁, hM₁, N₁, hN₁⟩ :=
      (isBigOUniformENNReal_iff P _).mp hσ_ratio_O (ε / 3) (by positivity)
    obtain ⟨C_m, hCm_pos, N₂, hN₂⟩ :=
      (isBigOUniformENNReal_iff P _).mp hum_O (ε / 3) (by positivity)
    obtain ⟨N₃, hN₃⟩ := huσ_small (ε / 3) (by positivity)
    let M : ℝ := M₁ / c_σ
    let K_approx : ℝ := 18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) *
      ((4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ)) +
        4 * C_ρ ^ 2 * (1 + C_σ) ^ 2)
    let K_σ : ℝ := 1 / (1 - C_σ)
    let B_D : ℝ := 8 * (397 * C_ρ ^ 2 + 576 * C_ρ ^ 4 * K_σ ^ 4 * C_σ ^ 4 * (3 * C_ε) ^ 4 +
      576 * C_ρ ^ 4 * K_σ ^ 4 * C_m ^ 4)
    let K_shift : ℝ := 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D * ((3 * C_ε) ^ 2 + 1)
    let K : ℝ := 4 * max M 0 ^ 2 * max (2 * C_ρ + K_approx + K_shift) 1 + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hK_pos, max N₁ (max N₂ N₃), fun n hn p ↦ ?_⟩
    have _ : IsProbabilityMeasure (μ_e p) := isProbabilityMeasure_withDensity_lss (hpos p) (hint p)
    have hcr : 1 ≤ Real.sqrt C_ρ * C_ε :=
      one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore (hp p) (hp' p) (hpos p) (hint p)
        (hCρ p) ⟨aemeasurable_id, by simp⟩ (hsub_e p) hCε.le
    have hCσ_nn : 0 ≤ C_σ := by dsimp [C_σ]; positivity
    have hCσ_le : C_σ ≤ 1 / 18 := by
      have h1 : C_σ * 1 ≤ C_σ * (Real.sqrt C_ρ * C_ε) := mul_le_mul_of_nonneg_left hcr hCσ_nn
      linarith [show C_σ * (Real.sqrt C_ρ * C_ε) = 1 / 18 by
        dsimp [C_σ]; field_simp [(Real.sqrt_pos.mpr hCρ_pos).ne', hCε.ne']]
    have hsub : {ω | ENNReal.ofReal K * (A_m p n ω + A_σ p n ω + A_eps p n ω) < A_ρ p n ω} ⊆
        {ω | ENNReal.ofReal M₁ < ⨆ z : 𝒵, ENNReal.ofReal (σ_P p z / σHat p n ω z)} ∪
        ({ω | ENNReal.ofReal C_m <
            ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|} ∪
          {ω | ENNReal.ofReal C_σ <
            ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      have hσ_inv (z : 𝒵) : (σHat p n ω z)⁻¹ ≤ M := by
        have h1' := (le_iSup (fun z : 𝒵 ↦ ENNReal.ofReal (σ_P p z / σHat p n ω z)) z).trans h1
        have h1'' := (ENNReal.ofReal_le_ofReal_iff hM₁.le).mp h1'
        have hσ_pos : 0 < σ_P p z := hcσ.trans_le (hσ_ge p z)
        calc (σHat p n ω z)⁻¹ = (σ_P p z / σHat p n ω z) / σ_P p z := by
              field_simp [hσ_pos.ne', (hhatσ_pos p n ω z).ne']
          _ ≤ M₁ / c_σ := div_le_div₀ hM₁.le h1'' hcσ (hσ_ge p z)
      have hCm_z (z : 𝒵) : |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z| ≤ C_m := by
        have h2' := (le_iSup (fun z : 𝒵 ↦
          ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|) z).trans h2
        exact (ENNReal.ofReal_le_ofReal_iff hCm_pos.le).mp h2'
      have hCσ_z (z : 𝒵) : |locScaleRelScaleErr (σ_P p) (σHat p n ω) z| ≤ C_σ := by
        have h3' := (le_iSup (fun z : 𝒵 ↦
          ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|) z).trans h3
        exact (ENNReal.ofReal_le_ofReal_iff hCσ_nn).mp h3'
      have hle := lintegral_locScale_subg_le (P_Z := P_Z p) (hp p) (hp' p) (hpos p) (hint p)
        (hCρ p) hCε (hsub_e p) hcσ (hσ_ge p) (hhatσ_pos p n ω) hσ_inv (hmP p) (hσP p)
        (hmHat p n ω) (hσHat p n ω) (hρHat p n ω) hCm_z hCσ_z (hAm_fin p n ω)
        (hAσ_fin p n ω) (hAeps_fin p n ω)
      have hK_le : A_ρ p n ω ≤ ENNReal.ofReal K * (A_m p n ω + A_σ p n ω + A_eps p n ω) := by
        refine hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        dsimp only [K]; linarith
      exact not_lt_of_ge hK_le hω
    have hu1 : (P p).real ({ω | ENNReal.ofReal M₁ <
          ⨆ z : 𝒵, ENNReal.ofReal (σ_P p z / σHat p n ω z)} ∪
        ({ω | ENNReal.ofReal C_m <
            ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|} ∪
          {ω | ENNReal.ofReal C_σ <
            ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|})) ≤
        (P p).real {ω | ENNReal.ofReal M₁ <
            ⨆ z : 𝒵, ENNReal.ofReal (σ_P p z / σHat p n ω z)} +
          ((P p).real {ω | ENNReal.ofReal C_m <
              ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (σ_P p) (mHat p n ω) z|} +
            (P p).real {ω | ENNReal.ofReal C_σ <
              ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelScaleErr (σ_P p) (σHat p n ω) z|}) :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    have h1_lt := hN₁ n (le_trans (le_max_left _ _) hn) p
    have h2_lt := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p
    have h3_lt := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) p
    exact ((measureReal_mono hsub).trans hu1).trans_lt (by linarith)

/-- **Theorem 8 (`\label{thm:homscoreestimation}`, Location-Only Score Rate)**:
in the homoscedastic location-only model `X = m_P(Z) + ε_P` (`σ_P ≡ 1`, `σHat ≡ 1`) with no moment
assumptions on `ε_P` (even Cauchy noise, varying with `P`), if each `p_{e,P}` is `C²`, positive,
unit-integral, with uniformly `C_ρ`-Lipschitz score (`C_ρ > 0`), finite conditional MSEs, and
`sup_z |u_m^{(n)}(z)| = O_𝒫(1)`, then `A_ρ^{(n)} = O_𝒫(A_m^{(n)} + A_{\hatε}^{(n)})`. -/
theorem location_only_score_rate {κ Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, IsProbabilityMeasure (P_Z p)]
    {p_e : κ → ℝ → ℝ} (hp : ∀ p, Differentiable ℝ (p_e p))
    (hp' : ∀ p, Differentiable ℝ (deriv (p_e p)))
    (hpos : ∀ p x, 0 < p_e p x) (hint : ∀ p, ∫ x, p_e p x = 1)
    {C_ρ : ℝ} (hCρ_pos : 0 < C_ρ)
    (hCρ : ∀ p x, |deriv (univariateScore (p_e p)) x| ≤ C_ρ)
    {m_P : κ → 𝒵 → ℝ} {mHat : κ → ℕ → Ω → 𝒵 → ℝ} {ρHatEps : κ → ℕ → Ω → ℝ → ℝ}
    (hmP : ∀ p, Measurable (m_P p)) (hmHat : ∀ p n ω, Measurable (mHat p n ω))
    (hρHat : ∀ p n ω, Measurable (ρHatEps p n ω))
    (hAm_fin : ∀ p n ω, locScaleCondErrorA_m (P_Z p) (m_P p) (fun _ ↦ 1) (mHat p n ω) ≠ ⊤)
    (hAeps_fin : ∀ p n ω, locScaleCondErrorA_epsHat
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e p x)))
      (P_Z p) (p_e p) (m_P p) (fun _ ↦ 1) (mHat p n ω) (fun _ ↦ 1) (ρHatEps p n ω) ≠ ⊤)
    (hum_O : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z|)) :
    let μ_e : κ → Measure ℝ := fun p ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (p_e p x))
    let A_ρ : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_rho (μ_e p) (P_Z p) (univariateScore (p_e p))
        (m_P p) (fun _ ↦ 1) (mHat p n ω) (fun _ ↦ 1) (ρHatEps p n ω)
    let A_m : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_m (P_Z p) (m_P p) (fun _ ↦ 1) (mHat p n ω)
    let A_eps : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      locScaleCondErrorA_epsHat (μ_e p) (P_Z p) (p_e p)
        (m_P p) (fun _ ↦ 1) (mHat p n ω) (fun _ ↦ 1) (ρHatEps p n ω)
    IsBigORateUniformENNReal P A_ρ (fun p n ω ↦ A_m p n ω + A_eps p n ω) := by
  intro μ_e A_ρ A_m A_eps
  refine bigORateUniformENNReal_of_good_event
    (fun p n ω ↦ ENNReal.add_ne_top.mpr ⟨hAm_fin p n ω, hAeps_fin p n ω⟩)
    (fun p n ω hV0 ↦ ?_) (fun ε hε ↦ ?_)
  · have _ : IsProbabilityMeasure (μ_e p) := isProbabilityMeasure_withDensity_lss (hpos p) (hint p)
    obtain ⟨hAm0, hAeps0⟩ := add_eq_zero.mp hV0
    have hAσ0 : locScaleCondErrorA_sigma (P_Z p) (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) = 0 := by
      simp [locScaleCondErrorA_sigma_def]
    exact locScaleCondErrorA_rho_eq_zero_of_errors_zero (hp p).continuous (hpos p) (hint p)
      (hmP p) measurable_const (hmHat p n ω) measurable_const (hρHat p n ω)
      (fun _ ↦ zero_lt_one) hAm0 hAσ0 hAeps0
  · obtain ⟨C_m, hCm_pos, N₁, hN₁⟩ := (isBigOUniformENNReal_iff P _).mp hum_O ε hε
    let K_approx : ℝ := 8 * C_ρ ^ 2 * Real.exp (18 * C_ρ * C_m ^ 2)
    let K_shift : ℝ := 147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4
    let K : ℝ := 3 * max (K_approx + K_shift) 1 + C_ρ
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (by positivity) hCρ_pos
    refine ⟨K, hK_pos, N₁, fun n hn p ↦ ?_⟩
    have sub_ev : {ω | ENNReal.ofReal K * (A_m p n ω + A_eps p n ω) < A_ρ p n ω} ⊆
        {ω | ENNReal.ofReal C_m <
          ⨆ z : 𝒵, ENNReal.ofReal |locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_lt] at hnot
      have hCm_z (z : 𝒵) : |locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z| ≤ C_m := by
        have h1 := (le_iSup (fun z : 𝒵 ↦
          ENNReal.ofReal |locScaleRelMeanErr (m_P p) (fun _ ↦ 1) (mHat p n ω) z|) z).trans hnot
        exact (ENNReal.ofReal_le_ofReal_iff hCm_pos.le).mp h1
      have hle := lintegral_locScale_locOnly_le (P_Z := P_Z p) (hp p) (hp' p) (hpos p) (hint p)
        (hCρ p) (hmP p) (hmHat p n ω) (hρHat p n ω) hCm_z (hAm_fin p n ω) (hAeps_fin p n ω)
      have hK_le : A_ρ p n ω ≤ ENNReal.ofReal K * (A_m p n ω + A_eps p n ω) := by
        refine hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        dsimp only [K]; linarith [hCρ_pos.le]
      exact not_lt_of_ge hK_le hω
    exact (measureReal_mono sub_ev).trans_lt (hN₁ n hn p)

end MainTheorems

end Papers.arxiv_2308_09207
