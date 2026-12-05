module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "Isotonic
   Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale
   Parameters of a Bivariate Distribution: A Unified Study", arXiv:2301.00690,
   https://arxiv.org/abs/2301.00690. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.00690/README.md.
-/

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility

/-!
# Admissibility of Isotonic Regression Estimators of Location Parameters

This module formalizes Section 4 of Garg and Misra (2023), *Isotonic Regression Estimators For
Simultaneous Estimation of Order Restricted Location/Scale Parameters of a Bivariate Distribution:
A Unified Study* (`arXiv:2301.00690v1`):

* Location family `f_θ(x₁, x₂) = f(x₁ - θ₁, x₂ - θ₂)` on `Θ₀ = {(θ₁, θ₂) ∈ ℝ² : θ₁ ≤ θ₂}`
  (`\eqref{eq:4.1}`) and weighted sum of squared errors loss
  `L(θ, a) = p₁ (a₁ - θ₁)² + p₂ (a₂ - θ₂)²` (`\eqref{eq:4.2}`).
* Characterization of location-equivariant estimators `\eqref{eq:4.3}` and optimality of the
  best location equivariant estimator (BLEE) `δ₀(X) = (X₁ - c_{0,1}, X₂ - c_{0,2})`
  (`\eqref{eq:4.4}`).
* Isotonic regression estimators (IREs) `δ_α^M` based on the BLEE
  (`\eqref{eq:4.5}`–`\eqref{eq:4.6}`), their exact quadratic risk decomposition (`\eqref{eq:4.7}`),
  and the unique risk minimizer `α₁(λ)` (`\eqref{eq:4.8}`–`\eqref{eq:4.9}`).
* Likelihood-ratio and stochastic dominance of the tilted family `S_λ` (`\eqref{eq:4.10}`),
  **Lemma 4.1**, **Theorem 4.1**, and **Remark 4.1**.
-/

@[expose] public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

/-! ### Location Family, Weighted Squared Error Loss, and BLEE -/

section LocationSetup

/-- Bivariate location family density `f_θ(x₁, x₂) = f(x₁ - θ₁, x₂ - θ₂)` (`\eqref{eq:4.1}`). -/
def locationPdf (f : ℝ × ℝ → ℝ) (θ x : ℝ × ℝ) : ℝ :=
  f (x.1 - θ.1, x.2 - θ.2)

@[simp]
theorem locationPdf_def (f : ℝ × ℝ → ℝ) (θ x : ℝ × ℝ) :
    locationPdf f θ x = f (x.1 - θ.1, x.2 - θ.2) := rfl

/-- Bivariate location probability measure induced by `locationPdf f θ`. -/
noncomputable def locationMeasure (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  densityMeasure volume (locationPdf f θ)

@[simp]
theorem locationMeasure_def (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    locationMeasure f θ = densityMeasure volume (locationPdf f θ) := rfl

/-- Weighted sum of squared errors loss `L(θ, a) = p₁ (a₁ - θ₁)² + p₂ (a₂ - θ₂)²`
(`\eqref{eq:4.2}`). -/
def weightedSqLoss (p₁ p₂ : ℝ) (θ a : ℝ × ℝ) : ℝ :=
  p₁ * (a.1 - θ.1) ^ 2 + p₂ * (a.2 - θ.2) ^ 2

@[simp]
theorem weightedSqLoss_def (p₁ p₂ : ℝ) (θ a : ℝ × ℝ) :
    weightedSqLoss p₁ p₂ θ a = p₁ * (a.1 - θ.1) ^ 2 + p₂ * (a.2 - θ.2) ^ 2 := rfl

/-- Connection between `weightedSqLoss` and `weightedCompLoss` with quadratic bowl `W(t) = t^2`. -/
theorem weightedSqLoss_eq_weightedCompLoss (p₁ p₂ : ℝ) :
    weightedSqLoss p₁ p₂ = weightedCompLoss p₁ p₂ (fun t ↦ t ^ 2) := rfl

/-- Nonnegativity of `weightedSqLoss` for nonnegative weights `p₁, p₂ ≥ 0`. -/
theorem weightedSqLoss_nonneg {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (θ a : ℝ × ℝ) :
    0 ≤ weightedSqLoss p₁ p₂ θ a := by
  rw [weightedSqLoss_def]
  positivity

/-- Translation change of variables for expectations under `locationMeasure f θ`. -/
theorem integral_locationMeasure {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (θ : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ x, g x ∂(locationMeasure f θ) =
      ∫ z, g (z.1 + θ.1, z.2 + θ.2) ∂(densityMeasure volume f) := by
  have hmeas_θ : Measurable (locationPdf f θ) :=
    hf_meas.comp ((measurable_fst.sub measurable_const).prodMk
      (measurable_snd.sub measurable_const))
  rw [locationMeasure_def, densityMeasure_def, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_θ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : ∀ x : ℝ × ℝ,
      (ENNReal.ofReal (locationPdf f θ x)).toReal • g x =
        (ENNReal.ofReal (f (x - θ))).toReal • g ((x - θ).1 + θ.1, (x - θ).2 + θ.2) := by
    intro x
    have hsub : x - θ = (x.1 - θ.1, x.2 - θ.2) := rfl
    rw [locationPdf_def, hsub]
    simp [sub_add_cancel]
  simp_rw [h_eq]
  rw [Measure.volume_eq_prod]
  exact integral_sub_right_eq_self
    (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (f z)).toReal • g (z.1 + θ.1, z.2 + θ.2)) θ

/-- Location equivariance under the additive group `g_{c₁,c₂}(x₁, x₂) = (x₁ + c₁, x₂ + c₂)`. -/
def IsLocationEquivariant (δ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ c x : ℝ × ℝ, δ (x.1 + c.1, x.2 + c.2) = ((δ x).1 + c.1, (δ x).2 + c.2)

/-- Location-equivariant estimator `δ_c(x) = (x₁ - c₁, x₂ - c₂)` (`\eqref{eq:4.3}`). -/
def locEquivEst (c x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 - c.1, x.2 - c.2)

@[simp]
theorem locEquivEst_def (c x : ℝ × ℝ) :
    locEquivEst c x = (x.1 - c.1, x.2 - c.2) := rfl

/-- **Equation (4.3)**: An estimator `δ : ℝ × ℝ → ℝ × ℝ` is location equivariant if and only if
`δ(x₁, x₂) = (x₁ - c₁, x₂ - c₂)` for some `c = (c₁, c₂) ∈ ℝ²`. -/
theorem isLocationEquivariant_iff (δ : ℝ × ℝ → ℝ × ℝ) :
    IsLocationEquivariant δ ↔ ∃ c : ℝ × ℝ, δ = locEquivEst c := by
  constructor
  · intro h
    refine ⟨(-(δ (0, 0)).1, -(δ (0, 0)).2), ?_⟩
    ext x
    · have hx := congr_arg Prod.fst (h x (0, 0))
      simp only [zero_add, locEquivEst_def, sub_neg_eq_add] at hx ⊢
      linarith
    · have hx := congr_arg Prod.snd (h x (0, 0))
      simp only [zero_add, locEquivEst_def, sub_neg_eq_add] at hx ⊢
      linarith
  · rintro ⟨c, rfl⟩ c' x
    ext <;> simp [locEquivEst_def] <;> ring

/-- Every `locEquivEst c` is location equivariant. -/
theorem isLocationEquivariant_locEquivEst (c : ℝ × ℝ) :
    IsLocationEquivariant (locEquivEst c) :=
  (isLocationEquivariant_iff _).2 ⟨c, rfl⟩

/-- Quadratic risk decomposition for location-equivariant estimators around `c₀ = E[Z]`. -/
theorem blee_risk_decomposition {p₁ p₂ : ℝ} {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ}
    (h_mass : ∫ _z : ℝ × ℝ, (1 : ℝ) ∂(densityMeasure volume f) = 1)
    (hc₀₁ : c₀.1 = ∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume f))
    (hc₀₂ : c₀.2 = ∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume f))
    (hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume f))
    (hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume f))
    (hint₁_sq : Integrable (fun z : ℝ × ℝ ↦ (z.1 - c₀.1) ^ 2) (densityMeasure volume f))
    (hint₂_sq : Integrable (fun z : ℝ × ℝ ↦ (z.2 - c₀.2) ^ 2) (densityMeasure volume f))
    (hint_one : Integrable (fun _z : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    (c θ : ℝ × ℝ) :
    densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locEquivEst c) θ =
      densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locEquivEst c₀) θ +
        p₁ * (c.1 - c₀.1) ^ 2 + p₂ * (c.2 - c₀.2) ^ 2 := by
  let μ := densityMeasure volume f
  have h_risk : ∀ d : ℝ × ℝ,
      densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locEquivEst d) θ =
        ∫ z : ℝ × ℝ, (p₁ * (z.1 - d.1) ^ 2 + p₂ * (z.2 - d.2) ^ 2) ∂μ := by
    intro d
    rw [densityRisk_def, integral_locationMeasure hf_meas]
    congr 1 with z
    simp only [weightedSqLoss_def, locEquivEst_def]
    ring
  rw [h_risk c, h_risk c₀]
  let g0 : ℝ × ℝ → ℝ := fun z ↦ p₁ * (z.1 - c₀.1) ^ 2 + p₂ * (z.2 - c₀.2) ^ 2
  let g1 : ℝ × ℝ → ℝ := fun z ↦
    (-2 * p₁ * (c.1 - c₀.1)) * z.1 + (2 * p₁ * (c.1 - c₀.1) * c₀.1) * (1 : ℝ)
  let g2 : ℝ × ℝ → ℝ := fun z ↦
    (-2 * p₂ * (c.2 - c₀.2)) * z.2 + (2 * p₂ * (c.2 - c₀.2) * c₀.2) * (1 : ℝ)
  let g3 : ℝ × ℝ → ℝ := fun _z ↦
    (p₁ * (c.1 - c₀.1) ^ 2 + p₂ * (c.2 - c₀.2) ^ 2) * (1 : ℝ)
  have hid : (fun z : ℝ × ℝ ↦ p₁ * (z.1 - c.1) ^ 2 + p₂ * (z.2 - c.2) ^ 2) =
      ((g0 + g1) + g2) + g3 := by
    ext z
    dsimp [g0, g1, g2, g3]
    ring
  have hint_g0 : Integrable g0 μ := (hint₁_sq.const_mul p₁).add (hint₂_sq.const_mul p₂)
  have hint_g1 : Integrable g1 μ := (hint₁.const_mul _).add (hint_one.const_mul _)
  have hint_g2 : Integrable g2 μ := (hint₂.const_mul _).add (hint_one.const_mul _)
  have hint_g3 : Integrable g3 μ := hint_one.const_mul _
  have h123 : ∫ z, (((g0 + g1) + g2) + g3) z ∂μ =
      ((∫ z, g0 z ∂μ + ∫ z, g1 z ∂μ) + ∫ z, g2 z ∂μ) + ∫ z, g3 z ∂μ := by
    have h_step1 : ∫ z, (((g0 + g1) + g2) + g3) z ∂μ =
        ∫ z, ((g0 + g1) + g2) z ∂μ + ∫ z, g3 z ∂μ :=
      integral_add ((hint_g0.add hint_g1).add hint_g2) hint_g3
    have h_step2 : ∫ z, ((g0 + g1) + g2) z ∂μ =
        ∫ z, (g0 + g1) z ∂μ + ∫ z, g2 z ∂μ :=
      integral_add (hint_g0.add hint_g1) hint_g2
    have h_step3 : ∫ z, (g0 + g1) z ∂μ =
        ∫ z, g0 z ∂μ + ∫ z, g1 z ∂μ :=
      integral_add hint_g0 hint_g1
    rw [h_step1, h_step2, h_step3]
  rw [hid, h123]
  have hg1 : ∫ z, g1 z ∂μ =
      (-2 * p₁ * (c.1 - c₀.1)) * ∫ z, z.1 ∂μ +
        (2 * p₁ * (c.1 - c₀.1) * c₀.1) * ∫ z, (1 : ℝ) ∂μ := by
    rw [integral_add (hint₁.const_mul _) (hint_one.const_mul _),
      integral_const_mul, integral_const_mul]
  have hg2 : ∫ z, g2 z ∂μ =
      (-2 * p₂ * (c.2 - c₀.2)) * ∫ z, z.2 ∂μ +
        (2 * p₂ * (c.2 - c₀.2) * c₀.2) * ∫ z, (1 : ℝ) ∂μ := by
    rw [integral_add (hint₂.const_mul _) (hint_one.const_mul _),
      integral_const_mul, integral_const_mul]
  have hg3 : ∫ z, g3 z ∂μ =
      (p₁ * (c.1 - c₀.1) ^ 2 + p₂ * (c.2 - c₀.2) ^ 2) * ∫ z, (1 : ℝ) ∂μ :=
    integral_const_mul _ _
  rw [hg1, hg2, hg3, ← hc₀₁, ← hc₀₂, h_mass]
  dsimp [g0]
  ring

/-- **Equation (4.4)**: Under positive weights `p₁ > 0, p₂ > 0`,
`δ₀(X) = (X₁ - c_{0,1}, X₂ - c_{0,2})` is the best location equivariant estimator (BLEE). -/
theorem blee_minimizes_location_risk {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ}
    (h_mass : ∫ _z : ℝ × ℝ, (1 : ℝ) ∂(densityMeasure volume f) = 1)
    (hc₀₁ : c₀.1 = ∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume f))
    (hc₀₂ : c₀.2 = ∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume f))
    (hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume f))
    (hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume f))
    (hint₁_sq : Integrable (fun z : ℝ × ℝ ↦ (z.1 - c₀.1) ^ 2) (densityMeasure volume f))
    (hint₂_sq : Integrable (fun z : ℝ × ℝ ↦ (z.2 - c₀.2) ^ 2) (densityMeasure volume f))
    (hint_one : Integrable (fun _z : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    {δ : ℝ × ℝ → ℝ × ℝ} (hδ : IsLocationEquivariant δ) (θ : ℝ × ℝ) :
    densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locEquivEst c₀) θ ≤
      densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) δ θ := by
  obtain ⟨c, rfl⟩ := (isLocationEquivariant_iff δ).1 hδ
  rw [blee_risk_decomposition hf_meas h_mass hc₀₁ hc₀₂ hint₁ hint₂ hint₁_sq hint₂_sq
    hint_one c θ]
  have h1 : 0 ≤ p₁ * (c.1 - c₀.1) ^ 2 := by positivity
  have h2 : 0 ≤ p₂ * (c.2 - c₀.2) ^ 2 := by positivity
  linarith

end LocationSetup

/-! ### Isotonic Regression Estimators Based on BLEE and Quadratic Risk Expansion -/

section LocationRisk

/-- Isotonic regression estimator `δ_α^M` based on the BLEE `(X₁ - c_{0,1}, X₂ - c_{0,2})`
(`\eqref{eq:4.5}`–`\eqref{eq:4.6}`). -/
noncomputable def locIre (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  mixedEstimator p₁ p₂ α (locEquivEst c₀)

@[simp]
theorem locIre_def (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) :
    locIre p₁ p₂ c₀ α = mixedEstimator p₁ p₂ α (locEquivEst c₀) := rfl

/-- The class `𝒟 = {δ_α^M : α ∈ ℝ}` of isotonic regression estimators based on BLEEs. -/
noncomputable def locIreClass (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) : Set (ℝ × ℝ → ℝ × ℝ) :=
  Set.range (locIre p₁ p₂ c₀)

/-- Measurability of `locIre p₁ p₂ c₀ α`. -/
theorem measurable_locIre (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) :
    Measurable (locIre p₁ p₂ c₀ α) := by
  have hbase : Measurable (locEquivEst c₀) :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)
  have hmix : Measurable (mixedPoint p₁ p₂ α ∘ locEquivEst c₀) :=
    (((measurable_const.mul (measurable_fst.comp hbase)).add
        (measurable_const.mul (measurable_snd.comp hbase))).prodMk
      ((measurable_const.mul (measurable_fst.comp hbase)).add
        (measurable_const.mul (measurable_snd.comp hbase))))
  exact Measurable.ite (measurableSet_le (measurable_fst.comp hbase) (measurable_snd.comp hbase))
    hbase hmix

/-- Left branch (`X₁ - c_{0,1} ≤ X₂ - c_{0,2}`) of `\eqref{eq:4.5}`–`\eqref{eq:4.6}`. -/
theorem locIre_apply_of_le (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) {x : ℝ × ℝ}
    (hx : x.1 - c₀.1 ≤ x.2 - c₀.2) :
    locIre p₁ p₂ c₀ α x = (x.1 - c₀.1, x.2 - c₀.2) :=
  ite_eq_left_iff.2 fun hnot ↦ absurd hx hnot

/-- Right branch (`X₁ - c_{0,1} > X₂ - c_{0,2}`) of `\eqref{eq:4.5}`–`\eqref{eq:4.6}`. -/
theorem locIre_apply_of_gt (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) {x : ℝ × ℝ}
    (hx : x.2 - c₀.2 < x.1 - c₀.1) :
    locIre p₁ p₂ c₀ α x =
      (α * (x.1 - c₀.1) + (1 - α) * (x.2 - c₀.2),
        (p₁ / p₂) * (1 - α) * (x.1 - c₀.1) + (1 - (p₁ / p₂) * (1 - α)) * (x.2 - c₀.2)) :=
  ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le.2 hx)

/-- Violation event `{z ∈ ℝ² : z₂ - z₁ < c_{0,2} - c_{0,1} - λ}` in standardized coordinates. -/
def locViolSet (c₀ : ℝ × ℝ) (lam : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.2 - z.1 < c₀.2 - c₀.1 - lam}

theorem measurableSet_locViolSet (c₀ : ℝ × ℝ) (lam : ℝ) :
    MeasurableSet (locViolSet c₀ lam) :=
  measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const

/-- Quadratic curvature coefficient `A(λ)` in
`R(θ, δ_α^M) - R(θ, δ_{α₁(λ)}^M) = A(λ) (α - α₁(λ))²`. -/
noncomputable def locA (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  (p₁ * (p₁ + p₂) / p₂) *
    ∫ z in locViolSet c₀ lam, (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 ∂(densityMeasure volume f)

/-- Numerator of `α₁^*(λ)` (`\eqref{eq:4.9}`). -/
noncomputable def locStarNum (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  lam * ∫ z in locViolSet c₀ lam, (z.2 - z.1 + lam + c₀.1 - c₀.2) ∂(densityMeasure volume f)

/-- Denominator of `α₁^*(λ)` (`\eqref{eq:4.9}`). -/
noncomputable def locStarDen (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  ∫ z in locViolSet c₀ lam, (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 ∂(densityMeasure volume f)

/-- Auxiliary minimizer `α₁^*(λ)` (`\eqref{eq:4.9}`). -/
noncomputable def locAlphaStar (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  locStarNum f c₀ lam / locStarDen f c₀ lam

/-- Risk-minimizing mixing coefficient `α₁(λ) = p₁/(p₁ + p₂) + (p₂/(p₁ + p₂)) α₁^*(λ)`
(`\eqref{eq:4.8}`). -/
noncomputable def locAlpha1 (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) * locAlphaStar f c₀ lam

@[simp]
theorem locAlphaStar_zero (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) :
    locAlphaStar f c₀ 0 = 0 := by
  simp [locAlphaStar, locStarNum]

@[simp]
theorem locAlpha1_zero (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) :
    locAlpha1 p₁ p₂ f c₀ 0 = p₁ / (p₁ + p₂) := by
  simp [locAlpha1]

/-- Positivity of `locStarDen` when the violation event has positive measure. -/
theorem locStarDen_pos {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam : ℝ}
    (hint : IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ lam) (densityMeasure volume f))
    (hpos : 0 < densityMeasure volume f (locViolSet c₀ lam)) :
    0 < locStarDen f c₀ lam := by
  rw [locStarDen, integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine lt_of_lt_of_le hpos ?_
  rw [Measure.restrict_apply' (measurableSet_locViolSet c₀ lam)]
  refine measure_mono fun z hz ↦ ⟨?_, hz⟩
  have hlt : z.2 - z.1 + lam + c₀.1 - c₀.2 < 0 := by
    have : z.2 - z.1 < c₀.2 - c₀.1 - lam := hz
    linarith
  exact Function.mem_support.2 (pow_ne_zero 2 hlt.ne)

/-- Positivity of `locA` when `p₁ > 0`, `p₂ > 0`, and `locStarDen > 0`. -/
theorem locA_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam : ℝ}
    (hden : 0 < locStarDen f c₀ lam) :
    0 < locA p₁ p₂ f c₀ lam := by
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  rw [locA]
  exact mul_pos (by positivity) hden

/-- Pointwise algebraic identity for the difference of quadratic losses at `α` and `α₀`. -/
private lemma loc_pointwise_loss_diff {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (c₀ θ z : ℝ × ℝ) (α α₀ : ℝ) :
    let lam := θ.2 - θ.1
    let u := z.2 - z.1 + lam + c₀.1 - c₀.2
    weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α (z.1 + θ.1, z.2 + θ.2)) -
      weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α₀ (z.1 + θ.1, z.2 + θ.2)) =
      (locViolSet c₀ lam).indicator
        (fun _ ↦ (p₁ * (p₁ + p₂) / p₂) * u ^ 2 * (α ^ 2 - α₀ ^ 2) -
          2 * p₁ * (p₁ / p₂ * u ^ 2 + lam * u) * (α - α₀)) z := by
  intro lam u
  by_cases hz : z ∈ locViolSet c₀ lam
  · have hgt : (z.2 + θ.2) - c₀.2 < (z.1 + θ.1) - c₀.1 := by
      have : z.2 - z.1 < c₀.2 - c₀.1 - (θ.2 - θ.1) := hz
      linarith
    rw [locIre_apply_of_gt p₁ p₂ c₀ α hgt, locIre_apply_of_gt p₁ p₂ c₀ α₀ hgt, indicator_of_mem hz]
    simp only [weightedSqLoss_def]
    dsimp [u, lam]
    field_simp [hp₂.ne']
    ring
  · have hle : (z.1 + θ.1) - c₀.1 ≤ (z.2 + θ.2) - c₀.2 := by
      have : ¬ z.2 - z.1 < c₀.2 - c₀.1 - (θ.2 - θ.1) := hz
      linarith
    rw [locIre_apply_of_le p₁ p₂ c₀ α hle, locIre_apply_of_le p₁ p₂ c₀ α₀ hle,
      indicator_of_notMem hz]
    ring

/-- **Equation (4.7) and quadratic risk deviation**: For any `θ ∈ Θ₀` with `λ = θ₂ - θ₁`,
`R(θ, δ_α^M) - R(θ, δ_{α₁(λ)}^M) = A(λ) (α - α₁(λ))²`. -/
theorem locRisk_sub_min {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (c₀ θ : ℝ × ℝ) (α : ℝ)
    (hint_α : Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x))
      (locationMeasure f θ))
    (hint_min : Integrable
      (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ (locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1)) x))
      (locationMeasure f θ))
    (hint_u1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + (θ.2 - θ.1) + c₀.1 - c₀.2)
      (locViolSet c₀ (θ.2 - θ.1)) (densityMeasure volume f))
    (hint_u2 : IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + (θ.2 - θ.1) + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ (θ.2 - θ.1)) (densityMeasure volume f))
    (hden_pos : 0 < locStarDen f c₀ (θ.2 - θ.1)) :
    densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α) θ -
      densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂)
        (locIre p₁ p₂ c₀ (locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1))) θ =
      locA p₁ p₂ f c₀ (θ.2 - θ.1) * (α - locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1)) ^ 2 := by
  set lam := θ.2 - θ.1
  set α₀ := locAlpha1 p₁ p₂ f c₀ lam
  let S := locViolSet c₀ lam
  have hS : MeasurableSet S := measurableSet_locViolSet c₀ lam
  let u : ℝ × ℝ → ℝ := fun z ↦ z.2 - z.1 + lam + c₀.1 - c₀.2
  rw [densityRisk_def, densityRisk_def, ← integral_sub hint_α hint_min,
    integral_locationMeasure hf_meas]
  have h_pt : ∀ z : ℝ × ℝ,
      weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α (z.1 + θ.1, z.2 + θ.2)) -
        weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α₀ (z.1 + θ.1, z.2 + θ.2)) =
        S.indicator (fun w ↦
          ((p₁ * (p₁ + p₂) / p₂) * (α ^ 2 - α₀ ^ 2) - 2 * p₁ * (p₁ / p₂) * (α - α₀)) * u w ^ 2 -
            (2 * p₁ * lam * (α - α₀)) * u w) z := by
    intro z
    rw [loc_pointwise_loss_diff hp₂ c₀ θ z α α₀]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      dsimp [u]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [integral_congr_ae (ae_of_all _ h_pt), integral_indicator hS,
    integral_sub (hint_u2.const_mul _) (hint_u1.const_mul _),
    integral_const_mul, integral_const_mul]
  have hD_ne : locStarDen f c₀ lam ≠ 0 := hden_pos.ne'
  have hp12 : p₁ + p₂ ≠ 0 := (add_pos hp₁ hp₂).ne'
  have h_lin : p₁ * ((p₁ / p₂) * locStarDen f c₀ lam + locStarNum f c₀ lam) =
      locA p₁ p₂ f c₀ lam * α₀ := by
    set D := locStarDen f c₀ lam
    set N := locStarNum f c₀ lam
    dsimp [α₀, locAlpha1, locAlphaStar, locA]
    change p₁ * ((p₁ / p₂) * D + N) =
      ((p₁ * (p₁ + p₂) / p₂) * D) * (p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) * (N / D))
    field_simp [hp₂.ne', hp12, hD_ne]
  have h_expand : ((p₁ * (p₁ + p₂) / p₂) * (α ^ 2 - α₀ ^ 2) - 2 * p₁ * (p₁ / p₂) * (α - α₀)) *
      locStarDen f c₀ lam - (2 * p₁ * lam * (α - α₀)) *
        ∫ z in S, u z ∂(densityMeasure volume f) =
      locA p₁ p₂ f c₀ lam * (α ^ 2 - α₀ ^ 2) -
        2 * (p₁ * ((p₁ / p₂) * locStarDen f c₀ lam + locStarNum f c₀ lam)) * (α - α₀) := by
    dsimp [locA, locStarNum, locStarDen, S, u]
    ring
  change ((p₁ * (p₁ + p₂) / p₂) * (α ^ 2 - α₀ ^ 2) - 2 * p₁ * (p₁ / p₂) * (α - α₀)) *
    locStarDen f c₀ lam - (2 * p₁ * lam * (α - α₀)) *
      ∫ z in S, u z ∂(densityMeasure volume f) =
    locA p₁ p₂ f c₀ lam * (α - α₀) ^ 2
  rw [h_expand, h_lin]
  ring

/-- **Equation (4.9), 1D marginal representation**: When `f_Z(z) = ∫ s, f(s, s + z)` is the
marginal p.d.f. of `Z = Z₂ - Z₁`, `α₁^*(λ)` equals the ratio of 1D integrals over `(-∞, 0)`. -/
theorem locAlphaStar_eq_marginal_integral {f : ℝ × ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    {f_Z : ℝ → ℝ} (hf_Z : ∀ z : ℝ, f_Z z = ∫ s : ℝ, f (s, s + z))
    (c₀ : ℝ × ℝ) (lam : ℝ)
    (hint₁ : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) * f z) z) volume)
    (hint₂ : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 * f z) z) volume) :
    locAlphaStar f c₀ lam =
      (lam * ∫ z in Iio (0 : ℝ), z * f_Z (z + c₀.2 - c₀.1 - lam)) /
        ∫ z in Iio (0 : ℝ), z ^ 2 * f_Z (z + c₀.2 - c₀.1 - lam) := by
  have h_marg : ∀ (k : ℕ) (hint : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ k * f z) z) volume),
      ∫ z in locViolSet c₀ lam, (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ k ∂(densityMeasure volume f) =
        ∫ z in Iio (0 : ℝ), z ^ k * f_Z (z + c₀.2 - c₀.1 - lam) := by
    intro k hint
    rw [densityMeasure_def, ← integral_indicator (measurableSet_locViolSet c₀ lam),
      integral_withDensity_eq_integral_toReal_smul
        hf_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_toReal : ∀ z : ℝ × ℝ,
        (ENNReal.ofReal (f z)).toReal •
          (locViolSet c₀ lam).indicator (fun w ↦ (w.2 - w.1 + lam + c₀.1 - c₀.2) ^ k) z =
        (locViolSet c₀ lam).indicator
          (fun w ↦ (w.2 - w.1 + lam + c₀.1 - c₀.2) ^ k * f w) z := by
      intro z
      by_cases hz : z ∈ locViolSet c₀ lam
      · rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.toReal_ofReal (hf_nonneg z),
          smul_eq_mul, mul_comm]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
    simp_rw [h_toReal]
    rw [Measure.volume_eq_prod, integral_prod _ hint]
    have h_inner : ∀ z₁ : ℝ,
        (∫ z₂ : ℝ, (locViolSet c₀ lam).indicator
          (fun w ↦ (w.2 - w.1 + lam + c₀.1 - c₀.2) ^ k * f w) (z₁, z₂)) =
        ∫ u : ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (z₁, z₁ + u)) u := by
      intro z₁
      rw [← integral_add_right_eq_self _ z₁]
      congr 1 with u
      by_cases hu : u ∈ Iio (c₀.2 - c₀.1 - lam)
      · have hz : (z₁, u + z₁) ∈ locViolSet c₀ lam := by
          change (u + z₁) - z₁ < c₀.2 - c₀.1 - lam
          linarith [mem_Iio.1 hu]
        rw [indicator_of_mem hz, indicator_of_mem hu]
        have hu_comm : u + z₁ = z₁ + u := add_comm u z₁
        rw [hu_comm]
        ring_nf
      · have hz : (z₁, u + z₁) ∉ locViolSet c₀ lam := by
          change ¬ (u + z₁) - z₁ < c₀.2 - c₀.1 - lam
          linarith [mem_Iio.not.1 hu]
        rw [indicator_of_notMem hz, indicator_of_notMem hu]
    simp_rw [h_inner]
    have hint_swap : Integrable (fun p : ℝ × ℝ ↦
        (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (p.1, p.1 + p.2)) p.2)
        (volume.prod volume) := by
      have h_eq_shift : (fun p : ℝ × ℝ ↦ (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (p.1, p.1 + p.2)) p.2) =
          fun p : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
            (fun w ↦ (w.2 - w.1 + lam + c₀.1 - c₀.2) ^ k * f w) (p.1, p.2 + p.1) := by
        ext ⟨z₁, u⟩
        by_cases hu : u ∈ Iio (c₀.2 - c₀.1 - lam)
        · have hz : (z₁, u + z₁) ∈ locViolSet c₀ lam := by
            change (u + z₁) - z₁ < c₀.2 - c₀.1 - lam
            linarith [mem_Iio.1 hu]
          rw [indicator_of_mem hu, indicator_of_mem hz]
          have hu_comm : u + z₁ = z₁ + u := add_comm u z₁
          rw [hu_comm]
          ring_nf
        · have hz : (z₁, u + z₁) ∉ locViolSet c₀ lam := by
            change ¬ (u + z₁) - z₁ < c₀.2 - c₀.1 - lam
            linarith [mem_Iio.not.1 hu]
          rw [indicator_of_notMem hu, indicator_of_notMem hz]
      rw [h_eq_shift]
      have h_mp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1))
          (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.skew_product (MeasurePreserving.id volume)
          (measurable_snd.add measurable_fst)
          (ae_of_all _ fun x ↦ (measurePreserving_add_right volume x).map_eq)
      let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        { toFun := fun p ↦ (p.1, p.2 + p.1)
          invFun := fun p ↦ (p.1, p.2 - p.1)
          left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (add_sub_cancel_right b a)
          right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (sub_add_cancel b a)
          measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)
          measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
      exact (h_mp.integrable_comp_emb e.measurableEmbedding).2
        (by rwa [← Measure.volume_eq_prod])
    have h_fubini :
        (∫ x : ℝ, ∫ u : ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (x, x + u)) u) =
        ∫ u : ℝ, ∫ x : ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (x, x + u)) u := by
      calc (∫ x : ℝ, ∫ u : ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
            (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (x, x + u)) u)
          = ∫ p : ℝ × ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
              (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (p.1, p.1 + p.2)) p.2
              ∂(volume.prod volume) :=
            (integral_prod (fun p : ℝ × ℝ ↦ (Iio (c₀.2 - c₀.1 - lam)).indicator
              (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (p.1, p.1 + p.2)) p.2) hint_swap).symm
        _ = ∫ u : ℝ, ∫ x : ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
              (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (x, x + u)) u :=
            integral_prod_symm (fun p : ℝ × ℝ ↦ (Iio (c₀.2 - c₀.1 - lam)).indicator
              (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (p.1, p.1 + p.2)) p.2) hint_swap
    rw [h_fubini]
    have h_outer : ∀ u : ℝ,
        (∫ z₁ : ℝ, (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f (z₁, z₁ + u)) u) =
        (Iio (c₀.2 - c₀.1 - lam)).indicator
          (fun u ↦ (u + lam + c₀.1 - c₀.2) ^ k * f_Z u) u := by
      intro u
      by_cases hu : u ∈ Iio (c₀.2 - c₀.1 - lam)
      · simp_rw [indicator_of_mem hu]
        rw [integral_const_mul, hf_Z u]
      · simp_rw [indicator_of_notMem hu, integral_zero]
    simp_rw [h_outer]
    rw [← integral_add_right_eq_self _ (c₀.2 - c₀.1 - lam),
      ← integral_indicator measurableSet_Iio]
    congr 1 with z
    by_cases hz : z ∈ Iio (0 : ℝ)
    · have hu : z + (c₀.2 - c₀.1 - lam) ∈ Iio (c₀.2 - c₀.1 - lam) := by
        rw [mem_Iio] at hz ⊢
        linarith
      rw [indicator_of_mem hu, indicator_of_mem hz]
      have harg : z + (c₀.2 - c₀.1 - lam) = z + c₀.2 - c₀.1 - lam := by ring
      have hpow : z + c₀.2 - c₀.1 - lam + lam + c₀.1 - c₀.2 = z := by ring
      rw [harg, hpow]
    · have hu : z + (c₀.2 - c₀.1 - lam) ∉ Iio (c₀.2 - c₀.1 - lam) := by
        rw [mem_Iio] at hz ⊢
        linarith
      rw [indicator_of_notMem hu, indicator_of_notMem hz]
  have h1 : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 1 * f z) z) volume := by
    simpa only [pow_one] using hint₁
  rw [locAlphaStar, locStarNum, locStarDen,
    (by simpa only [pow_one] using h_marg 1 h1 :
      ∫ z in locViolSet c₀ lam, (z.2 - z.1 + lam + c₀.1 - c₀.2) ∂(densityMeasure volume f) =
        ∫ z in Iio (0 : ℝ), z * f_Z (z + c₀.2 - c₀.1 - lam)),
    h_marg 2 hint₂]

end LocationRisk

/-! ### Tilted Distribution `S_λ`, Lemma 4.1, Theorem 4.1, and Remark 4.1 -/

section LocationAdmissibilityMain

/-- Tilted density `h_λ(z)` of `S_λ` (`\eqref{eq:4.10}`). -/
noncomputable def locTiltPdf (f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam z : ℝ) : ℝ :=
  if z < 0 then
    z ^ 2 * f_Z (z + c₀.2 - c₀.1 - lam) /
      ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)
  else 0

/-- Tilted probability measure of `S_λ` induced by `locTiltPdf f_Z c₀ lam`. -/
noncomputable def locTiltMeasure (f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : Measure ℝ :=
  densityMeasure volume (locTiltPdf f_Z c₀ lam)

theorem locTiltPdf_nonneg {f_Z : ℝ → ℝ} (hf_nonneg : ∀ z, 0 ≤ f_Z z)
    (c₀ : ℝ × ℝ) (lam z : ℝ) :
    0 ≤ locTiltPdf f_Z c₀ lam z := by
  dsimp [locTiltPdf]
  split_ifs
  · refine div_nonneg (mul_nonneg (sq_nonneg _) (hf_nonneg _)) ?_
    exact setIntegral_nonneg measurableSet_Iio fun s _ ↦ mul_nonneg (sq_nonneg _) (hf_nonneg _)
  · exact le_rfl

theorem measurable_locTiltPdf {f_Z : ℝ → ℝ} (hf_meas : Measurable f_Z)
    (c₀ : ℝ × ℝ) (lam : ℝ) :
    Measurable (locTiltPdf f_Z c₀ lam) := by
  unfold locTiltPdf
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact Measurable.div_const
    (Measurable.mul (f := fun z : ℝ ↦ z ^ 2) (g := fun z : ℝ ↦ f_Z (z + c₀.2 - c₀.1 - lam))
      (measurable_id'.pow_const 2)
      (hf_meas.comp (((measurable_id'.add_const c₀.2).sub_const c₀.1).sub_const lam))) _

/-- `locTiltMeasure f_Z c₀ lam` is a probability measure whenever the normalizing denominator is
strictly positive. -/
theorem isProbabilityMeasure_locTiltMeasure {f_Z : ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f_Z z)
    (c₀ : ℝ × ℝ) (lam : ℝ)
    (hden_pos : 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam))
    (hint_den : IntegrableOn (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) (Iio 0) volume) :
    IsProbabilityMeasure (locTiltMeasure f_Z c₀ lam) := by
  refine ⟨?_⟩
  have h_ind : locTiltPdf f_Z c₀ lam =
      (Iio (0 : ℝ)).indicator (fun z ↦ z ^ 2 * f_Z (z + c₀.2 - c₀.1 - lam) /
        ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) := by
    ext z
    dsimp [locTiltPdf]
    split_ifs with h
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
  rw [locTiltMeasure, densityMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal _
      (ae_of_all _ fun z ↦ locTiltPdf_nonneg hf_nonneg c₀ lam z)]
  · simp_rw [h_ind]
    rw [integral_indicator measurableSet_Iio, integral_div, div_self hden_pos.ne',
      ENNReal.ofReal_one]
  · rw [h_ind, integrable_indicator_iff measurableSet_Iio]
    exact hint_den.div_const _

/-- **Equation (4.9), expectation under `S_λ`**: `α₁^*(λ) = E_λ[λ / S_λ]`. -/
theorem locAlphaStar_eq_integral_locTiltMeasure {f : ℝ × ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    {f_Z : ℝ → ℝ} (hf_Z_nonneg : ∀ z, 0 ≤ f_Z z) (hf_Z_meas : Measurable f_Z)
    (hf_Z : ∀ z : ℝ, f_Z z = ∫ s : ℝ, f (s, s + z))
    (c₀ : ℝ × ℝ) (lam : ℝ)
    (hint₁ : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) * f z) z) volume)
    (hint₂ : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 * f z) z) volume) :
    locAlphaStar f c₀ lam = ∫ z : ℝ, (lam / z) ∂(locTiltMeasure f_Z c₀ lam) := by
  rw [locAlphaStar_eq_marginal_integral hf_nonneg hf_meas hf_Z c₀ lam hint₁ hint₂,
    locTiltMeasure, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_locTiltPdf hf_Z_meas c₀ lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_ind : ∀ z : ℝ,
      (ENNReal.ofReal (locTiltPdf f_Z c₀ lam z)).toReal • (lam / z) =
        (Iio (0 : ℝ)).indicator (fun z ↦ (lam * (z * f_Z (z + c₀.2 - c₀.1 - lam))) /
          ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) z := by
    intro z
    rw [ENNReal.toReal_ofReal (locTiltPdf_nonneg hf_Z_nonneg c₀ lam z), smul_eq_mul]
    dsimp [locTiltPdf]
    split_ifs with hz
    · rw [indicator_of_mem hz]
      have hz_ne : z ≠ 0 := (mem_Iio.1 hz).ne
      field_simp [hz_ne]
    · rw [indicator_of_notMem hz, zero_mul]
  simp_rw [h_ind]
  rw [integral_indicator measurableSet_Iio, integral_div, integral_const_mul]

/-- Likelihood-ratio and stochastic dominance `S_{λ₁} ≤_{lr} S_{λ₂}` and `S_{λ₁} ≤_{st} S_{λ₂}`
for `0 ≤ λ₁ < λ₂` when `f_Z` is positive, continuous, and log-concave on `(-∞, c_{0,2} - c_{0,1})`.
-/
theorem locTiltMeasure_isLikelihoodRatioDominated {f_Z : ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f_Z z) (hf_meas : Measurable f_Z)
    (c₀ : ℝ × ℝ)
    (hf_pos : ∀ z ∈ Iio (c₀.2 - c₀.1), 0 < f_Z z)
    (hf_cont : ContinuousOn f_Z (Iio (c₀.2 - c₀.1)))
    (hlc : IsLogConcaveOn (Iio (c₀.2 - c₀.1)) f_Z)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₁₂ : lam₁ < lam₂)
    (hden₁ : 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁))
    (hden₂ : 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂))
    (hint₁ : IntegrableOn (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁)) (Iio 0) volume)
    (hint₂ : IntegrableOn (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂)) (Iio 0) volume) :
    IsLikelihoodRatioDominated (locTiltPdf f_Z c₀ lam₁) (locTiltPdf f_Z c₀ lam₂) ∧
      IsStochasticallyDominated (locTiltMeasure f_Z c₀ lam₁) (locTiltMeasure f_Z c₀ lam₂) := by
  have : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (locTiltPdf f_Z c₀ lam₁ x)) :=
    isProbabilityMeasure_locTiltMeasure hf_nonneg c₀ lam₁ hden₁ hint₁
  have : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (locTiltPdf f_Z c₀ lam₂ x)) :=
    isProbabilityMeasure_locTiltMeasure hf_nonneg c₀ lam₂ hden₂ hint₂
  have hlr : IsLikelihoodRatioDominated (locTiltPdf f_Z c₀ lam₁) (locTiltPdf f_Z c₀ lam₂) := by
    rw [isLikelihoodRatioDominated_iff]
    refine ⟨fun x ↦ locTiltPdf_nonneg hf_nonneg c₀ lam₁ x,
      fun x ↦ locTiltPdf_nonneg hf_nonneg c₀ lam₂ x, ?_⟩
    intro x y hxy
    dsimp [locTiltPdf]
    split_ifs with hx hy hy
    · rcases hxy.eq_or_lt with rfl | hxy_lt
      · exact le_rfl
      · have hlam₂ : 0 < lam₂ := hlam₁.trans_lt hlam₁₂
        set a : ℝ := x + c₀.2 - c₀.1 - lam₂ - 1
        set b : ℝ := c₀.2 - c₀.1
        have hsub : Ioo a b ⊆ Iio (c₀.2 - c₀.1) := fun z hz ↦ mem_Iio.2 hz.2
        have hlc_ab : IsLogConcaveOn (Ioo a b) f_Z :=
          ⟨convex_Ioo a b, fun z hz ↦ hlc.2.1 z (hsub hz),
            fun z w hz hw α hα0 hα1 ↦ hlc.2.2 (hsub hz) (hsub hw) hα0 hα1⟩
        have h_cross := (isLogConcaveOn_Ioo_iff_cross_mul
          (fun z hz ↦ hf_pos z (hsub hz)) (hf_cont.mono hsub)).1 hlc_ab
          (δ := lam₂ - lam₁) (x₁ := x + c₀.2 - c₀.1 - lam₁) (x₂ := y + c₀.2 - c₀.1 - lam₁)
          (by linarith) (by dsimp [a, b]; linarith) (by dsimp [a]; linarith)
          (by linarith) (by dsimp [b]; linarith)
        have h1 : x + c₀.2 - c₀.1 - lam₁ - (lam₂ - lam₁) = x + c₀.2 - c₀.1 - lam₂ := by ring
        have h2 : y + c₀.2 - c₀.1 - lam₁ - (lam₂ - lam₁) = y + c₀.2 - c₀.1 - lam₂ := by ring
        rw [h1, h2] at h_cross
        have hc1 : 0 ≤ x ^ 2 / ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁) :=
          div_nonneg (sq_nonneg _) hden₁.le
        have hc2 : 0 ≤ y ^ 2 / ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂) :=
          div_nonneg (sq_nonneg _) hden₂.le
        have h_prod := mul_le_mul_of_nonneg_left h_cross (mul_nonneg hc1 hc2)
        calc (y ^ 2 * f_Z (y + c₀.2 - c₀.1 - lam₁) /
                ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁)) *
              (x ^ 2 * f_Z (x + c₀.2 - c₀.1 - lam₂) /
                ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂))
            = (x ^ 2 / ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁)) *
                (y ^ 2 / ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂)) *
                (f_Z (x + c₀.2 - c₀.1 - lam₂) * f_Z (y + c₀.2 - c₀.1 - lam₁)) := by ring
          _ ≤ (x ^ 2 / ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁)) *
                (y ^ 2 / ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂)) *
                (f_Z (x + c₀.2 - c₀.1 - lam₁) * f_Z (y + c₀.2 - c₀.1 - lam₂)) := h_prod
          _ = (x ^ 2 * f_Z (x + c₀.2 - c₀.1 - lam₁) /
                ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₁)) *
              (y ^ 2 * f_Z (y + c₀.2 - c₀.1 - lam₂) /
                ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂)) := by ring
    · simp
    · simp
    · simp
  refine ⟨hlr, ?_⟩
  have hst := hlr.isStochasticallyDominated_volume_withDensity
    (measurable_locTiltPdf hf_meas c₀ lam₁) (measurable_locTiltPdf hf_meas c₀ lam₂)
  simpa only [locTiltMeasure, densityMeasure_def] using hst

/-- **Lemma 4.1 (monotonicity of `α₁^*` and `α₁`)**: Suppose `f_Z` is positive, continuous, and
log-concave on `(-∞, c_{0,2} - c_{0,1})`. Then `α₁^*(λ)` and `α₁(λ)` are decreasing functions of
`λ ∈ [0, ∞)`. -/
theorem locAlphaStar_antitoneOn {f : ℝ × ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    {f_Z : ℝ → ℝ} (hf_Z_nonneg : ∀ z, 0 ≤ f_Z z) (hf_Z_meas : Measurable f_Z)
    (hf_Z : ∀ z : ℝ, f_Z z = ∫ s : ℝ, f (s, s + z))
    (c₀ : ℝ × ℝ)
    (hf_pos : ∀ z ∈ Iio (c₀.2 - c₀.1), 0 < f_Z z)
    (hf_cont : ContinuousOn f_Z (Iio (c₀.2 - c₀.1)))
    (hlc : IsLogConcaveOn (Iio (c₀.2 - c₀.1)) f_Z)
    (hint₁ : ∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) * f z) z) volume)
    (hint₂ : ∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 * f z) z) volume)
    (hden_pos : ∀ lam ≥ 0, 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam))
    (hint_den : ∀ lam ≥ 0,
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) (Iio 0) volume)
    (hint_k : ∀ lam₁ ≥ 0, ∀ lam₂ ≥ 0,
      Integrable (fun z : ℝ ↦ lam₁ / z) (locTiltMeasure f_Z c₀ lam₂)) :
    AntitoneOn (locAlphaStar f c₀) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hst := (locTiltMeasure_isLikelihoodRatioDominated hf_Z_nonneg hf_Z_meas c₀
      hf_pos hf_cont hlc hlam₁ hlt (hden_pos lam₁ hlam₁) (hden_pos lam₂ hlam₂)
      (hint_den lam₁ hlam₁) (hint_den lam₂ hlam₂)).2
    have : IsProbabilityMeasure (locTiltMeasure f_Z c₀ lam₁) :=
      isProbabilityMeasure_locTiltMeasure hf_Z_nonneg c₀ lam₁
        (hden_pos lam₁ hlam₁) (hint_den lam₁ hlam₁)
    have : IsProbabilityMeasure (locTiltMeasure f_Z c₀ lam₂) :=
      isProbabilityMeasure_locTiltMeasure hf_Z_nonneg c₀ lam₂
        (hden_pos lam₂ hlam₂) (hint_den lam₂ hlam₂)
    have hsupp : ∀ lam ≥ 0, locTiltMeasure f_Z c₀ lam (Iio (0 : ℝ))ᶜ = 0 := by
      intro lam _
      rw [locTiltMeasure, densityMeasure_def, withDensity_apply _ measurableSet_Iio.compl]
      refine setLIntegral_eq_zero measurableSet_Iio.compl fun z hz ↦ ?_
      simp [locTiltPdf, mem_Iio.not.1 hz]
    rw [locAlphaStar_eq_integral_locTiltMeasure hf_nonneg hf_meas hf_Z_nonneg hf_Z_meas hf_Z
        c₀ lam₂ (hint₁ lam₂ hlam₂) (hint₂ lam₂ hlam₂),
      locAlphaStar_eq_integral_locTiltMeasure hf_nonneg hf_meas hf_Z_nonneg hf_Z_meas hf_Z
        c₀ lam₁ (hint₁ lam₁ hlam₁) (hint₂ lam₁ hlam₁)]
    refine integral_le_of_isStochasticallyDominated_left_anti hst measurableSet_Iio
      (hsupp lam₂ hlam₂) (hsupp lam₁ hlam₁) ?_ ?_ (measurable_const.div measurable_id)
      (hint_k lam₂ hlam₂ lam₂ hlam₂) (hint_k lam₂ hlam₂ lam₁ hlam₁)
      (hint_k lam₁ hlam₁ lam₁ hlam₁)
    · intro z hz
      have hz_neg : z < 0 := mem_Iio.1 hz
      exact div_le_div_of_nonpos_of_le hz_neg.le hlt.le
    · intro x hx y hy hxy
      have hx_neg : x < 0 := mem_Iio.1 hx
      have hy_neg : y < 0 := mem_Iio.1 hy
      have hlam₂_nn : 0 ≤ lam₂ := hlam₂
      by_cases hlam₂_zero : lam₂ = 0
      · simp [hlam₂_zero]
      · have hlam₂_pos : 0 < lam₂ := lt_of_le_of_ne hlam₂_nn (Ne.symm hlam₂_zero)
        have h1 : lam₂ / (-x) ≤ lam₂ / (-y) :=
          div_le_div_of_nonneg_left hlam₂_pos.le (neg_pos.2 hy_neg) (neg_le_neg hxy)
        have h2 : lam₂ / y = -(lam₂ / (-y)) := by rw [div_neg, neg_neg]
        have h3 : lam₂ / x = -(lam₂ / (-x)) := by rw [div_neg, neg_neg]
        rw [h2, h3]
        exact neg_le_neg h1

/-- **Lemma 4.1 (monotonicity of `α₁`)**: When `α₁^*` is decreasing on `[0, ∞)` and `p₁, p₂ > 0`,
`α₁(λ) = p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) α₁^*(λ)` is decreasing on `[0, ∞)`. -/
theorem locAlpha1_antitoneOn {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hanti : AntitoneOn (locAlphaStar f c₀) (Ici 0)) :
    AntitoneOn (locAlpha1 p₁ p₂ f c₀) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hcoeff : 0 ≤ p₂ / (p₁ + p₂) := div_nonneg hp₂.le hp12.le
  dsimp [locAlpha1]
  linarith [mul_le_mul_of_nonneg_left (hanti hlam₁ hlam₂ hle) hcoeff]

/-- **Lemma 4.1 (supremum of `α₁`)**: `sup_{λ ≥ 0} α₁(λ) = α₁(0) = p₁ / (p₁ + p₂)`. -/
theorem locAlpha1_sSup {p₁ p₂ : ℝ} {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hanti : AntitoneOn (locAlpha1 p₁ p₂ f c₀) (Ici 0)) :
    sSup (locAlpha1 p₁ p₂ f c₀ '' Ici 0) = p₁ / (p₁ + p₂) := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, mem_image_of_mem _ self_mem_Ici⟩ ?_ ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    calc locAlpha1 p₁ p₂ f c₀ lam ≤ locAlpha1 p₁ p₂ f c₀ 0 := hanti self_mem_Ici hlam hlam
      _ = p₁ / (p₁ + p₂) := locAlpha1_zero p₁ p₂ f c₀
  · intro w hw
    exact ⟨p₁ / (p₁ + p₂), ⟨0, self_mem_Ici, locAlpha1_zero p₁ p₂ f c₀⟩, hw⟩

/-- **Lemma 4.1 (infimum of `α₁` when `α_∞ > -∞`)**: If `α₁(λ) → α_∞` as `λ → ∞` and `α₁` is
decreasing on `[0, ∞)`, then `inf_{λ ≥ 0} α₁(λ) = α_∞`. -/
theorem locAlpha1_sInf {p₁ p₂ : ℝ} {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hanti : AntitoneOn (locAlpha1 p₁ p₂ f c₀) (Ici 0))
    {α_inf : ℝ} (htend : Tendsto (locAlpha1 p₁ p₂ f c₀) atTop (nhds α_inf)) :
    sInf (locAlpha1 p₁ p₂ f c₀ '' Ici 0) = α_inf := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, mem_image_of_mem _ self_mem_Ici⟩ ?_ ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop lam] with b hlb
    exact hanti hlam (hlam.trans hlb) hlb
  · intro w hw
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (eventually_ge_atTop (0 : ℝ) |>.and ((tendsto_order.1 htend).2 w hw))
    exact ⟨locAlpha1 p₁ p₂ f c₀ N, ⟨N, (hN N le_rfl).1, rfl⟩, (hN N le_rfl).2⟩

/-- **Theorem 4.1 (interior admissibility)**: Any `α ∈ (α_inf, p₁ / (p₁ + p₂)]` realized as
`α₁(λ₀)` for some `λ₀ ≥ 0` yields an estimator `δ_α^M` admissible within the class `𝒟` of
location IREs. -/
theorem locIre_isAdmissibleInClass_of_eq_locAlpha1 {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (c₀ : ℝ × ℝ)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hint : ∀ α : ℝ, Integrable (fun x ↦ weightedSqLoss p₁ p₂ (0, lam₀) (locIre p₁ p₂ c₀ α x))
      (locationMeasure f (0, lam₀)))
    (hint_u1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam₀ + c₀.1 - c₀.2)
      (locViolSet c₀ lam₀) (densityMeasure volume f))
    (hint_u2 : IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam₀ + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ lam₀) (densityMeasure volume f))
    (hden_pos : 0 < locStarDen f c₀ lam₀)
    {α : ℝ} (hα : locAlpha1 p₁ p₂ f c₀ lam₀ = α) :
    IsAdmissibleInClass orderedParamSpace (locIreClass p₁ p₂ c₀)
      (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α) := by
  refine ⟨⟨α, rfl⟩, ?_⟩
  rintro ⟨_, ⟨α', rfl⟩, hdom⟩
  have hθ₀ : (0, lam₀) ∈ orderedParamSpace := by
    change (0 : ℝ) ≤ lam₀
    exact hlam₀
  have hle := hdom.1 (0, lam₀) hθ₀
  have hsub := locRisk_sub_min hp₁ hp₂ hf_meas c₀ (0, lam₀) α' (hint α') (hint _)
    (by simpa only [sub_zero] using hint_u1)
    (by simpa only [sub_zero] using hint_u2)
    (by simpa only [sub_zero] using hden_pos)
  simp only [sub_zero, hα] at hsub
  have hA : 0 < locA p₁ p₂ f c₀ lam₀ := locA_pos hp₁ hp₂ hden_pos
  have hne : α' ≠ α := by
    rintro rfl
    obtain ⟨θ₁, _, hlt⟩ := hdom.2
    exact lt_irrefl _ hlt
  have hpos : 0 < locA p₁ p₂ f c₀ lam₀ * (α' - α) ^ 2 :=
    mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.2 hne))
  linarith

/-- **Theorem 4.1 (finite-`α_inf` full interval `[α_inf, p₁ / (p₁ + p₂)]`)**: When `α₁(λ)` is
continuous on `[0, ∞)` and converges to a finite limit `α_inf` as `λ → ∞`, every
`α ∈ [α_inf, p₁ / (p₁ + p₂)]` gives an estimator `δ_α^M` admissible within `𝒟`. -/
theorem locIre_isAdmissibleInClass_of_mem_Icc {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (c₀ : ℝ × ℝ)
    (hcont : ContinuousOn (locAlpha1 p₁ p₂ f c₀) (Ici 0))
    {α_inf : ℝ} (htend : Tendsto (locAlpha1 p₁ p₂ f c₀) atTop (nhds α_inf))
    (hint : ∀ lam ≥ 0, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ (0, lam) (locIre p₁ p₂ c₀ α x))
        (locationMeasure f (0, lam)))
    (hint_u1 : ∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam + c₀.1 - c₀.2)
      (locViolSet c₀ lam) (densityMeasure volume f))
    (hint_u2 : ∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : ∀ lam ≥ 0, 0 < locStarDen f c₀ lam)
    {α : ℝ} (hα_lo : α_inf ≤ α) (hα_hi : α ≤ p₁ / (p₁ + p₂)) :
    IsAdmissibleInClass orderedParamSpace (locIreClass p₁ p₂ c₀)
      (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α) := by
  rcases hα_lo.eq_or_lt with rfl | hα_gt
  · refine ⟨⟨α_inf, rfl⟩, ?_⟩
    rintro ⟨_, ⟨α', rfl⟩, hdom⟩
    have hne : α' ≠ α_inf := by
      rintro rfl
      obtain ⟨θ₁, _, hlt⟩ := hdom.2
      exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hθ₀ : (0, (0 : ℝ)) ∈ orderedParamSpace := by
        change (0 : ℝ) ≤ 0
        exact le_rfl
      have hle := hdom.1 (0, 0) hθ₀
      have hsub1 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ (0, (0 : ℝ)) α_inf
        (hint 0 le_rfl α_inf) (hint 0 le_rfl _)
        (by simpa only [sub_zero] using hint_u1 0 le_rfl)
        (by simpa only [sub_zero] using hint_u2 0 le_rfl)
        (by simpa only [sub_zero] using hden_pos 0 le_rfl)
      have hsub2 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ (0, (0 : ℝ)) α'
        (hint 0 le_rfl α') (hint 0 le_rfl _)
        (by simpa only [sub_zero] using hint_u1 0 le_rfl)
        (by simpa only [sub_zero] using hint_u2 0 le_rfl)
        (by simpa only [sub_zero] using hden_pos 0 le_rfl)
      simp only [sub_self, locAlpha1_zero] at hsub1 hsub2
      have hA : 0 < locA p₁ p₂ f c₀ 0 := locA_pos hp₁ hp₂ (hden_pos 0 le_rfl)
      have hsq : (α_inf - p₁ / (p₁ + p₂)) ^ 2 < (α' - p₁ / (p₁ + p₂)) ^ 2 := by
        nlinarith [hα_hi]
      have hmul : locA p₁ p₂ f c₀ 0 * (α_inf - p₁ / (p₁ + p₂)) ^ 2 <
          locA p₁ p₂ f c₀ 0 * (α' - p₁ / (p₁ + p₂)) ^ 2 := mul_lt_mul_of_pos_left hsq hA
      linarith
    · set mid := (α_inf + α') / 2
      have hmid : α_inf < mid := by dsimp [mid]; linarith
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        (eventually_ge_atTop (0 : ℝ) |>.and ((tendsto_order.1 htend).2 mid hmid))
      set lam₀ := N
      have hlam₀_nn : 0 ≤ lam₀ := (hN N le_rfl).1
      have hlam₀_lt : locAlpha1 p₁ p₂ f c₀ lam₀ < mid := (hN N le_rfl).2
      have hθ₀ : (0, lam₀) ∈ orderedParamSpace := by
        change (0 : ℝ) ≤ lam₀
        exact hlam₀_nn
      have hle := hdom.1 (0, lam₀) hθ₀
      have hsub1 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ (0, lam₀) α_inf
        (hint lam₀ hlam₀_nn α_inf) (hint lam₀ hlam₀_nn _)
        (by simpa only [sub_zero] using hint_u1 lam₀ hlam₀_nn)
        (by simpa only [sub_zero] using hint_u2 lam₀ hlam₀_nn)
        (by simpa only [sub_zero] using hden_pos lam₀ hlam₀_nn)
      have hsub2 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ (0, lam₀) α'
        (hint lam₀ hlam₀_nn α') (hint lam₀ hlam₀_nn _)
        (by simpa only [sub_zero] using hint_u1 lam₀ hlam₀_nn)
        (by simpa only [sub_zero] using hint_u2 lam₀ hlam₀_nn)
        (by simpa only [sub_zero] using hden_pos lam₀ hlam₀_nn)
      simp only [sub_zero] at hsub1 hsub2
      have hA : 0 < locA p₁ p₂ f c₀ lam₀ := locA_pos hp₁ hp₂ (hden_pos lam₀ hlam₀_nn)
      have hsq : (α_inf - locAlpha1 p₁ p₂ f c₀ lam₀) ^ 2 <
          (α' - locAlpha1 p₁ p₂ f c₀ lam₀) ^ 2 := by
        dsimp [mid] at hlam₀_lt
        nlinarith
      have hmul : locA p₁ p₂ f c₀ lam₀ * (α_inf - locAlpha1 p₁ p₂ f c₀ lam₀) ^ 2 <
          locA p₁ p₂ f c₀ lam₀ * (α' - locAlpha1 p₁ p₂ f c₀ lam₀) ^ 2 :=
        mul_lt_mul_of_pos_left hsq hA
      linarith
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (eventually_ge_atTop (0 : ℝ) |>.and ((tendsto_order.1 htend).2 α hα_gt))
    have hmem : α ∈ Icc (locAlpha1 p₁ p₂ f c₀ N) (locAlpha1 p₁ p₂ f c₀ 0) := by
      rw [locAlpha1_zero]
      exact ⟨(hN N le_rfl).2.le, hα_hi⟩
    obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc' (hN N le_rfl).1
      (hcont.mono (Icc_subset_Ici_self)) hmem
    exact locIre_isAdmissibleInClass_of_eq_locAlpha1 hp₁ hp₂ hf_meas c₀ hlam₀_mem.1
      (hint lam₀ hlam₀_mem.1) (hint_u1 lam₀ hlam₀_mem.1) (hint_u2 lam₀ hlam₀_mem.1)
      (hden_pos lam₀ hlam₀_mem.1) hlam₀_eq

/-- **Theorem 4.1 (`α_∞ = -∞` half-line `(-∞, p₁ / (p₁ + p₂)]`)**: When `α₁(λ)` is continuous on
`[0, ∞)` and `α₁(λ) → -∞` as `λ → ∞`, every `α ≤ p₁ / (p₁ + p₂)` yields an estimator `δ_α^M`
admissible within `𝒟`. -/
theorem locIre_isAdmissibleInClass_of_tendsto_atBot {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (c₀ : ℝ × ℝ)
    (hcont : ContinuousOn (locAlpha1 p₁ p₂ f c₀) (Ici 0))
    (htend : Tendsto (locAlpha1 p₁ p₂ f c₀) atTop atBot)
    (hint : ∀ lam ≥ 0, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ (0, lam) (locIre p₁ p₂ c₀ α x))
        (locationMeasure f (0, lam)))
    (hint_u1 : ∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam + c₀.1 - c₀.2)
      (locViolSet c₀ lam) (densityMeasure volume f))
    (hint_u2 : ∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : ∀ lam ≥ 0, 0 < locStarDen f c₀ lam)
    {α : ℝ} (hα_hi : α ≤ p₁ / (p₁ + p₂)) :
    IsAdmissibleInClass orderedParamSpace (locIreClass p₁ p₂ c₀)
      (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_ge_atTop (0 : ℝ) |>.and (tendsto_atBot.1 htend α))
  have hmem : α ∈ Icc (locAlpha1 p₁ p₂ f c₀ N) (locAlpha1 p₁ p₂ f c₀ 0) := by
    rw [locAlpha1_zero]
    exact ⟨(hN N le_rfl).2, hα_hi⟩
  obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc' (hN N le_rfl).1
    (hcont.mono (Icc_subset_Ici_self)) hmem
  exact locIre_isAdmissibleInClass_of_eq_locAlpha1 hp₁ hp₂ hf_meas c₀ hlam₀_mem.1
    (hint lam₀ hlam₀_mem.1) (hint_u1 lam₀ hlam₀_mem.1) (hint_u2 lam₀ hlam₀_mem.1)
    (hden_pos lam₀ hlam₀_mem.1) hlam₀_eq

/-- **Theorem 4.1 (dominance on the left `α₁ < α₂ ≤ α_∞`)**: For `α₁ < α₂ ≤ α_∞`, `δ_{α₂}^M`
strictly risk-dominates `δ_{α₁}^M` on `Θ₀`. -/
theorem locIre_strictlyDominatesOn_left {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (c₀ : ℝ × ℝ)
    {α_inf : ℝ} (h_lower : ∀ lam ≥ 0, α_inf ≤ locAlpha1 p₁ p₂ f c₀ lam)
    {α₁ α₂ : ℝ} (hα₁₂ : α₁ < α₂) (hα₂ : α₂ ≤ α_inf)
    (hint : ∀ θ ∈ orderedParamSpace, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x))
        (locationMeasure f θ))
    (hint_u1 : ∀ θ ∈ orderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + (θ.2 - θ.1) + c₀.1 - c₀.2)
        (locViolSet c₀ (θ.2 - θ.1)) (densityMeasure volume f))
    (hint_u2 : ∀ θ ∈ orderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + (θ.2 - θ.1) + c₀.1 - c₀.2) ^ 2)
        (locViolSet c₀ (θ.2 - θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ orderedParamSpace, 0 < locStarDen f c₀ (θ.2 - θ.1)) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure f) (weightedSqLoss p₁ p₂)
      (locIre p₁ p₂ c₀ α₂) (locIre p₁ p₂ c₀ α₁) := by
  have hlt_all : ∀ θ ∈ orderedParamSpace,
      densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α₂) θ <
        densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α₁) θ := by
    intro θ hθ
    have hlam : 0 ≤ θ.2 - θ.1 := sub_nonneg.2 hθ
    have hsub1 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ θ α₁ (hint θ hθ α₁) (hint θ hθ _)
      (hint_u1 θ hθ) (hint_u2 θ hθ) (hden_pos θ hθ)
    have hsub2 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ θ α₂ (hint θ hθ α₂) (hint θ hθ _)
      (hint_u1 θ hθ) (hint_u2 θ hθ) (hden_pos θ hθ)
    have hA : 0 < locA p₁ p₂ f c₀ (θ.2 - θ.1) := locA_pos hp₁ hp₂ (hden_pos θ hθ)
    have hmin_le : α₂ ≤ locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1) := hα₂.trans (h_lower _ hlam)
    have hsq : (α₂ - locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1)) ^ 2 <
        (α₁ - locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1)) ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hsq hA
    linarith
  have h00 : (0, (0 : ℝ)) ∈ orderedParamSpace := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  exact ⟨fun θ hθ ↦ (hlt_all θ hθ).le, ⟨(0, 0), h00, hlt_all (0, 0) h00⟩⟩

/-- **Theorem 4.1 (dominance on the right `p₁ / (p₁ + p₂) ≤ α₂ < α₁`)**: For
`p₁ / (p₁ + p₂) ≤ α₂ < α₁`, `δ_{α₂}^M` strictly risk-dominates `δ_{α₁}^M` on `Θ₀`. -/
theorem locIre_strictlyDominatesOn_right {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (c₀ : ℝ × ℝ)
    (h_upper : ∀ lam ≥ 0, locAlpha1 p₁ p₂ f c₀ lam ≤ p₁ / (p₁ + p₂))
    {α₁ α₂ : ℝ} (hα₂ : p₁ / (p₁ + p₂) ≤ α₂) (hα₂₁ : α₂ < α₁)
    (hint : ∀ θ ∈ orderedParamSpace, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x))
        (locationMeasure f θ))
    (hint_u1 : ∀ θ ∈ orderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + (θ.2 - θ.1) + c₀.1 - c₀.2)
        (locViolSet c₀ (θ.2 - θ.1)) (densityMeasure volume f))
    (hint_u2 : ∀ θ ∈ orderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + (θ.2 - θ.1) + c₀.1 - c₀.2) ^ 2)
        (locViolSet c₀ (θ.2 - θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ orderedParamSpace, 0 < locStarDen f c₀ (θ.2 - θ.1)) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure f) (weightedSqLoss p₁ p₂)
      (locIre p₁ p₂ c₀ α₂) (locIre p₁ p₂ c₀ α₁) := by
  have hlt_all : ∀ θ ∈ orderedParamSpace,
      densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α₂) θ <
        densityRisk (locationMeasure f) (weightedSqLoss p₁ p₂) (locIre p₁ p₂ c₀ α₁) θ := by
    intro θ hθ
    have hlam : 0 ≤ θ.2 - θ.1 := sub_nonneg.2 hθ
    have hsub1 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ θ α₁ (hint θ hθ α₁) (hint θ hθ _)
      (hint_u1 θ hθ) (hint_u2 θ hθ) (hden_pos θ hθ)
    have hsub2 := locRisk_sub_min hp₁ hp₂ hf_meas c₀ θ α₂ (hint θ hθ α₂) (hint θ hθ _)
      (hint_u1 θ hθ) (hint_u2 θ hθ) (hden_pos θ hθ)
    have hA : 0 < locA p₁ p₂ f c₀ (θ.2 - θ.1) := locA_pos hp₁ hp₂ (hden_pos θ hθ)
    have hmax_ge : locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1) ≤ α₂ := (h_upper _ hlam).trans hα₂
    have hsq : (α₂ - locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1)) ^ 2 <
        (α₁ - locAlpha1 p₁ p₂ f c₀ (θ.2 - θ.1)) ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hsq hA
    linarith
  have h00 : (0, (0 : ℝ)) ∈ orderedParamSpace := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  exact ⟨fun θ hθ ↦ (hlt_all θ hθ).le, ⟨(0, 0), h00, hlt_all (0, 0) h00⟩⟩

/-- **Remark 4.1**: If `P_{θ₀}[X₁ - c_{0,1} > X₂ - c_{0,2}] > 0` for some `θ₀ ∈ Θ₀` with
`θ₀.1 < θ₀.2`, then `δ_α^M` strictly dominates the BLEE `δ₀(X) = (X₁ - c_{0,1}, X₂ - c_{0,2})`
whenever `max {0, (p₁ - p₂) / p₁} ≤ α < 1`. -/
theorem locIre_strictlyDominatesOn_blee {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1)
    {f : ℝ × ℝ → ℝ} (c₀ : ℝ × ℝ)
    (hint0 : ∀ θ ∈ orderedParamSpace,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locEquivEst c₀ x)) (locationMeasure f θ))
    (hintM : ∀ θ ∈ orderedParamSpace,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x)) (locationMeasure f θ))
    {θ₀ : ℝ × ℝ} (hθ₀_lt : θ₀.1 < θ₀.2)
    (hprob : 0 < locationMeasure f θ₀ {x : ℝ × ℝ | x.2 - c₀.2 < x.1 - c₀.1}) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure f) (weightedSqLoss p₁ p₂)
      (locIre p₁ p₂ c₀ α) (locEquivEst c₀) := by
  have hmeas_c₀ : Measurable (locEquivEst c₀) :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)
  rw [weightedSqLoss_eq_weightedCompLoss, locIre_def]
  exact strictlyDominatesOn_mixedEstimator hp₁ hp₂ hα0 hαp hα1 isBowlLoss_sq hmeas_c₀
    hint0 hintM hθ₀_lt hprob

end LocationAdmissibilityMain

end Papers.arxiv_2301_00690
