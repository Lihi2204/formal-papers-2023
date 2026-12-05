module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Frechet
public import Papers.arxiv_2312_13619.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Gumbel.Moments
import TauCeti.Probability.Distributions.Logistic.Basic
import TauCeti.Probability.Distributions.Logistic.Gumbel

/-!
# Discriminal-Process Motivations for the Bradley–Terry Model

Formalization of Section 4 (§§4.1–4.2.3) of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07):
Thurstone discriminal-process derivations yielding `P.real {ω | Y ω < X ω} = btProb π i j`.

## Main declarations

- **§4 Tonelli bridge**: `measureReal_le_of_indepFun`,
  `measureReal_lt_eq_measureReal_le_of_indepFun`, `measureReal_lt_of_indepFun`,
  `measureReal_lt_of_indepFun_of_continuous_cdf`.
- **§4.1 Exponential**: `cdf_expMeasure_bt`, `integral_cdf_expMeasure_mul_rate`,
  `integral_cdf_expMeasure_mul_rate_bt`, `integral_cdf_expMeasure_eq_btProb`,
  `integral_cdf_expMeasure_mul_pdf`, `exp_discriminal_btProb`, `exp_discriminal_mean`.
- **§4.2 Lehmann**: `cdf_map_lehmann_eq`, `cdf_betaMeasure_one_right_eq`,
  `map_lehmann_eq_betaMeasure`, `continuous_cdf_lehmann`, `integral_cdf_lehmann`,
  `lehmann_discriminal_btProb`, `lehmannBernoulliBaseCDF`, `lehmannBernoulliMeasure`,
  `lehmann_bernoulli_counterexample`.
- **§4.2.1 Gumbel**: `cdf_gumbelMeasure_bt`, `gumbelPDFReal_bt`, `cdf_mul_gumbelPDFReal_bt`,
  `integral_cdf_gumbelMeasure_mul_pdf`, `integral_cdf_gumbelMeasure_eq_btProb`,
  `gumbel_discriminal_btProb`, `gumbel_mean_bt`, `hasLaw_add_gumbelMeasure_mean_zero`,
  `gumbel_discriminal_btProb_mean`.
- **§4.2.2 Weibull**: `cdf_weibullMeasure_bt`, `map_rpow_weibullMeasure`,
  `cdf_mul_weibullPDFReal_bt`, `integral_cdf_weibullMeasure_mul_pdf`,
  `integral_cdf_weibullMeasure_eq_btProb`, `weibull_discriminal_btProb`.
- **§4.2.3 Fréchet**: `cdf_frechetScaleMeasure_bt`, `frechetPDFReal_bt`,
  `cdf_mul_frechetPDFReal_bt`, `integral_cdf_frechetScaleMeasure_mul_pdf`,
  `integral_cdf_frechetScaleMeasure_eq_btProb`, `frechet_discriminal_btProb`.

## Source correspondence

Corresponds to `Bradley-Terry.tex` (`arXiv:2312.13619v2`, 2025-08-07), §4 (§§4.1–4.2.3).
Formalization notes: (1) in §4.1, the intermediate display omits the minus sign in
`1 - e^{x / π_j}` for `1 - e^{-x / π_j}` (the CDF definition and subsequent lines are unaffected);
(2) §4.2 requires continuity of `G` (`Continuous G`) so ties have probability zero, as verified
on the
non-degenerate discrete fair-Bernoulli family in `lehmann_bernoulli_counterexample`.
-/

public section

namespace Papers.arxiv_2312_13619

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

/-! ### §4 General Tonelli bridge for independent comparisons -/

section TonelliBridge

/-- For independent real random variables `X` and `Y` with probability laws `μ` and `ν`,
`P.real {ω | Y ω ≤ X ω} = ∫ x, cdf ν x ∂μ`. -/
theorem measureReal_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    P.real {ω | Y ω ≤ X ω} = ∫ x, cdf ν x ∂μ := by
  let _ := hX.isProbabilityMeasure
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  rw [show {ω | Y ω ≤ X ω} = {ω | (fun p : ℝ × ℝ ↦ p.2 ≤ p.1) (X ω, Y ω)} from rfl,
    (hXY.hasLaw_prod hX hY).measureReal_eq hmeas, Measure.real, Measure.prod_apply hmeas]
  simp_rw [show ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1}) = ENNReal.ofReal (cdf ν x)
    from fun x ↦ (ofReal_cdf ν x).symm]
  have hint : Integrable (cdf ν) μ := Integrable.of_mem_Icc 0 1
    (monotone_cdf (μ := ν)).measurable.aemeasurable
    (ae_of_all _ fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ cdf_nonneg ν x),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ cdf_nonneg ν x)]

/-- When `ν` has null singletons, `Y < X` and `Y ≤ X` have equal probability under independence. -/
theorem measureReal_lt_eq_measureReal_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    P.real {ω | Y ω < X ω} = P.real {ω | Y ω ≤ X ω} := by
  let _ := hX.isProbabilityMeasure
  have hprod := hXY.hasLaw_prod hX hY
  have hlt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hle : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  rw [show {ω | Y ω < X ω} = {ω | (fun p : ℝ × ℝ ↦ p.2 < p.1) (X ω, Y ω)} from rfl,
    show {ω | Y ω ≤ X ω} = {ω | (fun p : ℝ × ℝ ↦ p.2 ≤ p.1) (X ω, Y ω)} from rfl,
    hprod.measureReal_eq hlt, hprod.measureReal_eq hle,
    Measure.real, Measure.real, Measure.prod_apply hlt, Measure.prod_apply hle]
  congr 1; refine lintegral_congr fun x ↦ ?_
  change ν (Set.Iio x) = ν (Set.Iic x)
  have hsub : Set.Iic x ⊆ Set.Iio x ∪ {x} := fun _ hy ↦ lt_or_eq_of_le hy
  exact le_antisymm (measure_mono Set.Iio_subset_Iic_self)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [measure_singleton, add_zero])))

/-- **Tonelli comparison formula**: for independent `X, Y : Ω → ℝ` with laws `μ`, `ν` where `ν`
has null singletons, `P.real {ω | Y ω < X ω} = ∫ x, cdf ν x ∂μ`. -/
theorem measureReal_lt_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    P.real {ω | Y ω < X ω} = ∫ x, cdf ν x ∂μ := by
  rw [measureReal_lt_eq_measureReal_le_of_indepFun hXY hX hY, measureReal_le_of_indepFun hXY hX hY]

/-- Variant of `measureReal_lt_of_indepFun` deriving `NullSingletonClass ν` from continuity of
`cdf ν`. -/
theorem measureReal_lt_of_indepFun_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hcont : Continuous (cdf ν)) : P.real {ω | Y ω < X ω} = ∫ x, cdf ν x ∂μ := by
  let _ : NullSingletonClass ν := ⟨fun x ↦ (Measure.continuousAt_cdf_iff ν x).mp hcont.continuousAt⟩
  exact measureReal_lt_of_indepFun hXY hX hY

end TonelliBridge

/-! ### §4.1 Exponential distribution -/

section Exponential

variable {ι : Type*}

/-- On `[0, ∞)`, the exponential CDF with mean `π i` (rate `(π i)⁻¹`) is `1 - exp (-(x / π i))`. -/
theorem cdf_expMeasure_bt {π : ι → ℝ} {i : ι} (hi : 0 < π i) {x : ℝ} (hx : 0 ≤ x) :
    cdf (expMeasure (π i)⁻¹) x = 1 - Real.exp (-(x / π i)) := by
  rw [cdf_expMeasure_eq (inv_pos.mpr hi), ite_eq_left_iff.mpr fun h ↦ absurd hx h, inv_mul_eq_div]

/-- Explicit exponential comparison integral for positive rates `r₁` and `r₂`. -/
theorem integral_cdf_expMeasure_mul_rate {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∫ x in Set.Ioi 0, cdf (expMeasure r₂) x * (r₁ * Real.exp (-(r₁ * x))) = r₂ / (r₁ + r₂) := by
  have hr₁₂ : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hf_int : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun x : ℝ ↦ r * Real.exp (-(r * x))) (Set.Ioi 0) := fun {r} hr ↦ by
    let _ := isProbabilityMeasure_expMeasure hr
    simpa only [smul_eq_mul, mul_one] using
      (integrable_expMeasure_iff_integrableOn_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
  have hf_val : ∀ {r : ℝ}, 0 < r → ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) = 1 := fun {r} hr ↦ by
    let _ := isProbabilityMeasure_expMeasure hr
    simpa [smul_eq_mul, probReal_univ] using
      (integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))).symm
  have hcongr : Set.EqOn (fun x ↦ cdf (expMeasure r₂) x * (r₁ * Real.exp (-(r₁ * x))))
      (fun x ↦ r₁ * Real.exp (-(r₁ * x)) -
        (r₁ / (r₁ + r₂)) * ((r₁ + r₂) * Real.exp (-((r₁ + r₂) * x)))) (Set.Ioi 0) := by
    intro x hx; dsimp only
    rw [cdf_expMeasure_eq hr₂ x, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hx) h,
      show (r₁ / (r₁ + r₂)) * ((r₁ + r₂) * Real.exp (-((r₁ + r₂) * x))) =
        r₁ * Real.exp (-((r₁ + r₂) * x)) by field_simp [hr₁₂.ne'], sub_mul, one_mul,
      show Real.exp (-(r₂ * x)) * (r₁ * Real.exp (-(r₁ * x))) =
        r₁ * Real.exp (-((r₁ + r₂) * x)) by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_sub (hf_int hr₁) ((hf_int hr₁₂).const_mul (r₁ / (r₁ + r₂))),
    integral_const_mul (r₁ / (r₁ + r₂)), hf_val hr₁, hf_val hr₁₂, mul_one]
  field_simp [hr₁₂.ne']; ring

/-- Exponential comparison integral with means `π i` and `π j` over `(0, ∞)`. -/
theorem integral_cdf_expMeasure_mul_rate_bt {π : ι → ℝ} {i j : ι} (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x in Set.Ioi 0, cdf (expMeasure (π j)⁻¹) x * ((π i)⁻¹ * Real.exp (-(x / π i))) =
      btProb π i j := by
  rw [show (fun x : ℝ ↦ cdf (expMeasure (π j)⁻¹) x * ((π i)⁻¹ * Real.exp (-(x / π i)))) =
      fun x ↦ cdf (expMeasure (π j)⁻¹) x * ((π i)⁻¹ * Real.exp (-((π i)⁻¹ * x))) from
        funext fun x ↦ by rw [show (π i)⁻¹ * x = x / π i by ring],
    integral_cdf_expMeasure_mul_rate (inv_pos.mpr hi) (inv_pos.mpr hj), btProb_def]
  field_simp [hi.ne', hj.ne']; ring

/-- Measure-theoretic integral of `cdf (expMeasure (π j)⁻¹)` against `expMeasure (π i)⁻¹`. -/
theorem integral_cdf_expMeasure_eq_btProb {π : ι → ℝ} {i j : ι} (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x, cdf (expMeasure (π j)⁻¹) x ∂expMeasure (π i)⁻¹ = btProb π i j := by
  rw [integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hi),
    show (fun x : ℝ ↦ ((π i)⁻¹ * Real.exp (-((π i)⁻¹ * x))) • cdf (expMeasure (π j)⁻¹) x) =
      fun x ↦ cdf (expMeasure (π j)⁻¹) x * ((π i)⁻¹ * Real.exp (-(x / π i))) from
        funext fun x ↦ by rw [smul_eq_mul, mul_comm, show (π i)⁻¹ * x = x / π i by ring]]
  exact integral_cdf_expMeasure_mul_rate_bt hi hj

/-- Full-line PDF integral for independent exponential strengths. -/
theorem integral_cdf_expMeasure_mul_pdf {π : ι → ℝ} {i j : ι} (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x, cdf (expMeasure (π j)⁻¹) x * exponentialPDFReal (π i)⁻¹ x = btProb π i j := by
  have h := integral_expMeasure_eq (inv_pos.mpr hi) (cdf (expMeasure (π j)⁻¹))
  simp only [smul_eq_mul] at h
  rw [← integral_cdf_expMeasure_eq_btProb hi hj, h]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- **Exponential discriminal process (§4.1)**: if `X` and `Y` are independent exponential random
variables with means `π i` and `π j`, then `P.real {ω | Y ω < X ω} = btProb π i j`. -/
theorem exp_discriminal_btProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {π : ι → ℝ} {i j : ι} (hi : 0 < π i) (hj : 0 < π j) (hXY : IndepFun X Y P)
    (hX : HasLaw X (expMeasure (π i)⁻¹) P) (hY : HasLaw Y (expMeasure (π j)⁻¹) P) :
    P.real {ω | Y ω < X ω} = btProb π i j := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hi)
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hj)
  rw [measureReal_lt_of_indepFun hXY hX hY, integral_cdf_expMeasure_eq_btProb hi hj]

/-- Mean verification for §4.1: `expMeasure (π i)⁻¹` has mean `π i`. -/
theorem exp_discriminal_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {π : ι → ℝ} {i : ι} (hi : 0 < π i) (hX : HasLaw X (expMeasure (π i)⁻¹) P) :
    ∫ ω, X ω ∂P = π i := by
  rw [hX.integral_eq, integral_id_expMeasure (inv_pos.mpr hi), inv_inv]

end Exponential

/-! ### §4.2 Lehmann power family -/

section Lehmann

variable {ι : Type*}

private lemma bddAbove_preimage_Iic {G : ℝ → ℝ} (hGtop : Tendsto G atTop (𝓝 1))
    {u : ℝ} (hu1 : u < 1) : BddAbove {x | G x ≤ u} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hGtop.eventually (Ioi_mem_nhds hu1))
  exact ⟨M, fun x hx ↦ by by_contra hxM; exact absurd (hM x (lt_of_not_ge hxM).le) (not_lt.mpr hx)⟩

private lemma preimage_Iic_continuous_cdf {G : ℝ → ℝ} (hGc : Continuous G) (hGm : Monotone G)
    (hGtop : Tendsto G atTop (𝓝 1)) {u : ℝ} (hu1 : u < 1)
    (hSne : ({x | G x ≤ u} : Set ℝ).Nonempty) :
    G ⁻¹' Set.Iic u = Set.Iic (sSup {x | G x ≤ u}) ∧ G (sSup {x | G x ≤ u}) ≤ u := by
  have hSbd := bddAbove_preimage_Iic hGtop hu1
  have ha := (isClosed_Iic.preimage hGc).csSup_mem hSne hSbd
  exact ⟨Set.ext fun _ ↦ ⟨fun hx ↦ le_csSup hSbd hx, fun hx ↦ (hGm hx).trans ha⟩, ha⟩

/-- Pushing forward a Lehmann power-family law `F(x) = G(x)^p` along its continuous base CDF `G`
gives the `Beta(p, 1)` distribution function `u ↦ u ^ p` on `[0, 1]`. -/
theorem cdf_map_lehmann_eq {G : ℝ → ℝ} (hGc : Continuous G) (hGm : Monotone G)
    (hGbot : Tendsto G atBot (𝓝 0)) (hGtop : Tendsto G atTop (𝓝 1))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p)
    (hcdf : ∀ x, cdf μ x = G x ^ p) (u : ℝ) :
    cdf (μ.map G) u = if u ≤ 0 then 0 else if u < 1 then u ^ p else 1 := by
  rw [Measure.cdf_map μ G hGc.measurable.aemeasurable u]
  by_cases hu0 : u ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
    by_cases hSne : ({x | G x ≤ u} : Set ℝ).Nonempty
    · obtain ⟨hS_eq, ha_le⟩ :=
        preimage_Iic_continuous_cdf hGc hGm hGtop (hu0.trans_lt zero_lt_one) hSne
      have hG0 : 0 ≤ G (sSup {x | G x ≤ u}) :=
        le_of_tendsto hGbot (eventually_atBot.mpr ⟨_, fun _ hy ↦ hGm hy⟩)
      rw [hS_eq, ← cdf_eq_real, hcdf _, le_antisymm (ha_le.trans hu0) hG0, Real.zero_rpow hp.ne']
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      change μ.real {x | G x ≤ u} = 0; rw [hSne, measureReal_empty]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
    by_cases hu1 : u < 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h]
      obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp (hGbot.eventually (Iio_mem_nhds (lt_of_not_ge hu0)))
      obtain ⟨hS_eq, ha_le⟩ :=
        preimage_Iic_continuous_cdf hGc hGm hGtop hu1 ⟨x₀, (hx₀ x₀ le_rfl).le⟩
      have hgt : ∀ᶠ y in 𝓝[>] sSup {x | G x ≤ u}, u ≤ G y :=
        eventually_nhdsWithin_of_forall fun y hy ↦ by_contra fun hyn ↦ absurd
          (le_csSup (bddAbove_preimage_Iic hGtop hu1) (lt_of_not_ge hyn).le) (not_le.mpr hy)
      rw [hS_eq, ← cdf_eq_real, hcdf _, le_antisymm ha_le
        (ge_of_tendsto (hGc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hgt)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1, show G ⁻¹' Set.Iic u = Set.univ from
        Set.ext fun x ↦ by
          have hG1 : G x ≤ 1 := ge_of_tendsto hGtop (eventually_atTop.mpr ⟨x, fun _ hy ↦ hGm hy⟩)
          simp [hG1.trans (le_of_not_gt hu1)], probReal_univ]

/-- Closed-form CDF of `betaMeasure p 1` on all of `ℝ`. -/
theorem cdf_betaMeasure_one_right_eq {p : ℝ} (hp : 0 < p) (u : ℝ) :
    cdf (betaMeasure p 1) u = if u ≤ 0 then 0 else if u < 1 then u ^ p else 1 := by
  let _ := isProbabilityMeasureBeta hp zero_lt_one
  by_cases hu0 : u ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
    exact Measure.cdf_eq_zero_of_ae_lt _
      ((ae_mem_Ioo_betaMeasure p 1).mono fun _ hy ↦ hu0.trans_lt hy.1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
    by_cases hu1 : u < 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h]
      exact cdf_betaMeasure_one_right hp ⟨(lt_of_not_ge hu0).le, hu1.le⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1]
      exact Measure.cdf_eq_one_of_ae_le _
        ((ae_mem_Ioo_betaMeasure p 1).mono fun _ hy ↦ hy.2.le.trans (le_of_not_gt hu1))

/-- Pushing forward a Lehmann power-family distribution along `G` yields `betaMeasure p 1`. -/
theorem map_lehmann_eq_betaMeasure {G : ℝ → ℝ} (hGc : Continuous G) (hGm : Monotone G)
    (hGbot : Tendsto G atBot (𝓝 0)) (hGtop : Tendsto G atTop (𝓝 1))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p)
    (hcdf : ∀ x, cdf μ x = G x ^ p) : μ.map G = betaMeasure p 1 := by
  let _ : IsProbabilityMeasure (μ.map G) :=
    (Measure.isProbabilityMeasure_map_iff hGc.measurable.aemeasurable).mpr ‹_›
  let _ := isProbabilityMeasureBeta hp zero_lt_one
  apply Measure.eq_of_cdf; ext u
  rw [cdf_map_lehmann_eq hGc hGm hGbot hGtop hp hcdf, cdf_betaMeasure_one_right_eq hp]

/-- A Lehmann power-family law with continuous base CDF `G` and `0 < p` has continuous CDF. -/
theorem continuous_cdf_lehmann {G : ℝ → ℝ} (hGc : Continuous G)
    {μ : Measure ℝ} {p : ℝ} (hp : 0 < p) (hcdf : ∀ x, cdf μ x = G x ^ p) : Continuous (cdf μ) := by
  rw [show (cdf μ : ℝ → ℝ) = fun x ↦ G x ^ p from funext hcdf]
  exact hGc.rpow_const fun _ ↦ Or.inr hp.le

/-- **Lehmann power-family integral (§4.2)**:
`∫ x, cdf μ_j x ∂μ_i = π i / (π i + π j)` via `μ_i.map G = betaMeasure (π i) 1`. -/
theorem integral_cdf_lehmann {G : ℝ → ℝ} (hGc : Continuous G) (hGm : Monotone G)
    (hGbot : Tendsto G atBot (𝓝 0)) (hGtop : Tendsto G atTop (𝓝 1))
    {π : ι → ℝ} {i j : ι} (hi : 0 < π i) (hj : 0 < π j) {μ_i μ_j : Measure ℝ}
    [IsProbabilityMeasure μ_i] (hμi : ∀ x, cdf μ_i x = G x ^ π i)
    (hμj : ∀ x, cdf μ_j x = G x ^ π j) : ∫ x, cdf μ_j x ∂μ_i = btProb π i j := by
  have hmap := integral_map (μ := μ_i) hGc.measurable.aemeasurable (f := fun u : ℝ ↦ u ^ π j)
    (measurable_id.pow_const (π j)).aestronglyMeasurable
  rw [integral_congr_ae (ae_of_all _ hμj), ← hmap,
    map_lehmann_eq_betaMeasure hGc hGm hGbot hGtop hi hμi,
    show (fun u : ℝ ↦ u ^ π j) = fun u : ℝ ↦ u ^ π j * (1 - u) ^ (0 : ℝ) by ext u; simp,
    integral_rpow_mul_one_sub_rpow_betaMeasure hi zero_lt_one (add_pos hi hj)
      (by norm_num : (0 : ℝ) < 1 + 0),
    add_zero, beta_one_right (add_pos hi hj), beta_one_right hi, btProb_def]
  field_simp [(add_pos hi hj).ne', hi.ne']

/-- **Lehmann power-family discriminal process (§4.2)**: for independent `X, Y` with CDFs
`G(x)^(π i)` and `G(x)^(π j)` for a continuous base CDF `G`,
`P.real {ω | Y ω < X ω} = btProb π i j`. -/
theorem lehmann_discriminal_btProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {G : ℝ → ℝ} (hGc : Continuous G) (hGm : Monotone G)
    (hGbot : Tendsto G atBot (𝓝 0)) (hGtop : Tendsto G atTop (𝓝 1))
    {π : ι → ℝ} {i j : ι} (hi : 0 < π i) (hj : 0 < π j)
    {μ_i μ_j : Measure ℝ} [IsProbabilityMeasure μ_i] [IsProbabilityMeasure μ_j]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ_i P) (hY : HasLaw Y μ_j P)
    (hμi : ∀ x, cdf μ_i x = G x ^ π i) (hμj : ∀ x, cdf μ_j x = G x ^ π j) :
    P.real {ω | Y ω < X ω} = btProb π i j := by
  rw [measureReal_lt_of_indepFun_of_continuous_cdf hXY hX hY (continuous_cdf_lehmann hGc hj hμj),
    integral_cdf_lehmann hGc hGm hGbot hGtop hi hj hμi hμj]

/-- Fair-Bernoulli base distribution function on `{0, 1}` (`0` on `(-∞, 0)`, `1 / 2` on `[0, 1)`,
and `1` on `[1, ∞)`). -/
noncomputable def lehmannBernoulliBaseCDF (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x < 1 then 1 / 2 else 1

/-- Definitional unfolding of `lehmannBernoulliBaseCDF`. -/
theorem lehmannBernoulliBaseCDF_def (x : ℝ) :
    lehmannBernoulliBaseCDF x = if x < 0 then 0 else if x < 1 then 1 / 2 else 1 := by
  rfl

/-- Non-degenerate discrete Lehmann power-family law on `{0, 1}` assigning mass `(1 / 2) ^ p` to
`0` and `1 - (1 / 2) ^ p` to `1`. -/
noncomputable def lehmannBernoulliMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 / 2 : ℝ) ^ p) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ p) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `lehmannBernoulliMeasure`. -/
theorem lehmannBernoulliMeasure_def (p : ℝ) :
    lehmannBernoulliMeasure p =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ p) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ p) • Measure.dirac (1 : ℝ) := by
  rfl

/-- For every `p > 0`, `lehmannBernoulliMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_lehmannBernoulliMeasure {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (lehmannBernoulliMeasure p) := by
  constructor
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have hr1 : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  rw [lehmannBernoulliMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1.le),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Base CDF properties for `lehmannBernoulliBaseCDF`: monotone with limits `0` at `-∞` and `1` at
`+∞`, while discontinuous at `0`. -/
theorem lehmannBernoulliBaseCDF_props :
    Monotone lehmannBernoulliBaseCDF ∧
      Tendsto lehmannBernoulliBaseCDF atBot (𝓝 0) ∧
      Tendsto lehmannBernoulliBaseCDF atTop (𝓝 1) ∧
      ¬ Continuous lehmannBernoulliBaseCDF := by
  refine ⟨fun x y hxy ↦ ?_, ?_, ?_, fun hcont ↦ ?_⟩
  · rw [lehmannBernoulliBaseCDF_def, lehmannBernoulliBaseCDF_def]
    split_ifs <;> linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [lehmannBernoulliBaseCDF_def, ite_eq_left hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [lehmannBernoulliBaseCDF_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · have hleft : Tendsto lehmannBernoulliBaseCDF (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      rw [lehmannBernoulliBaseCDF_def, ite_eq_left hx]
    have h0 : lehmannBernoulliBaseCDF 0 = 1 / 2 := by
      rw [lehmannBernoulliBaseCDF_def]; norm_num
    have hlim : Tendsto lehmannBernoulliBaseCDF (𝓝[<] 0) (𝓝 (1 / 2 : ℝ)) := by
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 0))
      rwa [h0] at ht
    have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hleft hlim
    norm_num at heq

/-- For every `p > 0`, `lehmannBernoulliMeasure p` has CDF `lehmannBernoulliBaseCDF x ^ p` and
places positive mass `(1 / 2) ^ p ∈ (0, 1)` at `0` and `1 - (1 / 2) ^ p ∈ (0, 1)` at `1`. -/
theorem cdf_lehmannBernoulliMeasure {p : ℝ} (hp : 0 < p) :
    (lehmannBernoulliMeasure p).real {(0 : ℝ)} = (1 / 2 : ℝ) ^ p ∧
      (lehmannBernoulliMeasure p).real {(1 : ℝ)} = 1 - (1 / 2 : ℝ) ^ p ∧
      (lehmannBernoulliMeasure p).real {(0 : ℝ)} ∈ Set.Ioo 0 1 ∧
      (lehmannBernoulliMeasure p).real {(1 : ℝ)} ∈ Set.Ioo 0 1 ∧
      ∀ x : ℝ, cdf (lehmannBernoulliMeasure p) x = lehmannBernoulliBaseCDF x ^ p := by
  let _ := isProbabilityMeasure_lehmannBernoulliMeasure hp
  have hr0 : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hr1 : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have hm0 : (lehmannBernoulliMeasure p).real {(0 : ℝ)} = (1 / 2 : ℝ) ^ p := by
    rw [Measure.real_def, lehmannBernoulliMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ)),
      Pi.one_apply, smul_eq_mul, mul_one, smul_eq_mul, mul_zero, add_zero,
      ENNReal.toReal_ofReal hr0.le]
  have hm1 : (lehmannBernoulliMeasure p).real {(1 : ℝ)} = 1 - (1 / 2 : ℝ) ^ p := by
    rw [Measure.real_def, lehmannBernoulliMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ)),
      Set.indicator_of_mem (Set.mem_singleton _),
      Pi.one_apply, smul_eq_mul, mul_zero, smul_eq_mul, mul_one, zero_add,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr1.le)]
  refine ⟨hm0, hm1, hm0 ▸ ⟨hr0, hr1⟩, hm1 ▸ ⟨sub_pos.mpr hr1, by linarith⟩, fun x ↦ ?_⟩
  rw [cdf_eq_real, Measure.real_def, lehmannBernoulliMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
    lehmannBernoulliBaseCDF_def]
  by_cases hx0 : x < 0
  · rw [ite_eq_left hx0, Set.indicator_of_notMem (by simp [hx0]),
      Set.indicator_of_notMem (by simp; linarith), smul_eq_mul, mul_zero, smul_eq_mul, mul_zero,
      add_zero, ENNReal.toReal_zero, Real.zero_rpow hp.ne']
  · rw [ite_eq_right hx0]
    by_cases hx1 : x < 1
    · rw [ite_eq_left hx1, Set.indicator_of_mem (by simp [not_lt.mp hx0]),
        Set.indicator_of_notMem (by simp [hx1]), Pi.one_apply, smul_eq_mul, mul_one, smul_eq_mul,
        mul_zero, add_zero, ENNReal.toReal_ofReal hr0.le]
    · rw [ite_eq_right hx1, Set.indicator_of_mem (by simp [not_lt.mp hx0]),
        Set.indicator_of_mem (by simp [not_lt.mp hx1]), Pi.one_apply, Pi.one_apply, smul_eq_mul,
        mul_one, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hr0.le (sub_nonneg.mpr hr1.le),
        add_sub_cancel, ENNReal.ofReal_one, ENNReal.toReal_one, Real.one_rpow]

/-- **Erratum 3 non-degenerate witness (`Bradley-Terry.tex:403–411`)**: for the discontinuous
fair-Bernoulli base CDF `lehmannBernoulliBaseCDF` on `{0, 1}`, each `lehmannBernoulliMeasure (π k)`
(`π k > 0`) is a non-degenerate probability distribution on `{0, 1}` satisfying
`cdf (lehmannBernoulliMeasure (π k)) x = lehmannBernoulliBaseCDF x ^ π k`, yet for independent
draws `(X₀, X₁)` the strict comparison probability equals `(1 - (1 / 2) ^ π 0) * (1 / 2) ^ π 1`,
strictly smaller than (and hence unequal to) `btProb π 0 1` for all `π 0 > 0`, `π 1 > 0`. -/
theorem lehmann_bernoulli_counterexample {π : Fin 2 → ℝ} (h0 : 0 < π 0) (h1 : 0 < π 1) :
    (Monotone lehmannBernoulliBaseCDF ∧
      Tendsto lehmannBernoulliBaseCDF atBot (𝓝 0) ∧
      Tendsto lehmannBernoulliBaseCDF atTop (𝓝 1) ∧
      ¬ Continuous lehmannBernoulliBaseCDF) ∧
      (∀ k : Fin 2,
        IsProbabilityMeasure (lehmannBernoulliMeasure (π k)) ∧
          (lehmannBernoulliMeasure (π k)).real {(0 : ℝ)} ∈ Set.Ioo 0 1 ∧
          (lehmannBernoulliMeasure (π k)).real {(1 : ℝ)} ∈ Set.Ioo 0 1 ∧
          ∀ x : ℝ, cdf (lehmannBernoulliMeasure (π k)) x = lehmannBernoulliBaseCDF x ^ π k) ∧
      ((lehmannBernoulliMeasure (π 0)).prod (lehmannBernoulliMeasure (π 1))).real
        {q : ℝ × ℝ | q.2 < q.1} = (1 - (1 / 2 : ℝ) ^ π 0) * (1 / 2 : ℝ) ^ π 1 ∧
      ((lehmannBernoulliMeasure (π 0)).prod (lehmannBernoulliMeasure (π 1))).real
        {q : ℝ × ℝ | q.2 < q.1} < btProb π 0 1 ∧
      ((lehmannBernoulliMeasure (π 0)).prod (lehmannBernoulliMeasure (π 1))).real
        {q : ℝ × ℝ | q.2 < q.1} ≠ btProb π 0 1 := by
  have hp : ∀ k : Fin 2, 0 < π k := fun k ↦ by fin_cases k <;> assumption
  let _ := isProbabilityMeasure_lehmannBernoulliMeasure h0
  let _ := isProbabilityMeasure_lehmannBernoulliMeasure h1
  have hprod_eq :
      ((lehmannBernoulliMeasure (π 0)).prod (lehmannBernoulliMeasure (π 1))).real
        {q : ℝ × ℝ | q.2 < q.1} = (1 - (1 / 2 : ℝ) ^ π 0) * (1 / 2 : ℝ) ^ π 1 := by
    have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
      measurableSet_lt measurable_snd measurable_fst
    let f : ℝ → ℝ≥0∞ := fun x ↦ lehmannBernoulliMeasure (π 1) (Set.Iio x)
    have hf_meas : Measurable f :=
      Monotone.measurable fun x y hxy ↦ measure_mono (Set.Iio_subset_Iio hxy)
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [lehmannBernoulliMeasure_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp),
        smul_eq_mul, mul_zero, smul_eq_mul, mul_zero, add_zero]
    have hf1 : f 1 = ENNReal.ofReal ((1 / 2 : ℝ) ^ π 1) := by
      dsimp only [f]
      rw [lehmannBernoulliMeasure_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_mem (by simp), Set.indicator_of_notMem (by simp),
        Pi.one_apply, smul_eq_mul, mul_one, smul_eq_mul, mul_zero, add_zero]
    have hr0_1 : (1 / 2 : ℝ) ^ π 0 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) h0
    have hr1_0 : 0 ≤ (1 / 2 : ℝ) ^ π 1 := Real.rpow_nonneg (by norm_num) (π 1)
    rw [Measure.real_def, Measure.prod_apply hmeas]
    change (∫⁻ x, f x ∂lehmannBernoulliMeasure (π 0)).toReal = _
    rw [lehmannBernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hf_meas, lintegral_dirac' _ hf_meas,
      hf0, hf1, smul_eq_mul, mul_zero, zero_add, smul_eq_mul,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hr0_1.le),
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hr0_1.le) hr1_0)]
  have hlt : (1 - (1 / 2 : ℝ) ^ π 0) * (1 / 2 : ℝ) ^ π 1 < btProb π 0 1 := by
    let c : ℝ := Real.log 2
    have hrpow : ∀ t : ℝ, (1 / 2 : ℝ) ^ t = Real.exp (-(t * c)) := fun t ↦ by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
      congr 1; dsimp [c]; ring
    rw [hrpow (π 0), hrpow (π 1), btProb_def, lt_div_iff₀ (add_pos h0 h1)]
    have he1 : 1 - π 0 * c ≤ Real.exp (-(π 0 * c)) := by
      linarith [Real.add_one_le_exp (-(π 0 * c))]
    have he2 : 1 + π 1 * c ≤ Real.exp (π 1 * c) := by
      linarith [Real.add_one_le_exp (π 1 * c)]
    have hexp0 : 0 < Real.exp (-(π 0 * c)) := Real.exp_pos _
    have hexp1 : 0 < Real.exp (-(π 1 * c)) := Real.exp_pos _
    have hstep1 : (π 0 + π 1) * (1 - Real.exp (-(π 0 * c))) < π 0 * Real.exp (π 1 * c) := by
      have hb_mul : π 1 * (1 - Real.exp (-(π 0 * c))) ≤ π 1 * (π 0 * c) :=
        mul_le_mul_of_nonneg_left (by linarith) h1.le
      have ha_mul : π 0 * (1 + π 1 * c) ≤ π 0 * Real.exp (π 1 * c) :=
        mul_le_mul_of_nonneg_left he2 h0.le
      have ha_exp : 0 < π 0 * Real.exp (-(π 0 * c)) := mul_pos h0 hexp0
      linarith
    have hstep2 := mul_lt_mul_of_pos_right hstep1 hexp1
    have hexp_cancel : Real.exp (π 1 * c) * Real.exp (-(π 1 * c)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_assoc (π 0), hexp_cancel, mul_one] at hstep2
    calc
      (1 - Real.exp (-(π 0 * c))) * Real.exp (-(π 1 * c)) * (π 0 + π 1) =
          (π 0 + π 1) * (1 - Real.exp (-(π 0 * c))) * Real.exp (-(π 1 * c)) := by ring
      _ < π 0 := hstep2
  refine ⟨lehmannBernoulliBaseCDF_props, fun k ↦ ?_, hprod_eq, hprod_eq ▸ hlt,
    hprod_eq ▸ hlt.ne⟩
  obtain ⟨_, _, hI0, hI1, hcdf⟩ := cdf_lehmannBernoulliMeasure (hp k)
  exact ⟨isProbabilityMeasure_lehmannBernoulliMeasure (hp k), hI0, hI1, hcdf⟩

end Lehmann

/-! ### §4.2.1 Gumbel distribution -/

section Gumbel

variable {ι : Type*}

/-- Closed-form Gumbel CDF in the parameterization `m = log (π k) / α`, `s = α⁻¹`. -/
theorem cdf_gumbelMeasure_bt {π : ι → ℝ} {i : ι} {α : ℝ} (hα : 0 < α) (hi : 0 < π i) (x : ℝ) :
    cdf (gumbelMeasure (Real.log (π i) / α) α⁻¹) x = Real.exp (-(π i * Real.exp (-α * x))) := by
  rw [cdf_gumbelMeasure_eq (inv_pos.mpr hα), show -((x - Real.log (π i) / α) / α⁻¹) =
    Real.log (π i) + (-α * x) by field_simp [hα.ne']; ring, Real.exp_add, Real.exp_log hi]

/-- Explicit Gumbel density in the parameterization `m = log (π i) / α`, `s = α⁻¹`. -/
theorem gumbelPDFReal_bt {π : ι → ℝ} {i : ι} {α : ℝ} (hα : 0 < α) (hi : 0 < π i) (x : ℝ) :
    gumbelPDFReal (Real.log (π i) / α) α⁻¹ x =
      α * π i * Real.exp (-α * x - π i * Real.exp (-α * x)) := by
  rw [gumbelPDFReal_of_pos (inv_pos.mpr hα), show -((x - Real.log (π i) / α) / α⁻¹) =
    Real.log (π i) + (-α * x) by field_simp [hα.ne']; ring, Real.exp_add, Real.exp_log hi,
    div_inv_eq_mul, show π i * Real.exp (-α * x) * Real.exp (-(π i * Real.exp (-α * x))) * α =
      α * π i * (Real.exp (-α * x) * Real.exp (-(π i * Real.exp (-α * x)))) by ring,
    ← Real.exp_add, sub_eq_add_neg]

/-- Pointwise factorization of the §4.2.1 Gumbel integrand into `btProb π i j` times a Gumbel
density with strength `π i + π j`. -/
theorem cdf_mul_gumbelPDFReal_bt {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) (x : ℝ) :
    cdf (gumbelMeasure (Real.log (π j) / α) α⁻¹) x * gumbelPDFReal (Real.log (π i) / α) α⁻¹ x =
      btProb π i j * gumbelPDFReal (Real.log (π i + π j) / α) α⁻¹ x := by
  have hij : 0 < π i + π j := add_pos hi hj
  rw [cdf_gumbelMeasure_bt hα hj, gumbelPDFReal_bt hα hi, gumbelPDFReal_bt hα hij, btProb_def,
    mul_left_comm _ (α * π i), ← Real.exp_add, show -(π j * Real.exp (-α * x)) +
      (-α * x - π i * Real.exp (-α * x)) = -α * x - (π i + π j) * Real.exp (-α * x) by ring,
    show α * π i = (π i / (π i + π j)) * (α * (π i + π j)) by field_simp [hij.ne'], mul_assoc]

/-- Full-line Gumbel comparison PDF integral (§4.2.1). -/
theorem integral_cdf_gumbelMeasure_mul_pdf {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x, cdf (gumbelMeasure (Real.log (π j) / α) α⁻¹) x *
        gumbelPDFReal (Real.log (π i) / α) α⁻¹ x = btProb π i j := by
  simp_rw [cdf_mul_gumbelPDFReal_bt hα hi hj]
  rw [integral_const_mul, integral_gumbelPDFReal_eq_one (inv_pos.mpr hα), mul_one]

/-- Measure-theoretic integral of `cdf (gumbelMeasure (log (π j) / α) α⁻¹)` against
`gumbelMeasure (log (π i) / α) α⁻¹`. -/
theorem integral_cdf_gumbelMeasure_eq_btProb {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x, cdf (gumbelMeasure (Real.log (π j) / α) α⁻¹) x ∂
        gumbelMeasure (Real.log (π i) / α) α⁻¹ = btProb π i j := by
  rw [integral_gumbelMeasure_eq]; simp_rw [smul_eq_mul, mul_comm (gumbelPDFReal _ _ _)]
  exact integral_cdf_gumbelMeasure_mul_pdf hα hi hj

/-- **Gumbel discriminal process (§4.2.1)** via the logistic difference law:
for independent Gumbel variables with locations `log (π i) / α`, `log (π j) / α` and scale `α⁻¹`,
`P.real {ω | Y ω < X ω} = btProb π i j`. -/
theorem gumbel_discriminal_btProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {π : ι → ℝ} {i j : ι} {α : ℝ} (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j)
    (hXY : IndepFun X Y P) (hX : HasLaw X (gumbelMeasure (Real.log (π i) / α) α⁻¹) P)
    (hY : HasLaw Y (gumbelMeasure (Real.log (π j) / α) α⁻¹) P) :
    P.real {ω | Y ω < X ω} = btProb π i j := by
  have hs : 0 < α⁻¹ := inv_pos.mpr hα
  let _ := isProbabilityMeasure_logisticMeasure hs (Real.log (π i) / α - Real.log (π j) / α)
  rw [show {ω | Y ω < X ω} = {ω | (fun z : ℝ ↦ 0 < z) (X ω - Y ω)} from
      Set.ext fun ω ↦ (sub_pos (a := X ω) (b := Y ω)).symm,
    (hXY.hasLaw_sub_gumbelMeasure hs hX hY).measureReal_eq
      (measurableSet_Ioi : MeasurableSet {x : ℝ | 0 < x}),
    show {x : ℝ | 0 < x} = Set.Ioi 0 from rfl, Measure.measureReal_Ioi_eq_one_sub_cdf _ 0,
    cdf_logisticMeasure_eq hs, show (0 - (Real.log (π i) / α - Real.log (π j) / α)) / α⁻¹ =
      -(Real.log (π i) - Real.log (π j)) by field_simp [hα.ne']; ring,
    Real.sigmoid_neg, sub_sub_cancel, ← btLogProb_eq_sigmoid (fun k ↦ Real.log (π k)) i j,
    btLogProb_log hi hj]

/-- Mean and location identity for §4.2.1: `gumbelMeasure (lam - γ / α) α⁻¹` has mean `lam`, and
`log (exp (α * lam - γ)) / α = lam - γ / α`. -/
theorem gumbel_mean_bt {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    ∫ x, x ∂gumbelMeasure (lam - Real.eulerMascheroniConstant / α) α⁻¹ = lam ∧
      Real.log (Real.exp (α * lam - Real.eulerMascheroniConstant)) / α =
        lam - Real.eulerMascheroniConstant / α :=
  ⟨by rw [integral_id_gumbelMeasure (inv_pos.mpr hα)]; field_simp [hα.ne']; ring,
   by rw [Real.log_exp]; field_simp [hα.ne']⟩

/-- Thurstone additive decomposition `b = λ + ε` for §4.2.1: adding true strength `lam` to a
zero-mean Gumbel error `ε ~ gumbelMeasure (-γ / α) α⁻¹` gives mean `lam`. -/
theorem hasLaw_add_gumbelMeasure_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {α : ℝ} (lam : ℝ)
    (hε : HasLaw ε (gumbelMeasure (-Real.eulerMascheroniConstant / α) α⁻¹) P) :
    HasLaw (fun ω ↦ lam + ε ω) (gumbelMeasure (lam - Real.eulerMascheroniConstant / α) α⁻¹) P := by
  simpa [sub_eq_add_neg, neg_div] using hasLaw_affine_gumbelMeasure (b := 1) one_pos lam hε

/-- Mean-parameterized Gumbel discriminal process (§4.2.1): if `X` and `Y` are independent Gumbel
variables with scale `α⁻¹` and means `lam i`, `lam j`, then
`P.real {ω | Y ω < X ω} = btProb (fun k ↦ Real.exp (α * lam k - γ)) i j`. -/
theorem gumbel_discriminal_btProb_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {lam : ι → ℝ} {i j : ι} {α : ℝ} (hα : 0 < α) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gumbelMeasure (lam i - Real.eulerMascheroniConstant / α) α⁻¹) P)
    (hY : HasLaw Y (gumbelMeasure (lam j - Real.eulerMascheroniConstant / α) α⁻¹) P) :
    P.real {ω | Y ω < X ω} =
      btProb (fun k ↦ Real.exp (α * lam k - Real.eulerMascheroniConstant)) i j := by
  have hm : ∀ k, lam k - Real.eulerMascheroniConstant / α =
      Real.log (Real.exp (α * lam k - Real.eulerMascheroniConstant)) / α :=
    fun k ↦ (gumbel_mean_bt hα (lam k)).2.symm
  rw [hm i] at hX; rw [hm j] at hY
  exact gumbel_discriminal_btProb hα (Real.exp_pos _) (Real.exp_pos _) hXY hX hY

end Gumbel

/-! ### §4.2.2 Weibull distribution -/

section Weibull

variable {ι : Type*}

/-- On `(0, ∞)`, the Weibull CDF equals `1 - Real.exp (-((x / lam i) ^ α))`. -/
theorem cdf_weibullMeasure_bt {lam : ι → ℝ} {i : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < lam i) {x : ℝ} (hx : 0 < x) :
    cdf (weibullMeasure α (lam i)) x = 1 - Real.exp (-((x / lam i) ^ α)) := by
  rw [cdf_weibullMeasure_eq hα hi, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- **Power-map reduction of Weibull to Exponential**: pushing `weibullMeasure α lam` forward by
`x ↦ x ^ α` produces `expMeasure (lam ^ (-α))`. -/
theorem map_rpow_weibullMeasure {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (weibullMeasure α lam).map (fun x ↦ x ^ α) = expMeasure (lam ^ (-α)) := by
  have hr : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam _
  let _ := isProbabilityMeasure_weibullMeasure hα hlam
  let _ : IsProbabilityMeasure ((weibullMeasure α lam).map (fun x : ℝ ↦ x ^ α)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.pow_const α).aemeasurable).mpr ‹_›
  let _ := isProbabilityMeasure_expMeasure hr
  apply Measure.eq_of_cdf; ext t
  rw [Measure.cdf_map (weibullMeasure α lam) (fun x ↦ x ^ α)
      (measurable_id.pow_const α).aemeasurable t, cdf_expMeasure_eq hr t]
  by_cases ht : t ≤ 0
  · have hsub : (fun x : ℝ ↦ x ^ α) ⁻¹' Set.Iic t ⊆ Set.Iic 0 := fun x hx ↦ by_contra fun hxpos ↦
      absurd ((Real.rpow_pos_of_pos (lt_of_not_ge hxpos) α).trans_le (hx.trans ht)) (lt_irrefl 0)
    rw [Measure.real, measure_mono_null hsub (weibullMeasure_Iic_zero α lam), ENNReal.toReal_zero]
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; simp
  · have ht0 : 0 < t := lt_of_not_ge ht
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0.le h]
    have hae : ((fun x : ℝ ↦ x ^ α) ⁻¹' Set.Iic t) =ᵐ[weibullMeasure α lam]
        Set.Iic (t ^ α⁻¹) := by
      filter_upwards [ae_pos_weibullMeasure α lam] with x hx
      refine ⟨fun hpow ↦ ?_, fun hle ↦ ?_⟩
      · simpa only [Set.mem_preimage, Set.mem_Iic, ← Real.rpow_mul hx.le,
          mul_inv_cancel₀ hα.ne', Real.rpow_one] using
          Real.rpow_le_rpow (Real.rpow_nonneg hx.le α) hpow (inv_pos.mpr hα).le
      · simpa only [Set.mem_preimage, Set.mem_Iic, ← Real.rpow_mul ht0.le,
          inv_mul_cancel₀ hα.ne', Real.rpow_one] using Real.rpow_le_rpow hx.le hle hα.le
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_weibullMeasure_eq hα hlam (t ^ α⁻¹),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Real.rpow_pos_of_pos ht0 α⁻¹)),
      Real.div_rpow (Real.rpow_nonneg ht0.le α⁻¹) hlam.le, ← Real.rpow_mul ht0.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hlam.le, mul_comm]

private lemma weibull_prefactor {α s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    (α / s) * (x / s) ^ (α - 1) = (α / s ^ α) * x ^ (α - 1) := by
  rw [Real.div_rpow hx.le hs.le, Real.rpow_sub hs, Real.rpow_one]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs α).ne']

/-- Pointwise decomposition of the §4.2.2 Weibull integrand on `(0, ∞)` with combined scale
`lam_c = (lam i * lam j) / (lam i ^ α + lam j ^ α) ^ α⁻¹`. -/
theorem cdf_mul_weibullPDFReal_bt {lam : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < lam i) (hj : 0 < lam j) {x : ℝ} (hx : 0 < x) :
    let lam_c := (lam i * lam j) / (lam i ^ α + lam j ^ α) ^ α⁻¹
    cdf (weibullMeasure α (lam j)) x * weibullPDFReal α (lam i) x =
      weibullPDFReal α (lam i) x -
        btProb (fun k ↦ lam k ^ α) j i * weibullPDFReal α lam_c x := by
  intro lam_c
  have hS : 0 < lam i ^ α + lam j ^ α :=
    add_pos (Real.rpow_pos_of_pos hi α) (Real.rpow_pos_of_pos hj α)
  have hlamc : 0 < lam_c := div_pos (mul_pos hi hj) (Real.rpow_pos_of_pos hS α⁻¹)
  have hlamc_pow : lam_c ^ α = (lam i ^ α * lam j ^ α) / (lam i ^ α + lam j ^ α) := by
    rw [Real.div_rpow (mul_pos hi hj).le (Real.rpow_pos_of_pos hS α⁻¹).le,
      Real.mul_rpow hi.le hj.le, ← Real.rpow_mul hS.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hfrac_c : (x / lam_c) ^ α = (x / lam i) ^ α + (x / lam j) ^ α := by
    rw [Real.div_rpow hx.le hlamc.le, hlamc_pow, Real.div_rpow hx.le hi.le,
      Real.div_rpow hx.le hj.le]
    field_simp [(Real.rpow_pos_of_pos hi α).ne', (Real.rpow_pos_of_pos hj α).ne', hS.ne']; ring
  rw [cdf_weibullMeasure_bt hα hj hx, weibullPDFReal_of_pos hα hi hx,
    weibullPDFReal_of_pos hα hlamc hx, hfrac_c, weibull_prefactor hi hx,
    weibull_prefactor hlamc hx, hlamc_pow, btProb_def, add_comm (lam j ^ α) (lam i ^ α),
    show Real.exp (-((x / lam i) ^ α + (x / lam j) ^ α)) =
      Real.exp (-((x / lam i) ^ α)) * Real.exp (-((x / lam j) ^ α)) by
        rw [← Real.exp_add]; congr 1; ring, sub_mul, one_mul]
  congr 1
  have hbt : (lam j ^ α / (lam i ^ α + lam j ^ α)) *
      (α / (lam i ^ α * lam j ^ α / (lam i ^ α + lam j ^ α)) * x ^ (α - 1)) =
      α / lam i ^ α * x ^ (α - 1) := by
    field_simp [(Real.rpow_pos_of_pos hi α).ne', (Real.rpow_pos_of_pos hj α).ne', hS.ne']
  rw [← hbt]; ring

/-- Weibull comparison PDF integral on `(0, ∞)` (§4.2.2). -/
theorem integral_cdf_weibullMeasure_mul_pdf {lam : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < lam i) (hj : 0 < lam j) :
    ∫ x in Set.Ioi 0, cdf (weibullMeasure α (lam j)) x * weibullPDFReal α (lam i) x =
      btProb (fun k ↦ lam k ^ α) i j := by
  let lam_c := (lam i * lam j) / (lam i ^ α + lam j ^ α) ^ α⁻¹
  have hS : 0 < lam i ^ α + lam j ^ α :=
    add_pos (Real.rpow_pos_of_pos hi α) (Real.rpow_pos_of_pos hj α)
  have hlamc : 0 < lam_c := div_pos (mul_pos hi hj) (Real.rpow_pos_of_pos hS α⁻¹)
  have hval : ∀ {s : ℝ}, 0 < s → ∫ x in Set.Ioi 0, weibullPDFReal α s x = 1 := fun {s} hs ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ weibullPDFReal_of_nonpos (not_lt.mp hx) α s), integral_weibullPDFReal hα hs]
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ cdf_mul_weibullPDFReal_bt hα hi hj hx,
    integral_sub (integrable_weibullPDFReal α (lam i)).integrableOn
      ((integrable_weibullPDFReal α lam_c).integrableOn.const_mul
        (btProb (fun k ↦ lam k ^ α) j i)),
    integral_const_mul, hval hi, hval hlamc, mul_one]
  exact btProb_one_sub (by linarith [hS] : lam j ^ α + lam i ^ α ≠ 0)

/-- Measure-theoretic integral of `cdf (weibullMeasure α (lam j))` against
`weibullMeasure α (lam i)`. -/
theorem integral_cdf_weibullMeasure_eq_btProb {lam : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < lam i) (hj : 0 < lam j) :
    ∫ x, cdf (weibullMeasure α (lam j)) x ∂weibullMeasure α (lam i) =
      btProb (fun k ↦ lam k ^ α) i j := by
  rw [integral_weibullMeasure_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
      fun x hx ↦ by simp [weibullPDFReal_of_nonpos (not_lt.mp hx) α (lam i)]]
  simp_rw [smul_eq_mul, mul_comm (weibullPDFReal _ _ _)]
  exact integral_cdf_weibullMeasure_mul_pdf hα hi hj

/-- **Weibull discriminal process (§4.2.2)** via reduction to the exponential case:
for independent Weibull random variables with common shape `α > 0` and scales `lam i`, `lam j`,
`P.real {ω | Y ω < X ω} = btProb (fun k ↦ lam k ^ α) i j`. -/
theorem weibull_discriminal_btProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {lam : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < lam i) (hj : 0 < lam j) (hXY : IndepFun X Y P)
    (hX : HasLaw X (weibullMeasure α (lam i)) P) (hY : HasLaw Y (weibullMeasure α (lam j)) P) :
    P.real {ω | Y ω < X ω} = btProb (fun k ↦ lam k ^ α) i j := by
  let _ := isProbabilityMeasure_weibullMeasure hα hi
  let _ := isProbabilityMeasure_weibullMeasure hα hj
  let _ := hX.isProbabilityMeasure
  have hlaw_pow : ∀ {k : ι}, 0 < lam k →
      HasLaw (fun x : ℝ ↦ x ^ α) (expMeasure ((lam k ^ α)⁻¹)) (weibullMeasure α (lam k)) :=
    fun hk ↦ ⟨(measurable_id.pow_const α).aemeasurable,
      by rw [map_rpow_weibullMeasure hα hk, Real.rpow_neg hk.le]⟩
  have hmeas_pos : Measurable (fun x : ℝ ↦ 0 < x) := measurable_const.lt measurable_id
  have hae : {ω | Y ω < X ω} =ᵐ[P] {ω | (Y ω) ^ α < (X ω) ^ α} := by
    filter_upwards [(hX.ae_iff hmeas_pos).mpr (ae_pos_weibullMeasure α (lam i)),
      (hY.ae_iff hmeas_pos).mpr (ae_pos_weibullMeasure α (lam j))] with ω hXω hYω
    exact (Real.rpow_lt_rpow_iff hYω.le hXω.le hα).symm
  rw [measureReal_congr hae]
  exact exp_discriminal_btProb (Real.rpow_pos_of_pos hi α) (Real.rpow_pos_of_pos hj α)
    (hXY.comp (measurable_id.pow_const α) (measurable_id.pow_const α))
    ((hlaw_pow hi).fun_comp hX) ((hlaw_pow hj).fun_comp hY)

end Weibull

/-! ### §4.2.3 Fréchet distribution -/

section Frechet

variable {ι : Type*}

/-- On `(0, ∞)`, the Fréchet CDF with shape `α` and scale `(π i) ^ α⁻¹` equals
`Real.exp (-(π i * x ^ (-α)))`. -/
theorem cdf_frechetScaleMeasure_bt {π : ι → ℝ} {i : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) {x : ℝ} (hx : 0 < x) :
    cdf (frechetScaleMeasure α ((π i) ^ α⁻¹)) x = Real.exp (-(π i * x ^ (-α))) := by
  have hs : 0 < (π i) ^ α⁻¹ := Real.rpow_pos_of_pos hi α⁻¹
  rw [cdf_frechetScaleMeasure_of_pos hα hs hx, Real.div_rpow hx.le hs.le,
    ← Real.rpow_mul hi.le, show α⁻¹ * -α = -1 by field_simp [hα.ne'], Real.rpow_neg_one,
    div_inv_eq_mul, mul_comm]

/-- Explicit Fréchet density on `(0, ∞)` in the Bradley–Terry parameterization. -/
theorem frechetPDFReal_bt {π : ι → ℝ} {i : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) {x : ℝ} (hx : 0 < x) :
    frechetPDFReal α ((π i) ^ α⁻¹) x =
      α * π i * x ^ (-α - 1) * Real.exp (-(π i * x ^ (-α))) := by
  have hs : 0 < (π i) ^ α⁻¹ := Real.rpow_pos_of_pos hi α⁻¹
  have hs_pow : ((π i) ^ α⁻¹) ^ (-α) = (π i)⁻¹ := by
    rw [← Real.rpow_mul hi.le, show α⁻¹ * -α = -1 by field_simp [hα.ne'], Real.rpow_neg_one]
  rw [frechetPDFReal_of_pos hα hs hx, show (x / (π i) ^ α⁻¹) ^ (-α) = π i * x ^ (-α) by
      rw [Real.div_rpow hx.le hs.le, hs_pow, div_inv_eq_mul, mul_comm],
    show (α / (π i) ^ α⁻¹) * (x / (π i) ^ α⁻¹) ^ (-α - 1) = α * π i * x ^ (-α - 1) by
      rw [Real.div_rpow hx.le hs.le, Real.rpow_sub hs, Real.rpow_one, hs_pow]
      field_simp [hs.ne', hi.ne']]

/-- Pointwise factorization of the §4.2.3 Fréchet integrand into `btProb π i j` times a Fréchet
density with strength `π i + π j`. -/
theorem cdf_mul_frechetPDFReal_bt {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) (x : ℝ) :
    cdf (frechetScaleMeasure α ((π j) ^ α⁻¹)) x * frechetPDFReal α ((π i) ^ α⁻¹) x =
      btProb π i j * frechetPDFReal α ((π i + π j) ^ α⁻¹) x := by
  by_cases hx : x ≤ 0
  · rw [frechetPDFReal_of_nonpos hx, frechetPDFReal_of_nonpos hx, mul_zero, mul_zero]
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hij : 0 < π i + π j := add_pos hi hj
    rw [cdf_frechetScaleMeasure_bt hα hj hx0, frechetPDFReal_bt hα hi hx0,
      frechetPDFReal_bt hα hij hx0, btProb_def, mul_left_comm _ (α * π i * x ^ (-α - 1)),
      ← Real.exp_add, show -(π j * x ^ (-α)) + -(π i * x ^ (-α)) =
        -((π i + π j) * x ^ (-α)) by ring, show α * π i * x ^ (-α - 1) =
        (π i / (π i + π j)) * (α * (π i + π j) * x ^ (-α - 1)) by field_simp [hij.ne'],
      mul_assoc]

/-- Fréchet comparison PDF integral on `(0, ∞)` (§4.2.3). -/
theorem integral_cdf_frechetScaleMeasure_mul_pdf {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x in Set.Ioi 0, cdf (frechetScaleMeasure α ((π j) ^ α⁻¹)) x *
        frechetPDFReal α ((π i) ^ α⁻¹) x = btProb π i j := by
  have hs : 0 < (π i + π j) ^ α⁻¹ := Real.rpow_pos_of_pos (add_pos hi hj) α⁻¹
  simp_rw [cdf_mul_frechetPDFReal_bt hα hi hj]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ frechetPDFReal_of_nonpos (not_lt.mp hx) α _),
    integral_frechetPDFReal hα hs, mul_one]

/-- Measure-theoretic integral of `cdf (frechetScaleMeasure α ((π j) ^ α⁻¹))` against
`frechetScaleMeasure α ((π i) ^ α⁻¹)`. -/
theorem integral_cdf_frechetScaleMeasure_eq_btProb {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) :
    ∫ x, cdf (frechetScaleMeasure α ((π j) ^ α⁻¹)) x ∂
        frechetScaleMeasure α ((π i) ^ α⁻¹) = btProb π i j := by
  rw [integral_frechetScaleMeasure_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
      fun x hx ↦ by simp [frechetPDFReal_of_nonpos (not_lt.mp hx) α _]]
  simp_rw [smul_eq_mul, mul_comm (frechetPDFReal _ _ _)]
  exact integral_cdf_frechetScaleMeasure_mul_pdf hα hi hj

/-- **Fréchet discriminal process (§4.2.3)** via reciprocal-Weibull reduction:
for independent Fréchet random variables with shape `α > 0` and scales `(π i) ^ α⁻¹`,
`(π j) ^ α⁻¹`, `P.real {ω | Y ω < X ω} = btProb π i j`. -/
theorem frechet_discriminal_btProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {π : ι → ℝ} {i j : ι} {α : ℝ}
    (hα : 0 < α) (hi : 0 < π i) (hj : 0 < π j) (hXY : IndepFun X Y P)
    (hX : HasLaw X (frechetScaleMeasure α ((π i) ^ α⁻¹)) P)
    (hY : HasLaw Y (frechetScaleMeasure α ((π j) ^ α⁻¹)) P) :
    P.real {ω | Y ω < X ω} = btProb π i j := by
  have hsi : 0 < (π i) ^ α⁻¹ := Real.rpow_pos_of_pos hi α⁻¹
  have hsj : 0 < (π j) ^ α⁻¹ := Real.rpow_pos_of_pos hj α⁻¹
  let _ := isProbabilityMeasure_frechetScaleMeasure hα hsi
  let _ := isProbabilityMeasure_frechetScaleMeasure hα hsj
  let _ := hX.isProbabilityMeasure
  have hlaw_inv : ∀ {s : ℝ}, 0 < s →
      HasLaw (fun x : ℝ ↦ x⁻¹) (weibullMeasure α s⁻¹) (frechetScaleMeasure α s) :=
    fun hs ↦ ⟨measurable_inv.aemeasurable, by
      rw [frechetScaleMeasure_eq_map_inv_weibullMeasure hα hs,
        Measure.map_map measurable_inv measurable_inv]; simp⟩
  have hXY_inv : IndepFun (fun ω ↦ (Y ω)⁻¹) (fun ω ↦ (X ω)⁻¹) P :=
    hXY.symm.comp measurable_inv measurable_inv
  have hmeas_pos : Measurable (fun x : ℝ ↦ 0 < x) := measurable_const.lt measurable_id
  have hae : {ω | Y ω < X ω} =ᵐ[P] {ω | (X ω)⁻¹ < (Y ω)⁻¹} := by
    filter_upwards [(hX.ae_iff hmeas_pos).mpr (ae_pos_frechetScaleMeasure α ((π i) ^ α⁻¹)),
      (hY.ae_iff hmeas_pos).mpr (ae_pos_frechetScaleMeasure α ((π j) ^ α⁻¹))] with ω hXω hYω
    exact (inv_lt_inv₀ hXω hYω).symm
  have hpow : ∀ {k : ι}, 0 < π k → (((π k) ^ α⁻¹)⁻¹) ^ α = (π k)⁻¹ := fun hk ↦ by
    rw [Real.inv_rpow (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one]
  rw [measureReal_congr hae,
    weibull_discriminal_btProb hα (inv_pos.mpr hsj) (inv_pos.mpr hsi) hXY_inv
      ((hlaw_inv hsj).fun_comp hY) ((hlaw_inv hsi).fun_comp hX),
    btProb_def, btProb_def, hpow hi, hpow hj]
  field_simp [hi.ne', hj.ne', (add_pos hi hj).ne']

end Frechet

end Papers.arxiv_2312_13619
