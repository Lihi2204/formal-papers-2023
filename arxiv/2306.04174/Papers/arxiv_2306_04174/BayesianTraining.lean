module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.InvStepWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_04174.Defs

import PaperLib.MeasureTheory.Integral.Interchangeability

/-!
# Bayesian Interpretation of End-to-End Learning SGD

Formalization of Bayesian interchangeability, generalized-dataset remarks, parametric objective
smoothness, End-to-End Learning SGD convergence, Markov tail consequences, decomposability
remarks, and finite-observation-space equivalence from Rychener, Kuhn, and Sutter, *End-to-End
Learning for Stochastic Optimization: A Bayesian Perspective* (`arXiv:2306.04174`).

## Main declarations

* `Papers.arxiv_2306_04174.interchangeability_sp_static`,
  `Papers.arxiv_2306_04174.interchangeability_sp_static_univ`,
  `Papers.arxiv_2306_04174.exists_measurable_posterior_bayes_action_of_isCompact`,
  `Papers.arxiv_2306_04174.sInf_staticExpectedLoss_eq_integral_sInf_posterior`,
  `Papers.arxiv_2306_04174.interchangeability_null_set_sharpness`.
* `Papers.arxiv_2306_04174.diracProbMeasure`,
  `Papers.arxiv_2306_04174.dirac_generalizedExpectedLoss_eq`,
  `Papers.arxiv_2306_04174.dirac_condExp_generalizedExpectedLoss_ae_eq`,
  `Papers.arxiv_2306_04174.condExp_generalizedExpectedLoss_comp_ae_eq`,
  `Papers.arxiv_2306_04174.integral_generalizedExpectedLoss_eq_parametric`,
  `Papers.arxiv_2306_04174.integral_generalizedExpectedLoss_eq_parametric_of_pointwise`,
  `Papers.arxiv_2306_04174.remark_generalized_grad_unbiased`,
  `Papers.arxiv_2306_04174.remark_generalized_grad_unbiased_of_pointwise`,
  `Papers.arxiv_2306_04174.remark_generalized_non_dirac_witness`.
* `Papers.arxiv_2306_04174.abs_parametricExpectedLoss_le`,
  `Papers.arxiv_2306_04174.hasGradientAt_parametricExpectedLoss`,
  `Papers.arxiv_2306_04174.hasLipschitzGrad_parametricExpectedLoss`.
* `Papers.arxiv_2306_04174.thm_equivalence_algo_1_part_i`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_1_part_i_comap`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_1_part_ii_rate`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_1_part_ii_isBigO`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_1_markov_bound`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_1_tendsto_prob_zero`,
  `Papers.arxiv_2306_04174.alg1GenIterate`, `Papers.arxiv_2306_04174.alg1GenGrad`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_1_generalized_rate`,
  `Papers.arxiv_2306_04174.parametric_eq_static_of_contains_minimizer`,
  `Papers.arxiv_2306_04174.decomposable_contains_bounded_measurable`,
  `Papers.arxiv_2306_04174.decomposable_parametric_eq_static_of_isCompact`.
* `Papers.arxiv_2306_04174.prop_bayesian_discrete_equiv`,
  `Papers.arxiv_2306_04174.prop_bayesian_discrete_posterior_iff`,
  `Papers.arxiv_2306_04174.prop_bayesian_discrete_fin_real`.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`).
* Section 2 (`\eqref{eq:SP}` ↔ `\eqref{eq:SP-static}`, L230–235): `interchangeability_sp_static`,
  `interchangeability_sp_static_univ`, `exists_measurable_posterior_bayes_action_of_isCompact`,
  `sInf_staticExpectedLoss_eq_integral_sInf_posterior`,
  `interchangeability_null_set_sharpness`.
* Remarks 2.1 & 4.1 (`\label{rem:general-training-sets}`,
  L257–264, L415–419): `diracProbMeasure`, `dirac_generalizedExpectedLoss_eq`,
  `dirac_condExp_generalizedExpectedLoss_ae_eq`,
  `condExp_generalizedExpectedLoss_comp_ae_eq`,
  `integral_generalizedExpectedLoss_eq_parametric`,
  `integral_generalizedExpectedLoss_eq_parametric_of_pointwise`,
  `remark_generalized_grad_unbiased`, `remark_generalized_grad_unbiased_of_pointwise`,
  `alg1GenIterate`, `alg1GenGrad`, `thm_equivalence_algo_1_generalized_rate`,
  `remark_generalized_non_dirac_witness`.
* Section 4.2.1 & Appendix B (Theorem 4.3 `\label{thm:equivalence:algo:1}`, L453–479, L914–940):
  `abs_parametricExpectedLoss_le`, `hasGradientAt_parametricExpectedLoss`,
  `hasLipschitzGrad_parametricExpectedLoss`, `thm_equivalence_algo_1_part_i`,
  `thm_equivalence_algo_1_part_i_comap`, `thm_equivalence_algo_1_part_ii_rate`,
  `thm_equivalence_algo_1_part_ii_isBigO`, `thm_equivalence_algo_1_markov_bound`,
  `thm_equivalence_algo_1_tendsto_prob_zero`, `parametric_eq_static_of_contains_minimizer`,
  `decomposable_contains_bounded_measurable`, `decomposable_parametric_eq_static_of_isCompact`.
* Proposition 4.4 (`\label{prop:bayesian-discrete}`, L480–486): `prop_bayesian_discrete_equiv`,
  `prop_bayesian_discrete_posterior_iff`, `prop_bayesian_discrete_fin_real`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_04174

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

/-! ### Interchangeability between posterior and static stochastic programs -/

section Interchangeability

variable {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ}

/-- Interchangeability on a constrained action set `𝒜₀`: a measurable decision rule `mStar`
valued in `𝒜₀` minimizes the static expected loss over all measurable rules into `𝒜₀` if and only
if `mStar (X ω)` minimizes the Bayesian posterior expected loss on `𝒜₀` almost surely. -/
theorem interchangeability_sp_static
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    (hX : Measurable X) (hY : Measurable Y) {𝒜₀ : Set 𝒜} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀)
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) (hmStar_mem : ∀ x, mStar x ∈ 𝒜₀) :
    (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        staticExpectedLoss P X Y ℓ mStar ≤ staticExpectedLoss P X Y ℓ m) ↔
      ∀ᵐ ω ∂P, IsMinOn (posteriorExpectedLoss P X Y ℓ (X ω)) 𝒜₀ (mStar (X ω)) := by
  simp only [staticExpectedLoss_apply, posteriorExpectedLoss_def]
  exact MeasureTheory.forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib hX hY
    hℓ_meas (isBoundedLoss_iff.mp hB).2 hℓ_cont hmStar_meas hmStar_mem

/-- Unconstrained interchangeability over all measurable decision rules `m : 𝒳 → 𝒜`: `mStar`
minimizes the static expected loss if and only if `mStar (X ω)` minimizes the Bayesian posterior
expected loss almost surely. -/
theorem interchangeability_sp_static_univ
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {mStar : 𝒳 → 𝒜} (hmStar_meas : Measurable mStar) :
    (∀ m : 𝒳 → 𝒜, Measurable m →
        staticExpectedLoss P X Y ℓ mStar ≤ staticExpectedLoss P X Y ℓ m) ↔
      ∀ᵐ ω ∂P, IsMinOn (posteriorExpectedLoss P X Y ℓ (X ω)) Set.univ (mStar (X ω)) := by
  simp only [staticExpectedLoss_apply, posteriorExpectedLoss_def]
  exact MeasureTheory.forall_measurable_integral_loss_le_iff_ae_isMinOn_condDistrib_univ hX hY
    hℓ_meas (isBoundedLoss_iff.mp hB).2 hℓ_cont hmStar_meas

/-- Existence of a measurable posterior Bayes action map on a nonempty compact action set `𝒜₀`
solving both the pointwise posterior problem and the static functional expected-loss problem. -/
theorem exists_measurable_posterior_bayes_action_of_isCompact
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    (hX : Measurable X) (hY : Measurable Y) {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty)
    (h𝒜₀_compact : IsCompact 𝒜₀) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀) :
    ∃ mStar : 𝒳 → 𝒜, Measurable mStar ∧ (∀ x, mStar x ∈ 𝒜₀) ∧
      (∀ x, IsMinOn (posteriorExpectedLoss P X Y ℓ x) 𝒜₀ (mStar x)) ∧
      (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        staticExpectedLoss P X Y ℓ mStar ≤ staticExpectedLoss P X Y ℓ m) := by
  simp only [staticExpectedLoss_apply, posteriorExpectedLoss_def]
  exact MeasureTheory.exists_measurable_isMinOn_condDistrib_of_isCompact hX hY h𝒜₀_ne
    h𝒜₀_compact hℓ_meas (isBoundedLoss_iff.mp hB).2 hℓ_cont

/-- Optimal-value equality on a nonempty compact action set `𝒜₀`: the infimum of the static
expected loss over measurable decision maps into `𝒜₀` equals the expectation of the pointwise
infimal posterior expected loss. -/
theorem sInf_staticExpectedLoss_eq_integral_sInf_posterior
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    (hX : Measurable X) (hY : Measurable Y) {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty)
    (h𝒜₀_compact : IsCompact 𝒜₀) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀) :
    sInf ((staticExpectedLoss P X Y ℓ) '' {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀}) =
      ∫ ω, sInf ((posteriorExpectedLoss P X Y ℓ (X ω)) '' 𝒜₀) ∂P := by
  rw [staticExpectedLoss_def, posteriorExpectedLoss_def]
  exact MeasureTheory.sInf_measurable_integral_loss_eq_integral_sInf_condDistrib hX hY h𝒜₀_ne
    h𝒜₀_compact hℓ_meas (isBoundedLoss_iff.mp hB).2 hℓ_cont

end Interchangeability

/-- Sharpness check showing that static-problem optimality does not force pointwise posterior
optimality on observation values of probability zero: taking `P = Measure.dirac ()`, constant
`X _ = false`, bounded continuous loss `ℓ _ a = a ^ 2 / (1 + a ^ 2)`, and `mStar false = 0`,
`mStar true = 1`, the map `mStar` globally minimizes `staticExpectedLoss` while failing to
minimize `posteriorExpectedLoss` at the zero-probability observation `true`. -/
theorem interchangeability_null_set_sharpness :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → Bool := fun _ ↦ false
    let Y : Unit → Unit := fun _ ↦ ()
    let ℓ : Unit → ℝ → ℝ := fun _ a ↦ a ^ 2 / (1 + a ^ 2)
    let mStar : Bool → ℝ := fun b ↦ if b then 1 else 0
    IsBoundedLoss ℓ 1 ∧ StronglyMeasurable (Function.uncurry ℓ) ∧ (∀ y, Continuous (ℓ y)) ∧
      P (X ⁻¹' {true}) = 0 ∧ Measurable mStar ∧
      (∀ m : Bool → ℝ, Measurable m →
        staticExpectedLoss P X Y ℓ mStar ≤ staticExpectedLoss P X Y ℓ m) ∧
      ¬ IsMinOn (posteriorExpectedLoss P X Y ℓ true) Set.univ (mStar true) := by
  intro P X Y ℓ mStar
  have hcont : Continuous (fun a : ℝ ↦ a ^ 2 / (1 + a ^ 2)) :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) fun a ↦ by positivity
  have hB : IsBoundedLoss ℓ 1 := isBoundedLoss_iff.mpr ⟨zero_le_one, fun _ a ↦ by
    rw [abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / (1 + a ^ 2)),
      div_le_one (by positivity : 0 < 1 + a ^ 2)]; linarith⟩
  have hnull : P (X ⁻¹' {true}) = 0 := by
    rw [show X ⁻¹' {true} = ∅ from by ext ⟨⟩; simp [X], measure_empty]
  have hopt : ∀ m : Bool → ℝ, Measurable m →
      staticExpectedLoss P X Y ℓ mStar ≤ staticExpectedLoss P X Y ℓ m := fun m _ ↦ by
    rw [staticExpectedLoss_apply, staticExpectedLoss_apply, integral_dirac, integral_dirac]
    simpa [X, Y, ℓ, mStar] using (by positivity : 0 ≤ (m false) ^ 2 / (1 + (m false) ^ 2))
  have hnotmin : ¬ IsMinOn (posteriorExpectedLoss P X Y ℓ true) Set.univ (mStar true) := by
    intro hmin
    have hle : posteriorExpectedLoss P X Y ℓ true (mStar true) ≤
        posteriorExpectedLoss P X Y ℓ true 0 := hmin (mem_univ 0)
    rw [posteriorExpectedLoss_apply, posteriorExpectedLoss_apply] at hle
    have h1 : ∫ y : Unit, ℓ y (mStar true) ∂(condDistrib Y X P true) = 1 / 2 := by
      simp [ℓ, mStar, integral_const, probReal_univ]; norm_num
    have h0 : ∫ y : Unit, ℓ y 0 ∂(condDistrib Y X P true) = 0 := by simp [ℓ]
    linarith
  exact ⟨hB, (hcont.comp continuous_snd).stronglyMeasurable, fun _ ↦ hcont, hnull,
    measurable_of_countable _, hopt, hnotmin⟩

/-! ### Generalized datasets and unbiased conditional-distribution estimators -/

section GeneralizedDataSets

/-- Dirac probability measure $\delta_y \in \mathcal{P}(\mathcal{Y})$ concentrated at $y$. -/
def diracProbMeasure {𝒴 : Type*} [MeasurableSpace 𝒴] (y : 𝒴) : ProbabilityMeasure 𝒴 :=
  ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩

/-- Unapplied definitional equation for `diracProbMeasure`. -/
theorem diracProbMeasure_def {𝒴 : Type*} [MeasurableSpace 𝒴] :
    (diracProbMeasure (𝒴 := 𝒴)) = fun y ↦ ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩ :=
  by rfl

/-- Underlying measure coercion of `diracProbMeasure`. -/
@[simp]
theorem coe_diracProbMeasure {𝒴 : Type*} [MeasurableSpace 𝒴] (y : 𝒴) :
    ((diracProbMeasure y : ProbabilityMeasure 𝒴) : Measure 𝒴) = Measure.dirac y := by rfl

/-- Evaluating the generalized expected loss at the Dirac measure $\delta_y$ recovers the
pointwise loss $\ell(y, a)$. -/
theorem dirac_generalizedExpectedLoss_eq {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (ℓ : 𝒴 → 𝒜 → ℝ) (y : 𝒴) (a : 𝒜) :
    generalizedExpectedLoss ℓ (diracProbMeasure y) a = ℓ y a := by
  rw [generalizedExpectedLoss_apply, coe_diracProbMeasure, integral_dirac]

/-- Conditional unbiasedness of the Dirac estimator $\widehat{\mathbb{P}} = \delta_Y$: its
conditional expectation given $X$ agrees almost surely with the Bayesian posterior expected loss. -/
theorem dirac_condExp_generalizedExpectedLoss_ae_eq
    {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (a : 𝒜) :
    P[fun ω ↦ generalizedExpectedLoss ℓ (diracProbMeasure (Y ω)) a |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ posteriorExpectedLoss P X Y ℓ (X ω) a := by
  rw [show (fun ω ↦ generalizedExpectedLoss ℓ (diracProbMeasure (Y ω)) a) =
      fun ω ↦ ℓ (Y ω) a from funext fun ω ↦ dirac_generalizedExpectedLoss_eq ℓ (Y ω) a]
  have hf_meas : StronglyMeasurable (fun p : 𝒳 × 𝒴 ↦ ℓ p.2 a) :=
    hℓ_meas.comp_measurable (measurable_snd.prodMk measurable_const)
  have hf_int : Integrable (fun ω ↦ ℓ (Y ω) a) P :=
    Integrable.of_bound (hf_meas.comp_measurable (hX.prodMk hY)).aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 (Y ω) a)
  filter_upwards [ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hf_meas hf_int] with ω hω
  rw [posteriorExpectedLoss_apply]; exact hω

/-- Tower-property reduction for generalized datasets: if the conditional expectation of the
generalized expected loss under $\widehat{\mathbb{P}}$ given $X$ equals the Bayesian posterior
expected loss at $m_w(X)$, then its unconditional expectation equals the parametric expected loss
$\varphi(w)$. -/
theorem integral_generalizedExpectedLoss_eq_parametric
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {m : W → 𝒳 → 𝒜} {w : W} (hm : Measurable (m w)) {Phat : Ω → ProbabilityMeasure 𝒴}
    (hunbiased :
      P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (m w (X ω)) |
          MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ posteriorExpectedLoss P X Y ℓ (X ω) (m w (X ω))) :
    ∫ ω, generalizedExpectedLoss ℓ (Phat ω) (m w (X ω)) ∂P =
      parametricExpectedLoss P X Y ℓ m w := by
  calc
    ∫ ω, generalizedExpectedLoss ℓ (Phat ω) (m w (X ω)) ∂P
        = ∫ ω, P[fun ω' ↦ generalizedExpectedLoss ℓ (Phat ω') (m w (X ω')) |
            MeasurableSpace.comap X inferInstance] ω ∂P := (integral_condExp hX.comap_le).symm
    _ = ∫ ω, posteriorExpectedLoss P X Y ℓ (X ω) (m w (X ω)) ∂P := integral_congr_ae hunbiased
    _ = ∫ ω, ℓ (Y ω) (m w (X ω)) ∂P := by
          simp only [posteriorExpectedLoss_apply]
          exact (MeasureTheory.integral_loss_eq_integral_condDistrib hX hY hℓ_meas
            (isBoundedLoss_iff.mp hB).2 hm).symm
    _ = parametricExpectedLoss P X Y ℓ m w := (parametricExpectedLoss_apply ..).symm

private lemma stronglyMeasurable_generalizedExpectedLoss
    {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {m : W → 𝒳 → 𝒜} {w : W} (hm : Measurable (m w)) :
    StronglyMeasurable
      (fun p : 𝒳 × ProbabilityMeasure 𝒴 ↦ generalizedExpectedLoss ℓ p.2 (m w p.1)) := by
  let κ : Kernel (𝒳 × ProbabilityMeasure 𝒴) 𝒴 :=
    ⟨fun p ↦ (p.2 : Measure 𝒴), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ p.2.prop⟩
  rw [show (fun p : 𝒳 × ProbabilityMeasure 𝒴 ↦ generalizedExpectedLoss ℓ p.2 (m w p.1)) =
        fun x ↦ ∫ y, ℓ y (m w x.1) ∂κ x from
      funext fun p ↦ by rw [generalizedExpectedLoss_apply]; rfl]
  exact MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (hℓ_meas.comp_measurable (measurable_snd.prodMk (hm.comp (measurable_fst.comp measurable_fst))))

private lemma stronglyMeasurable_droCompGrad
    {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace W] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2))) :
    StronglyMeasurable (Function.uncurry
      (fun w (p : 𝒳 × ProbabilityMeasure 𝒴) ↦ droCompGrad gradℓ m Dm w p.1 p.2)) := by
  let κ : Kernel (W × (𝒳 × ProbabilityMeasure 𝒴)) 𝒴 :=
    ⟨fun p ↦ (p.2.2 : Measure 𝒴), measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ p.2.2.prop⟩
  rw [show Function.uncurry
        (fun w (p : 𝒳 × ProbabilityMeasure 𝒴) ↦ droCompGrad gradℓ m Dm w p.1 p.2) =
      fun x ↦ ∫ y, compGrad gradℓ m Dm x.1 x.2.1 y ∂κ x from
    funext fun p ↦ by rw [Function.uncurry_apply_pair, droCompGrad_apply]; rfl]
  exact MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (hcomp_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))

private lemma abs_generalizedExpectedLoss_le {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ) (Q : ProbabilityMeasure 𝒴) (a : 𝒜) :
    |generalizedExpectedLoss ℓ Q a| ≤ B_ℓ := by
  have hle := norm_integral_le_of_norm_le (μ := (Q : Measure 𝒴)) (integrable_const B_ℓ)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 y a)
  rw [Real.norm_eq_abs] at hle; rw [generalizedExpectedLoss_apply]
  simpa [integral_const, probReal_univ] using hle

private lemma abs_generalizedExpectedLoss_sub_le {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜}
    {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    {x : 𝒳} {Q : ProbabilityMeasure 𝒴} {w₁ w₂ : W}
    (h1 : AEStronglyMeasurable (fun y ↦ ℓ y (m w₁ x)) (Q : Measure 𝒴))
    (h2 : AEStronglyMeasurable (fun y ↦ ℓ y (m w₂ x)) (Q : Measure 𝒴)) :
    |generalizedExpectedLoss ℓ Q (m w₁ x) - generalizedExpectedLoss ℓ Q (m w₂ x)| ≤
      (B_m * B_g) * ‖w₁ - w₂‖ := by
  have hint : ∀ {w}, AEStronglyMeasurable (fun y ↦ ℓ y (m w x)) (Q : Measure 𝒴) →
      Integrable (fun y ↦ ℓ y (m w x)) (Q : Measure 𝒴) := fun {w} hw ↦
    (integrable_const B_ℓ).mono' hw (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 y (m w x))
  have hle := norm_integral_le_of_norm_le (μ := (Q : Measure 𝒴))
    (integrable_const ((B_m * B_g) * ‖w₁ - w₂‖))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_comp_loss_sub_le hℓ hm x y w₁ w₂)
  rw [Real.norm_eq_abs] at hle
  rw [generalizedExpectedLoss_apply, generalizedExpectedLoss_apply,
    ← integral_sub (hint h1) (hint h2)]
  simpa [integral_const, probReal_univ] using hle

private def nearestIdx {𝒜 : Type*} [PseudoMetricSpace 𝒜] (d : ℕ → 𝒜) (a : 𝒜) : ℕ → ℕ
  | 0 => 0
  | n + 1 => let j := nearestIdx d a n; if dist a (d (n + 1)) < dist a (d j) then n + 1 else j

private lemma nearestIdx_le {𝒜 : Type*} [PseudoMetricSpace 𝒜] (d : ℕ → 𝒜) (a : 𝒜) (n : ℕ) :
    nearestIdx d a n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => dsimp [nearestIdx]; split_ifs <;> [exact le_rfl; exact ih.trans (Nat.le_succ n)]

private lemma dist_nearestIdx_le {𝒜 : Type*} [PseudoMetricSpace 𝒜] (d : ℕ → 𝒜) (a : 𝒜)
    {n k : ℕ} (hk : k ≤ n) : dist a (d (nearestIdx d a n)) ≤ dist a (d k) := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; exact le_rfl
  | succ n ih =>
    dsimp [nearestIdx]; split_ifs with hlt <;> rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact hlt.le.trans (ih (Nat.lt_succ_iff.mp h))
    · exact le_rfl
    · exact ih (Nat.lt_succ_iff.mp h)
    · exact not_lt.mp hlt

private lemma measurable_nearestIdx {𝒜 : Type*} [MetricSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [BorelSpace 𝒜] (d : ℕ → 𝒜) (n : ℕ) :
    Measurable (fun a ↦ nearestIdx d a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    dsimp [nearestIdx]
    exact Measurable.ite (measurableSet_lt (continuous_id.dist continuous_const).measurable
      (continuous_dist.measurable.comp (measurable_id.prodMk (Measurable.of_discrete.comp ih))))
      measurable_const ih

private lemma tendsto_nearestIdx {𝒜 : Type*} [MetricSpace 𝒜] {d : ℕ → 𝒜} (hd : DenseRange d)
    (a : 𝒜) : Tendsto (fun n ↦ d (nearestIdx d a n)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd a ε hε
  exact ⟨k, fun n hn ↦ by rw [dist_comm]; exact (dist_nearestIdx_le d a hn).trans_lt hk⟩

private lemma condExp_generalizedExpectedLoss_comp_ae_eq_aux
    {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → 𝒳} (hZ : Measurable Z)
    {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {Phat : Ω → ProbabilityMeasure 𝒴} (hPhat : Measurable Phat)
    {F : 𝒳 → 𝒜 → ℝ} (hF_meas : ∀ a, Measurable (fun x ↦ F x a))
    (hF_cont : ∀ x, Continuous (F x)) (hF_bd : ∀ x a, |F x a| ≤ B_ℓ)
    (hunbiased_pt : ∀ a : 𝒜,
      P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) a |
          MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω ↦ F (Z ω) a)
    {g : 𝒳 → 𝒜} (hg : Measurable g) :
    P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (g (Z ω)) |
        MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω ↦ F (Z ω) (g (Z ω)) := by
  rcases isEmpty_or_nonempty 𝒜 with h𝒜 | h𝒜
  · exact Filter.Eventually.of_forall fun ω ↦ (h𝒜.false (g (Z ω))).elim
  have : Nonempty 𝒜 := h𝒜
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq 𝒜
  let mZ : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  let g_n : ℕ → 𝒳 → 𝒜 := fun n x ↦ d (nearestIdx d (g x) n)
  have hg_n : ∀ n, Measurable (g_n n) := fun n ↦
    Measurable.of_discrete.comp ((measurable_nearestIdx d n).comp hg)
  have hgen_int : ∀ {h : 𝒳 → 𝒜}, Measurable h →
      Integrable (fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (h (Z ω))) P := fun {h} hh ↦
    Integrable.of_bound ((stronglyMeasurable_generalizedExpectedLoss (W := Unit) hℓ_meas
      (m := fun _ ↦ h) (w := ()) hh).comp_measurable (hZ.prodMk hPhat)).aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_generalizedExpectedLoss_le hB _ _)
  have hF_sm : ∀ {h : 𝒳 → 𝒜}, Measurable h →
      StronglyMeasurable[mZ] (fun ω ↦ F (Z ω) (h (Z ω))) := fun hh ↦
    (MeasureTheory.measurable_comp_of_continuous hF_meas hF_cont hh).stronglyMeasurable
      |>.comp_measurable (Measurable.of_comap_le le_rfl)
  have hF_int : ∀ {h : 𝒳 → 𝒜}, Measurable h → Integrable (fun ω ↦ F (Z ω) (h (Z ω))) P := fun hh ↦
    Integrable.of_bound ((hF_sm hh).mono hZ.comap_le).aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd _ _)
  have hfn_ae : ∀ n : ℕ, P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (g_n n (Z ω)) | mZ] =ᵐ[P]
      fun ω ↦ F (Z ω) (g_n n (Z ω)) := fun n ↦ by
    let A : ℕ → Set Ω := fun j ↦ Z ⁻¹' ((fun x ↦ nearestIdx d (g x) n) ⁻¹' {j})
    have hA_meas : ∀ j, MeasurableSet[mZ] (A j) := fun j ↦
      ⟨_, ((measurable_nearestIdx d n).comp hg) (measurableSet_singleton j), rfl⟩
    have hsum : ∀ H : Ω → 𝒜 → ℝ, (fun ω ↦ H ω (g_n n (Z ω))) =
        ∑ j ∈ Finset.range (n + 1), (A j).indicator (fun ω ↦ H ω (d j)) := fun H ↦ by
      ext ω; simp only [Finset.sum_apply, g_n]
      rw [Finset.sum_eq_single (nearestIdx d (g (Z ω)) n)]
      · rw [Set.indicator_of_mem (by simp [A])]
      · intro j _ hj; exact Set.indicator_of_notMem (by simp [A, Ne.symm hj]) _
      · intro hm; exact absurd (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (nearestIdx_le d (g (Z ω)) n))) hm
    have hterm : ∀ j ∈ Finset.range (n + 1),
        P[(A j).indicator (fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (d j)) | mZ] =ᵐ[P]
          (A j).indicator (fun ω ↦ F (Z ω) (d j)) := fun j _ ↦ by
      refine (condExp_indicator (m := mZ) (hgen_int (measurable_const (a := d j)))
        (hA_meas j)).trans ?_
      filter_upwards [hunbiased_pt (d j)] with ω hω
      by_cases hm : ω ∈ A j
      · simp only [Set.indicator_of_mem hm]; exact hω
      · simp [Set.indicator_of_notMem hm]
    rw [hsum (fun ω a ↦ generalizedExpectedLoss ℓ (Phat ω) a), hsum (fun ω a ↦ F (Z ω) a)]
    refine (condExp_finsetSum (m := mZ) (s := Finset.range (n + 1))
      (f := fun j ↦ (A j).indicator (fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (d j)))
      (fun j _ ↦ (hgen_int (measurable_const (a := d j))).indicator
        (hZ.comap_le _ (hA_meas j)))).trans ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.range (n + 1))).mpr hterm] with ω hω
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun j hj ↦ hω j hj
  refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le (hgen_int hg)
    (fun s _ _ ↦ (hF_int hg).integrableOn) (fun s hs _ ↦ ?_)
    (hF_sm hg).aestronglyMeasurable).symm
  have heq_n : ∀ n : ℕ, ∫ ω in s, F (Z ω) (g_n n (Z ω)) ∂P =
      ∫ ω in s, generalizedExpectedLoss ℓ (Phat ω) (g_n n (Z ω)) ∂P := fun n ↦ by
    rw [← setIntegral_congr_ae (hZ.comap_le s hs) ((hfn_ae n).mono fun _ h _ ↦ h),
      setIntegral_condExp hZ.comap_le (hgen_int (hg_n n)) hs]
  have htend_F := tendsto_integral_of_dominated_convergence (μ := P.restrict s) (fun _ ↦ B_ℓ)
    (fun n ↦ (hF_int (hg_n n)).aestronglyMeasurable.restrict) (integrable_const B_ℓ)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd _ _)
    (Filter.Eventually.of_forall fun ω ↦
      (hF_cont (Z ω)).continuousAt.tendsto.comp (tendsto_nearestIdx hd (g (Z ω))))
  have htend_gen := tendsto_integral_of_dominated_convergence (μ := P.restrict s) (fun _ ↦ B_ℓ)
    (fun n ↦ (hgen_int (hg_n n)).aestronglyMeasurable.restrict) (integrable_const B_ℓ)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_generalizedExpectedLoss_le hB _ _)
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [generalizedExpectedLoss_apply]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ B_ℓ)
        (fun n ↦ (hℓ_meas.comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (integrable_const B_ℓ) (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 y _)
        (Filter.Eventually.of_forall fun y ↦
          (hℓ_cont y).continuousAt.tendsto.comp (tendsto_nearestIdx hd (g (Z ω)))))
  simp_rw [heq_n] at htend_F
  simp only [← generalizedExpectedLoss_apply] at htend_gen
  exact tendsto_nhds_unique htend_F htend_gen

private lemma posteriorExpectedLoss_meas {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ}
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (a : 𝒜) :
    Measurable (fun x ↦ posteriorExpectedLoss P X Y ℓ x a) := by
  simp only [posteriorExpectedLoss_def]
  exact ((hℓ_meas.comp_measurable (measurable_snd.prodMk measurable_const)).integral_condDistrib
    (Y := Y) (X := X) (μ := P)).measurable

private lemma posteriorExpectedLoss_cont {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [TopologicalSpace 𝒜]
    [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    (x : 𝒳) : Continuous (posteriorExpectedLoss P X Y ℓ x) := by
  simp only [posteriorExpectedLoss_def]
  exact continuousOn_univ.mp (MeasureTheory.continuousOn_integral_condDistrib hℓ_meas
    (isBoundedLoss_iff.mp hB).2 (fun y ↦ (hℓ_cont y).continuousOn) x)

private lemma abs_posteriorExpectedLoss_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ}
    (hB : IsBoundedLoss ℓ B_ℓ) (x : 𝒳) (a : 𝒜) :
    |posteriorExpectedLoss P X Y ℓ x a| ≤ B_ℓ := by
  rw [posteriorExpectedLoss_apply]
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const B_ℓ)
    (Filter.Eventually.of_forall fun y ↦ (isBoundedLoss_iff.mp hB).2 y a)).trans (by simp))

/-- Upgrading Remark 2.1 from fixed actions $a \in \mathcal{A}$ to measurable decision rules
$g(X)$: if $\mathbb{E}[\int_{\mathcal{Y}} \ell(y, a)\, \mathrm{d}\widehat{\mathbb{P}}(y) \mid X] =
\mathbb{E}[\ell(Y, a) \mid X]$ almost surely for every $a \in \mathcal{A}$, then the same
conditional-expectation identity holds after substituting $a = g(X)$ for any measurable
$g : \mathcal{X} \to \mathcal{A}$. -/
theorem condExp_generalizedExpectedLoss_comp_ae_eq
    {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (_hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {Phat : Ω → ProbabilityMeasure 𝒴} (hPhat : Measurable Phat)
    (hunbiased_pt : ∀ a : 𝒜,
      P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) a |
          MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ posteriorExpectedLoss P X Y ℓ (X ω) a)
    {g : 𝒳 → 𝒜} (hg : Measurable g) :
    P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) (g (X ω)) |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ posteriorExpectedLoss P X Y ℓ (X ω) (g (X ω)) :=
  condExp_generalizedExpectedLoss_comp_ae_eq_aux hX hB hℓ_meas hℓ_cont hPhat
    (posteriorExpectedLoss_meas hℓ_meas) (posteriorExpectedLoss_cont hB hℓ_meas hℓ_cont)
    (abs_posteriorExpectedLoss_le hB) hunbiased_pt hg

/-- Remark 2.1 unconditional objective equality directly from pointwise conditional unbiasedness
at all fixed actions $a \in \mathcal{A}$. -/
theorem integral_generalizedExpectedLoss_eq_parametric_of_pointwise
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MetricSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {m : W → 𝒳 → 𝒜} {w : W} (hm : Measurable (m w))
    {Phat : Ω → ProbabilityMeasure 𝒴} (hPhat : Measurable Phat)
    (hunbiased_pt : ∀ a : 𝒜,
      P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) a |
          MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ posteriorExpectedLoss P X Y ℓ (X ω) a) :
    ∫ ω, generalizedExpectedLoss ℓ (Phat ω) (m w (X ω)) ∂P =
      parametricExpectedLoss P X Y ℓ m w :=
  integral_generalizedExpectedLoss_eq_parametric hX hY hB hℓ_meas hm
    (condExp_generalizedExpectedLoss_comp_ae_eq hX hY hB hℓ_meas hℓ_cont hPhat hunbiased_pt hm)

/-- Unbiasedness of generalized-dataset stochastic gradients: when `(Xk, Phatk)` is independent of
`𝒢`, `W_rv` is `𝒢`-measurable, and the generalized expected loss is unbiased for the parametric
objective $\varphi$, the stochastic gradient `droCompGrad gradℓ m Dm (W_rv ω) (Xk ω) (Phatk ω)` has
conditional expectation equal to $\nabla \varphi(W_{\mathrm{rv}})$ almost surely. -/
theorem remark_generalized_grad_unbiased
    {Ω W 𝒳 𝒴 𝒜 : Type*} {𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (h𝒢 : 𝒢 ≤ mΩ) {W_rv : Ω → W} (hW : Measurable[𝒢] W_rv)
    {Xk : Ω → 𝒳} (hXk : Measurable Xk) {Phatk : Ω →
      ProbabilityMeasure 𝒴} (hPhatk : Measurable Phatk)
    (hindep : Indep ((inferInstance : MeasurableSpace (𝒳 × ProbabilityMeasure 𝒴)).comap
      (fun ω ↦ (Xk ω, Phatk ω))) 𝒢 P)
    (hunbiased_int : ∀ w : W,
      ∫ ω, generalizedExpectedLoss ℓ (Phatk ω) (m w (Xk ω)) ∂P =
        parametricExpectedLoss P X Y ℓ m w) :
    P[fun ω ↦ droCompGrad gradℓ m Dm (W_rv ω) (Xk ω) (Phatk ω) | 𝒢] =ᵐ[P]
      fun ω ↦ gradient (parametricExpectedLoss P X Y ℓ m) (W_rv ω) := by
  let ξ : Ω → 𝒳 × ProbabilityMeasure 𝒴 := fun ω ↦ (Xk ω, Phatk ω)
  have hξ : Measurable ξ := hXk.prodMk hPhatk
  have hG_meas := stronglyMeasurable_droCompGrad hcomp_meas
  have hF_sm : ∀ w : W, StronglyMeasurable
      (fun p : 𝒳 × ProbabilityMeasure 𝒴 ↦ generalizedExpectedLoss ℓ p.2 (m w p.1)) := fun w ↦
    stronglyMeasurable_generalizedExpectedLoss hℓ_meas (hm_meas w)
  have hℓ_y : ∀ w x, StronglyMeasurable (fun y : 𝒴 ↦ ℓ y (m w x)) := fun w x ↦
    hℓ_meas.comp_measurable (measurable_id.prodMk measurable_const)
  have hg_y : ∀ w x, StronglyMeasurable (fun y : 𝒴 ↦ compGrad gradℓ m Dm w x y) := fun w x ↦
    hcomp_meas.comp_measurable (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hres := ProbabilityTheory.condExp_hasGradientAt_of_indep
    (F := fun w (p : 𝒳 × ProbabilityMeasure 𝒴) ↦ generalizedExpectedLoss ℓ p.2 (m w p.1))
    (G := fun w (p : 𝒳 × ProbabilityMeasure 𝒴) ↦ droCompGrad gradℓ m Dm w p.1 p.2)
    h𝒢 hW hξ hindep rfl hG_meas
    (Integrable.of_bound
      (hG_meas.comp_measurable ((hW.mono h𝒢 le_rfl).prodMk hξ)).aestronglyMeasurable
      (B_m * B_g) (Filter.Eventually.of_forall fun ω ↦ norm_droCompGrad_le hℓ hm _ _ _))
    (fun w₀ ↦ by
      have : IsFiniteMeasure (P.map ξ) := Measure.isFiniteMeasure_map (μ := P) (f := ξ)
      exact Integrable.of_bound (hF_sm w₀).aestronglyMeasurable B_ℓ
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact abs_generalizedExpectedLoss_le hB p.2 (m w₀ p.1)))
    (fun _ ↦ Filter.Eventually.of_forall fun w ↦ (hF_sm w).aestronglyMeasurable)
    (fun w₀ ↦ Filter.Eventually.of_forall fun p ↦ hasGradientAt_generalizedExpectedLoss hB hℓ hm
      p.1 p.2 w₀ (fun w ↦ (hℓ_y w p.1).aestronglyMeasurable) (hg_y w₀ p.1).aestronglyMeasurable)
    (fun _ ↦ (hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun w₀ ↦ ⟨B_m * B_g, 1, zero_lt_one, Filter.Eventually.of_forall fun p w _ ↦
      abs_generalizedExpectedLoss_sub_le hB hℓ hm
        (hℓ_y w p.1).aestronglyMeasurable (hℓ_y w₀ p.1).aestronglyMeasurable⟩)
  have hobj_eq : (fun w ↦ ∫ p, generalizedExpectedLoss ℓ p.2 (m w p.1) ∂(P.map ξ)) =
      parametricExpectedLoss P X Y ℓ m := by
    ext w; rw [integral_map hξ.aemeasurable (hF_sm w).aestronglyMeasurable]; exact hunbiased_int w
  simpa only [hobj_eq] using hres.2

/-- Remark 4.1 stochastic-gradient unbiasedness derived directly from Remark 2.1's pointwise
conditional unbiasedness assumption on `(Xk, Phatk)` and marginal law equality `P.map Xk = P.map X`,
without taking the parametric expectation identity as a separate hypothesis. -/
theorem remark_generalized_grad_unbiased_of_pointwise
    {Ω W 𝒳 𝒴 𝒜 : Type*} {𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] [SecondCountableTopology 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜}
    {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (h𝒢 : 𝒢 ≤ mΩ) {W_rv : Ω → W} (hW : Measurable[𝒢] W_rv)
    {Xk : Ω → 𝒳} (hXk : Measurable Xk) {Phatk : Ω →
      ProbabilityMeasure 𝒴} (hPhatk : Measurable Phatk)
    (hindep : Indep ((inferInstance : MeasurableSpace (𝒳 × ProbabilityMeasure 𝒴)).comap
      (fun ω ↦ (Xk ω, Phatk ω))) 𝒢 P)
    (hXk_law : P.map Xk = P.map X)
    (hunbiased_pt : ∀ a : 𝒜,
      P[fun ω ↦ generalizedExpectedLoss ℓ (Phatk ω) a |
          MeasurableSpace.comap Xk inferInstance] =ᵐ[P]
        fun ω ↦ posteriorExpectedLoss P X Y ℓ (Xk ω) a) :
    P[fun ω ↦ droCompGrad gradℓ m Dm (W_rv ω) (Xk ω) (Phatk ω) | 𝒢] =ᵐ[P]
      fun ω ↦ gradient (parametricExpectedLoss P X Y ℓ m) (W_rv ω) := by
  have hℓ_cont := continuous_loss_of_isSmoothLoss hℓ
  refine remark_generalized_grad_unbiased hB hℓ hm hℓ_meas hm_meas hcomp_meas h𝒢 hW hXk hPhatk
    hindep fun w ↦ ?_
  have hcomp := condExp_generalizedExpectedLoss_comp_ae_eq_aux hXk hB hℓ_meas hℓ_cont hPhatk
    (posteriorExpectedLoss_meas hℓ_meas) (posteriorExpectedLoss_cont hB hℓ_meas hℓ_cont)
    (abs_posteriorExpectedLoss_le hB) hunbiased_pt (hm_meas w)
  have hpost_meas :=
    MeasureTheory.measurable_comp_of_continuous
      (posteriorExpectedLoss_meas (P := P) (X := X) (Y := Y) hℓ_meas)
      (posteriorExpectedLoss_cont (P := P) (X := X) (Y := Y) hB hℓ_meas hℓ_cont) (hm_meas w)
  calc
    ∫ ω, generalizedExpectedLoss ℓ (Phatk ω) (m w (Xk ω)) ∂P
        = ∫ ω, P[fun ω' ↦ generalizedExpectedLoss ℓ (Phatk ω') (m w (Xk ω')) |
            MeasurableSpace.comap Xk inferInstance] ω ∂P := (integral_condExp hXk.comap_le).symm
    _ = ∫ ω, posteriorExpectedLoss P X Y ℓ (Xk ω) (m w (Xk ω)) ∂P := integral_congr_ae hcomp
    _ = ∫ x, posteriorExpectedLoss P X Y ℓ x (m w x) ∂(P.map Xk) :=
          (integral_map hXk.aemeasurable hpost_meas.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ x, posteriorExpectedLoss P X Y ℓ x (m w x) ∂(P.map X) := by rw [hXk_law]
    _ = ∫ ω, posteriorExpectedLoss P X Y ℓ (X ω) (m w (X ω)) ∂P :=
          integral_map hX.aemeasurable hpost_meas.stronglyMeasurable.aestronglyMeasurable
    _ = parametricExpectedLoss P X Y ℓ m w := by
          rw [parametricExpectedLoss_apply]
          simp only [posteriorExpectedLoss_apply]
          exact (MeasureTheory.integral_loss_eq_integral_condDistrib hX hY hℓ_meas
            (isBoundedLoss_iff.mp hB).2 (hm_meas w)).symm

/-- Non-Dirac generalized-dataset witness satisfying Remark 2.1's pointwise unbiasedness condition:
on `Ω = Bool × Bool` with uniform probability measure and `X = Prod.fst`, `Y = Prod.snd`, the
label-smoothed estimator `Phat (x, y) = (3/4) δ_y + (1/4) δ_{!y}` is everywhere distinct from
`diracProbMeasure (Y ω)`, non-constant, and unbiased for the posterior expected loss under `X`. -/
theorem remark_generalized_non_dirac_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (Y : Ω → Bool) (ℓ : Bool → ℝ → ℝ) (Phat : Ω → ProbabilityMeasure Bool),
      Measurable X ∧ Measurable Y ∧ Measurable Phat ∧
      IsBoundedLoss ℓ 1 ∧ StronglyMeasurable (Function.uncurry ℓ) ∧ (∀ y, Continuous (ℓ y)) ∧
      (∀ ω, Phat ω ≠ diracProbMeasure (Y ω)) ∧ (∃ ω₁ ω₂, Phat ω₁ ≠ Phat ω₂) ∧
      (∀ a : ℝ, P[fun ω ↦ generalizedExpectedLoss ℓ (Phat ω) a |
          MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ posteriorExpectedLoss P X Y ℓ (X ω) a) := by
  let P : Measure (Bool × Bool) := ENNReal.ofReal (1 / 4) • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    change (ENNReal.ofReal (1 / 4) • (Measure.count : Measure (Bool × Bool))) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_prod, Fintype.card_bool,
      show (↑((2 * 2 : ℕ) : ℕ∞) : ENNReal) = ENNReal.ofReal 4 from by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num⟩
  let mkPM : ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q → p + q = 1 → ProbabilityMeasure Bool :=
    fun p q hp hq hpq ↦ ⟨ENNReal.ofReal p • Measure.dirac false +
      ENNReal.ofReal q • Measure.dirac true, ⟨by
        simp [← ENNReal.ofReal_add hp hq, hpq]⟩⟩
  let μF := mkPM (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let μT := mkPM (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  let Phat : Bool × Bool → ProbabilityMeasure Bool := fun p ↦ if p.2 then μT else μF
  let ℓ : Bool → ℝ → ℝ := fun y a ↦ if y then Real.sin a else Real.cos a
  have hB : IsBoundedLoss ℓ 1 := isBoundedLoss_iff.mpr ⟨zero_le_one, fun y a ↦ by
    cases y <;> simp [ℓ, Real.abs_cos_le_one, Real.abs_sin_le_one]⟩
  have hℓ_meas : StronglyMeasurable (Function.uncurry ℓ) :=
    StronglyMeasurable.ite (measurable_fst (measurableSet_singleton true))
      (Real.continuous_sin.comp continuous_snd).stronglyMeasurable
      (Real.continuous_cos.comp continuous_snd).stronglyMeasurable
  have htrue : ∀ p q hp hq hpq, ((mkPM p q hp hq hpq : ProbabilityMeasure Bool) : Measure Bool)
      {true} = ENNReal.ofReal q := fun _ _ _ _ _ ↦ by
    simp [mkPM, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hne_dirac : ∀ ω : Bool × Bool, Phat ω ≠ diracProbMeasure ω.2 := fun ⟨x, y⟩ h ↦ by
    have hv := congrArg (fun Q : ProbabilityMeasure Bool ↦ (Q : Measure Bool) {true}) h
    cases y
    · simp only [Phat, μF, Bool.false_eq_true, ↓reduceIte, htrue, coe_diracProbMeasure,
        Measure.dirac_apply' _ (measurableSet_singleton true), Set.mem_singleton_iff,
        Set.indicator_of_notMem, not_false_eq_true] at hv
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)).ne' hv
    · simp only [Phat, μT, ↓reduceIte, htrue, coe_diracProbMeasure,
        Measure.dirac_apply' _ (measurableSet_singleton true), Set.mem_singleton_iff,
        Set.indicator_of_mem] at hv
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num : (3 / 4 : ℝ) < 1)).ne
        (by simpa using hv)
  have hne_const : Phat (false, false) ≠ Phat (false, true) := fun h ↦ by
    have hv := congrArg (fun Q : ProbabilityMeasure Bool ↦ (Q : Measure Bool) {true}) h
    simp only [Phat, μF, μT, Bool.false_eq_true, ↓reduceIte, htrue] at hv
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
      (by norm_num : (1 / 4 : ℝ) < 3 / 4)).ne hv
  have hgen : ∀ p q hp hq hpq a, generalizedExpectedLoss ℓ (mkPM p q hp hq hpq) a =
      p * ℓ false a + q * ℓ true a := fun p q hp hq hpq a ↦ by
    rw [generalizedExpectedLoss_apply, integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    simp [mkPM, measureReal_def, hp, hq]; ring
  refine ⟨Bool × Bool, inferInstance, P, hP_prob, Prod.fst, Prod.snd, ℓ, Phat,
    measurable_fst, measurable_snd, Measurable.of_discrete, hB, hℓ_meas,
    fun y ↦ by cases y <;> simp [ℓ, Real.continuous_cos, Real.continuous_sin],
    hne_dirac, ⟨(false, false), (false, true), hne_const⟩, fun a ↦ ?_⟩
  have hdirac := dirac_condExp_generalizedExpectedLoss_ae_eq (P := P) measurable_fst measurable_snd
    hB hℓ_meas a
  rw [show (fun ω : Bool × Bool ↦ generalizedExpectedLoss ℓ (diracProbMeasure ω.2) a) =
      fun ω ↦ ℓ ω.2 a from funext fun ω ↦ dirac_generalizedExpectedLoss_eq ℓ ω.2 a] at hdirac
  refine Filter.EventuallyEq.trans ?_ hdirac
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le (Integrable.of_finite)
    (fun s _ _ ↦ (Integrable.of_finite).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp measurable_fst.comap_le (Integrable.of_finite) hs]
  obtain ⟨A, hA, rfl⟩ := hs
  rw [← integral_indicator (measurable_fst hA), ← integral_indicator (measurable_fst hA)]
  simp only [P, integral_fintype (Integrable.of_finite), measureReal_def, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hT : true ∈ A <;> by_cases hF : false ∈ A <;>
    simp [-generalizedExpectedLoss_apply, hT, hF, Phat, μT, μF, hgen] <;> ring

end GeneralizedDataSets

/-! ### Boundedness, gradient interchange, and global smoothness of the parametric objective -/

section ParametricSmoothness

variable {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {m : W → 𝒳 → 𝒜} {B_ℓ : ℝ}

/-- Uniform boundedness of the parametric expected loss `|φ(w)| ≤ B_ℓ` under a probability
measure and bounded loss. -/
theorem abs_parametricExpectedLoss_le [IsProbabilityMeasure P]
    (hB : IsBoundedLoss ℓ B_ℓ) (w : W) :
    |parametricExpectedLoss P X Y ℓ m w| ≤ B_ℓ := by
  have hle := norm_integral_le_of_norm_le (μ := P) (integrable_const B_ℓ)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 (Y ω) (m w (X ω)))
  rw [Real.norm_eq_abs] at hle; rw [parametricExpectedLoss_apply]
  simpa [integral_const, probReal_univ] using hle

variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  {gradℓ : 𝒴 → 𝒜 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}

/-- Differentiation under the expectation for the parametric objective `φ(w) = 𝔼[ℓ(Y, m_w(X))]`:
the gradient at `w` equals `∫ ω, compGrad gradℓ m Dm w (X ω) (Y ω) ∂P`. -/
theorem hasGradientAt_parametricExpectedLoss [IsFiniteMeasure P] (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m) {w : W}
    (hℓ_meas : ∀ w', AEStronglyMeasurable (fun ω ↦ ℓ (Y ω) (m w' (X ω))) P)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ compGrad gradℓ m Dm w (X ω) (Y ω)) P) :
    HasGradientAt (parametricExpectedLoss P X Y ℓ m)
      (∫ ω, compGrad gradℓ m Dm w (X ω) (Y ω) ∂P) w := by
  have hint : Integrable (fun ω ↦ ℓ (Y ω) (m w (X ω))) P :=
    (integrable_const B_ℓ).mono' (hℓ_meas w) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 (Y ω) (m w (X ω)))
  rw [parametricExpectedLoss_def]
  exact (ProbabilityTheory.hasGradientAt_integral_of_lipschitz (P := P)
    (F := fun w' ω ↦ ℓ (Y ω) (m w' (X ω))) (gradF := fun ω ↦ compGrad gradℓ m Dm w (X ω) (Y ω))
    hint (Filter.Eventually.of_forall hℓ_meas)
    (Filter.Eventually.of_forall fun ω ↦ hasGradientAt_comp_loss hℓ hm (X ω) (Y ω) w) hg_meas
    ⟨B_m * B_g, 1, zero_lt_one, Filter.Eventually.of_forall fun ω w' _ ↦
      abs_comp_loss_sub_le hℓ hm (X ω) (Y ω) w' w⟩).2

/-- Global $L$-smoothness of the parametric expected loss `φ = parametricExpectedLoss P X Y ℓ m`
with Lipschitz constant `smoothCompLip B_g L_g B_m L_m` and integral gradient representation. -/
theorem hasLipschitzGrad_parametricExpectedLoss [IsProbabilityMeasure P] (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : ∀ w, AEStronglyMeasurable (fun ω ↦ ℓ (Y ω) (m w (X ω))) P)
    (hg_meas : ∀ w, AEStronglyMeasurable (fun ω ↦ compGrad gradℓ m Dm w (X ω) (Y ω)) P) :
    TauCeti.HasLipschitzGrad (smoothCompLip B_g L_g B_m L_m)
      (parametricExpectedLoss P X Y ℓ m)
      (fun w ↦ ∫ ω, compGrad gradℓ m Dm w (X ω) (Y ω) ∂P) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨smoothCompLip_nonneg (isSmoothLoss_iff.mp hℓ).1 (isSmoothLoss_iff.mp hℓ).2.1
    (isSmoothDecisionMap_iff.mp hm).2.1, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · refine (hasGradientAt_parametricExpectedLoss hB hℓ hm hℓ_meas
      (hg_meas w)).hasFDerivAt.congr_fderiv (by ext v; simp)
  · have hg_int : ∀ w, Integrable (fun ω ↦ compGrad gradℓ m Dm w (X ω) (Y ω)) P := fun w ↦
      Integrable.of_bound (hg_meas w) (B_m * B_g)
        (Filter.Eventually.of_forall fun ω ↦ norm_compGrad_le hℓ hm w (X ω) (Y ω))
    rw [← integral_sub (hg_int w₁) (hg_int w₂)]
    simpa [integral_const, probReal_univ] using
      norm_integral_le_of_norm_le (μ := P) (integrable_const _)
        (Filter.Eventually.of_forall fun ω ↦ norm_compGrad_sub_le hℓ hm (X ω) (Y ω) w₁ w₂)

end ParametricSmoothness

/-! ### Convergence analysis of End-to-End Learning SGD and consequences -/

section BayesianSGDPartI

variable {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒜]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W]
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
  {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
  {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {Yk : ℕ → Ω → 𝒴}

/-- Unbiased stochastic gradient property of the End-to-End Learning SGD update conditional on a
history $\sigma$-algebra `𝒢`: if the iterate `w_k` is `𝒢`-measurable and the fresh sample
`(X_k, Y_k)` is independent of `𝒢` with the same law as `(X, Y)`, then the conditional expectation
of the stochastic gradient given `𝒢` equals `∇φ(w_k)` almost surely. -/
theorem thm_equivalence_algo_1_part_i {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    {k : ℕ} (hXk : Measurable (Xk k)) (hYk : Measurable (Yk k))
    (hXY_law : P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω)))
    (h𝒢 : 𝒢 ≤ mΩ) (hw_meas : Measurable[𝒢] (alg1Iterate gradℓ m Dm η w₀ Xk Yk k))
    (hindep : Indep ((inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
      (fun ω ↦ (Xk k ω, Yk k ω))) 𝒢 P) :
    P[alg1Grad gradℓ m Dm η w₀ Xk Yk k | 𝒢] =ᵐ[P]
      fun ω ↦ gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm η w₀ Xk Yk k ω) := by
  have : IsFiniteMeasure (P.map (fun ω ↦ (X ω, Y ω))) :=
    Measure.isFiniteMeasure_map (μ := P) (f := fun ω ↦ (X ω, Y ω))
  have hF_sm : ∀ w : W, StronglyMeasurable (fun p : 𝒳 × 𝒴 ↦ ℓ p.2 (m w p.1)) := fun w ↦
    hℓ_meas.comp_measurable (measurable_snd.prodMk ((hm_meas w).comp measurable_fst))
  have hG_int : Integrable (fun ω ↦ compGrad gradℓ m Dm
      (alg1Iterate gradℓ m Dm η w₀ Xk Yk k ω) (Xk k ω) (Yk k ω)) P :=
    Integrable.of_bound (hcomp_meas.comp_measurable
      ((hw_meas.mono h𝒢 le_rfl).prodMk (hXk.prodMk hYk))).aestronglyMeasurable (B_m * B_g)
      (Filter.Eventually.of_forall fun ω ↦ norm_compGrad_le hℓ hm _ _ _)
  have hF_int : ∀ w₀' : W,
      Integrable (fun p : 𝒳 × 𝒴 ↦ ℓ p.2 (m w₀' p.1)) (P.map (fun ω ↦ (X ω, Y ω))) := fun w₀' ↦
    Integrable.of_bound (hF_sm w₀').aestronglyMeasurable B_ℓ (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact (isBoundedLoss_iff.mp hB).2 p.2 (m w₀' p.1))
  have hres := ProbabilityTheory.condExp_hasGradientAt_of_indep
    (F := fun w (p : 𝒳 × 𝒴) ↦ ℓ p.2 (m w p.1))
    (G := fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)
    h𝒢 hw_meas (hXk.prodMk hYk) hindep hXY_law hcomp_meas hG_int hF_int
    (fun _ ↦ Filter.Eventually.of_forall fun w ↦ (hF_sm w).aestronglyMeasurable)
    (fun w₀' ↦ Filter.Eventually.of_forall fun p ↦ hasGradientAt_comp_loss hℓ hm p.1 p.2 w₀')
    (fun w₀' ↦ (hcomp_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun w₀' ↦ ⟨B_m * B_g, 1, zero_lt_one, Filter.Eventually.of_forall fun p w _ ↦
      abs_comp_loss_sub_le hℓ hm p.1 p.2 w w₀'⟩)
  have hobj : (fun w ↦ ∫ p, ℓ p.2 (m w p.1) ∂(P.map (fun ω ↦ (X ω, Y ω)))) =
      parametricExpectedLoss P X Y ℓ m := funext fun w ↦ by
    rw [parametricExpectedLoss_apply,
      integral_map (hX.prodMk hY).aemeasurable (hF_sm w).aestronglyMeasurable]
  simpa only [hobj, show alg1Grad gradℓ m Dm η w₀ Xk Yk k = fun ω ↦ compGrad gradℓ m Dm
    (alg1Iterate gradℓ m Dm η w₀ Xk Yk k ω) (Xk k ω) (Yk k ω) from funext fun _ ↦ alg1Grad_apply ..]
    using hres.2

/-- Unbiased stochastic gradient property conditioning directly on the $\sigma$-algebra generated
by the previous iterate `w_k`, matching $\mathbb{E}[g_k \mid w_{k-1}] = \nabla \varphi(w_{k-1})$. -/
theorem thm_equivalence_algo_1_part_i_comap [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    {k : ℕ} (hXk : Measurable (Xk k)) (hYk : Measurable (Yk k))
    (hXY_law : P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω)))
    (hw_meas : Measurable (alg1Iterate gradℓ m Dm η w₀ Xk Yk k))
    (hindep : IndepFun (fun ω ↦ (Xk k ω, Yk k ω)) (alg1Iterate gradℓ m Dm η w₀ Xk Yk k) P) :
    P[alg1Grad gradℓ m Dm η w₀ Xk Yk k |
        MeasurableSpace.comap (alg1Iterate gradℓ m Dm η w₀ Xk Yk k) inferInstance] =ᵐ[P]
      fun ω ↦ gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm η w₀ Xk Yk k ω) :=
  thm_equivalence_algo_1_part_i hX hY hB hℓ hm hℓ_meas hm_meas hcomp_meas hXk hYk hXY_law
    hw_meas.comap_le (Measurable.of_comap_le le_rfl) hindep

end BayesianSGDPartI

private lemma integrable_stopped_grad_sq {Ω W : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {L G : ℝ} {φ : W → ℝ} {gradφ : W → W}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ) (hgrad_bd : ∀ w, ‖gradφ w‖ ≤ G)
    {w : ℕ → Ω → W} (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    {K : ℕ} {R : Ω → Fin K} (hR : Measurable R) :
    Integrable (fun ω ↦ ‖gradφ (w ((R ω : ℕ) + 1) ω)‖ ^ 2) P := by
  have hsum_eq : (fun ω ↦ ‖gradφ (w ((R ω : ℕ) + 1) ω)‖ ^ 2) =
      fun ω ↦ ∑ k : Fin K, ({ω' | R ω' = k}).indicator
        (fun ω' ↦ ‖gradφ (w ((k : ℕ) + 1) ω')‖ ^ 2) ω := by
    ext ω; rw [Finset.sum_eq_single (R ω)]
    · simp
    · intro k _ hk; exact Set.indicator_of_notMem (by simp [Ne.symm hk]) _
    · intro h; exact absurd (Finset.mem_univ (R ω)) h
  have hsm : StronglyMeasurable (fun ω ↦ ‖gradφ (w ((R ω : ℕ) + 1) ω)‖ ^ 2) := by
    rw [hsum_eq]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (((hφ.continuous_grad.comp_stronglyMeasurable
        ((hw_meas ((k : ℕ) + 1)).mono (ℱ.le ((k : ℕ) + 1)))).norm).pow 2).indicator
        (hR (measurableSet_singleton k))
  exact Integrable.of_bound hsm.aestronglyMeasurable (G ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd _) 2)

section BayesianSGDPartII

private lemma parametric_objective_bounds
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m : ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2))) :
    TauCeti.HasLipschitzGrad (smoothCompLip B_g L_g B_m L_m)
      (parametricExpectedLoss P X Y ℓ m) (gradient (parametricExpectedLoss P X Y ℓ m)) ∧
    (∀ w, ‖gradient (parametricExpectedLoss P X Y ℓ m) w‖ ≤ B_m * B_g) ∧
    (∀ w, -B_ℓ ≤ parametricExpectedLoss P X Y ℓ m w ∧
      parametricExpectedLoss P X Y ℓ m w ≤ B_ℓ) := by
  have hℓ_ae : ∀ w, AEStronglyMeasurable (fun ω ↦ ℓ (Y ω) (m w (X ω))) P := fun w ↦
    (hℓ_meas.comp_measurable (hY.prodMk ((hm_meas w).comp hX))).aestronglyMeasurable
  have hg_ae : ∀ w, AEStronglyMeasurable (fun ω ↦ compGrad gradℓ m Dm w (X ω) (Y ω)) P := fun w ↦
    (hcomp_meas.comp_measurable (measurable_const.prodMk (hX.prodMk hY))).aestronglyMeasurable
  have hgrad_eq : gradient (parametricExpectedLoss P X Y ℓ m) =
      fun w ↦ ∫ ω, compGrad gradℓ m Dm w (X ω) (Y ω) ∂P :=
    funext fun w ↦ (hasGradientAt_parametricExpectedLoss hB hℓ hm hℓ_ae (hg_ae w)).gradient
  refine ⟨by rw [hgrad_eq]; exact hasLipschitzGrad_parametricExpectedLoss hB hℓ hm hℓ_ae hg_ae,
    fun w ↦ ?_, fun w ↦ abs_le.mp (abs_parametricExpectedLoss_le hB w)⟩
  rw [hgrad_eq]
  simpa [integral_const, probReal_univ] using
    norm_integral_le_of_norm_le (μ := P) (integrable_const _)
      (Filter.Eventually.of_forall fun ω ↦ norm_compGrad_le hℓ hm w (X ω) (Y ω))

private lemma sgd_step_bounds {Ω W Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {B : ℝ}
    {w₀ : Ω → W} {ξ : ℕ → Ω → Ξ} {G : W → Ξ → W} {w g : ℕ → Ω → W} {η : ℕ → ℝ}
    (hG_sm : StronglyMeasurable (Function.uncurry G)) (hG_bd : ∀ u z, ‖G u z‖ ≤ B)
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k)) (hw0 : w 0 = w₀)
    (hg_def : ∀ k ω, g k ω = G (w k ω) (ξ k ω))
    (hw_succ : ∀ k ω, w (k + 1) ω = w k ω - η k • g k ω) :
    (∀ k, StronglyMeasurable[ℱ k] (w k)) ∧ (∀ k, MemLp (w k) 2 P) ∧
    (∀ k, MemLp (g k) 2 P) ∧ (∀ k, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - η k • g k ω) ∧
    (∀ k, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ B ^ 2) := by
  have hg_eq : ∀ k, g k = (Function.uncurry G) ∘ fun ω ↦ (w k ω, ξ k ω) :=
    fun k ↦ funext fun ω ↦ hg_def k ω
  have hsucc : ∀ k, w (k + 1) = fun ω ↦ w k ω - η k • g k ω := fun k ↦ funext fun ω ↦ hw_succ k ω
  have hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k) := fun k ↦ by
    induction k with
    | zero => simpa only [hw0] using hw₀_meas
    | succ k ih =>
      have hwk := ih.mono (ℱ.mono (Nat.le_succ k))
      rw [hsucc k]
      have hgk : StronglyMeasurable[ℱ (k + 1)] (g k) := by
        rw [hg_eq k]
        exact hG_sm.comp_measurable (hwk.measurable.prodMk (hξ_meas k))
      exact hwk.sub (hgk.const_smul (η k))
  have hg_L2 : ∀ k, MemLp (g k) 2 P := fun k ↦ by
    have hgk_sm : StronglyMeasurable (g k) := by
      rw [hg_eq k]
      exact hG_sm.comp_measurable (((hw_meas k).mono (ℱ.le k)).measurable.prodMk
        ((hξ_meas k).mono (ℱ.le (k + 1)) le_rfl))
    exact MemLp.of_bound hgk_sm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ by rw [hg_def]; exact hG_bd _ _)
  have hw_L2 : ∀ k, MemLp (w k) 2 P := fun k ↦ by
    induction k with
    | zero => simpa only [hw0] using hw₀_L2
    | succ k ih => rw [hsucc k]; exact ih.sub ((hg_L2 k).const_smul (η k))
  have hg_bd : ∀ k, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ B ^ 2 := fun k ↦ by
    have hm_le := condExp_mono (m := ℱ k) ((hg_L2 k).integrable_norm_pow (by norm_num))
      (integrable_const (B ^ 2)) (Filter.Eventually.of_forall fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (by rw [hg_def]; exact hG_bd _ _) 2)
    rwa [condExp_const (ℱ.le k) (B ^ 2)] at hm_le
  exact ⟨hw_meas, hw_L2, hg_L2, fun k ↦ Filter.Eventually.of_forall (hw_succ k), hg_bd⟩

private lemma alg1_sgd_hypotheses
    {Ω W 𝒳 𝒴 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {Yk : ℕ → Ω → 𝒴} {η : ℕ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hYk_meas : ∀ k, Measurable[ℱ (k + 1)] (Yk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
      (fun ω ↦ (Xk k ω, Yk k ω))) (ℱ k) P)
    (hXY_law : ∀ k, P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω))) :
    TauCeti.HasLipschitzGrad (smoothCompLip B_g L_g B_m L_m)
      (parametricExpectedLoss P X Y ℓ m) (gradient (parametricExpectedLoss P X Y ℓ m)) ∧
    (∀ w, ‖gradient (parametricExpectedLoss P X Y ℓ m) w‖ ≤ B_m * B_g) ∧
    (∀ w, -B_ℓ ≤ parametricExpectedLoss P X Y ℓ m w ∧
      parametricExpectedLoss P X Y ℓ m w ≤ B_ℓ) ∧
    (∀ k, StronglyMeasurable[ℱ k] (alg1Iterate gradℓ m Dm η w₀ Xk Yk k)) ∧
    (∀ k, MemLp (alg1Iterate gradℓ m Dm η w₀ Xk Yk k) 2 P) ∧
    (∀ k, MemLp (alg1Grad gradℓ m Dm η w₀ Xk Yk k) 2 P) ∧
    (∀ k, P[alg1Grad gradℓ m Dm η w₀ Xk Yk k | ℱ k] =ᵐ[P]
      fun ω ↦ gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm η w₀ Xk Yk k ω)) ∧
    (∀ k, alg1Iterate gradℓ m Dm η w₀ Xk Yk (k + 1) =ᵐ[P]
      fun ω ↦ alg1Iterate gradℓ m Dm η w₀ Xk Yk k ω -
        η k • alg1Grad gradℓ m Dm η w₀ Xk Yk k ω) ∧
    (∀ k, P[fun ω ↦ ‖alg1Grad gradℓ m Dm η w₀ Xk Yk k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun _ ↦ (B_m * B_g) ^ 2) := by
  obtain ⟨hφ, hgrad_bd, hφ_bd⟩ :=
    parametric_objective_bounds (P := P) hX hY hB hℓ hm hℓ_meas hm_meas hcomp_meas
  obtain ⟨hw_meas, hw_L2, hg_L2, hstep, hg_bd⟩ := sgd_step_bounds (P := P) (ℱ := ℱ)
    (ξ := fun k ω ↦ (Xk k ω, Yk k ω)) (G := fun u (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm u p.1 p.2)
    hcomp_meas (fun u p ↦ norm_compGrad_le hℓ hm u p.1 p.2) hw₀_meas hw₀_L2
    (fun k ↦ (hXk_meas k).prodMk (hYk_meas k)) (alg1Iterate_zero ..)
    (fun k ω ↦ alg1Grad_apply ..) (fun k ω ↦ alg1Iterate_succ ..)
  exact ⟨hφ, hgrad_bd, hφ_bd, hw_meas, hw_L2, hg_L2,
    fun k ↦ thm_equivalence_algo_1_part_i hX hY hB hℓ hm hℓ_meas hm_meas hcomp_meas
      ((hXk_meas k).mono (ℱ.le (k + 1)) le_rfl) ((hYk_meas k).mono (ℱ.le (k + 1)) le_rfl)
      (hXY_law k) (ℱ.le k) (hw_meas k).measurable (hindep_k k), hstep, hg_bd⟩

/-- Explicit $O(1 / \sqrt{K})$ convergence rate for the End-to-End Learning SGD algorithm under
diminishing step sizes $\eta_k = c / \sqrt{k + 1}$ and inverse-step weighted randomized stopping. -/
theorem thm_equivalence_algo_1_part_ii_rate
    {Ω W 𝒳 𝒴 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m c : ℝ}
    {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {Yk : ℕ → Ω → 𝒴} {K : ℕ} {R : Ω → Fin K}
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hYk_meas : ∀ k, Measurable[ℱ (k + 1)] (Yk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
      (fun ω ↦ (Xk k ω, Yk k ω))) (ℱ k) P)
    (hXY_law : ∀ k, P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω)))
    (hK : 1 ≤ K) (hc : 0 < c) (hR : Measurable R)
    (hR_law : P.map R = invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
      (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
        zero_lt_one))))
    (hind_R : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1))
          w₀ Xk Yk ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    ∫ ω, ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm (fun k ↦ c / Real.sqrt ((k : ℝ) + 1))
          w₀ Xk Yk ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
      (3 * ((2 * B_ℓ) / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
        2 * c ^ 2 * (smoothCompLip B_g L_g B_m L_m) ^ 2 * (B_m * B_g) ^ 2)) /
        Real.sqrt K := by
  obtain ⟨hφ, -, hφ_bd, hw_meas, hw_L2, hg_L2, hg_unbiased, hstep, hg_bd⟩ :=
    alg1_sgd_hypotheses (P := P) (ℱ := ℱ) (η := fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) hX hY hB hℓ
      hm hℓ_meas hm_meas hcomp_meas hw₀_meas hw₀_L2 hXk_meas hYk_meas hindep_k hXY_law
  simpa only [sub_neg_eq_add, ← two_mul] using
    ProbabilityTheory.invStepWeighted_randomizedStopping_rate hφ hφ_bd hK hc
      (fun k _ ↦ hw_meas k) (fun k _ ↦ hw_L2 k) (fun k _ ↦ hg_L2 k)
      (fun k _ ↦ hg_unbiased k) (fun k _ ↦ hstep k) (fun k _ ↦ hg_bd k) hR hR_law hind_R

/-- Asymptotic `O(1 / √K)` convergence guarantee for the End-to-End Learning SGD algorithm with
inverse-step weighted randomized stopping. -/
theorem thm_equivalence_algo_1_part_ii_isBigO
    {Ω W 𝒳 𝒴 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m c : ℝ}
    {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {Yk : ℕ → Ω → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hYk_meas : ∀ k, Measurable[ℱ (k + 1)] (Yk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
      (fun ω ↦ (Xk k ω, Yk k ω))) (ℱ k) P)
    (hXY_law : ∀ k, P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω)))
    (hc : 0 < c) (R : ∀ K : ℕ, 1 ≤ K → Ω → Fin K)
    (hR : ∀ K (hK : 1 ≤ K), Measurable (R K hK))
    (hR_law : ∀ K (hK : 1 ≤ K), P.map (R K hK) =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
          zero_lt_one))))
    (hind_R : ∀ K (hK : 1 ≤ K) (k : Fin K), IndepFun (R K hK)
      (fun ω ↦ ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1))
          w₀ Xk Yk ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    (fun K : ℕ ↦ if hK : 1 ≤ K then
        ∫ ω, ‖gradient (parametricExpectedLoss P X Y ℓ m)
          (alg1Iterate gradℓ m Dm (fun k ↦ c / Real.sqrt ((k : ℝ) + 1))
            w₀ Xk Yk ((R K hK ω : ℕ) + 1) ω)‖ ^ 2 ∂P
      else 0)
      =O[atTop] fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K := by
  obtain ⟨hφ, -, hφ_bd, hw_meas, hw_L2, hg_L2, hg_unbiased, hstep, hg_bd⟩ :=
    alg1_sgd_hypotheses (P := P) (ℱ := ℱ) (η := fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) hX hY hB hℓ
      hm hℓ_meas hm_meas hcomp_meas hw₀_meas hw₀_L2 hXk_meas hYk_meas hindep_k hXY_law
  exact ProbabilityTheory.invStepWeighted_randomizedStopping_isBigO hφ hφ_bd hc
    hw_meas hw_L2 hg_L2 hg_unbiased hstep hg_bd R hR hR_law hind_R

/-- Markov high-probability tail bound for the squared gradient norm at the randomly stopped
End-to-End Learning SGD iterate. -/
theorem thm_equivalence_algo_1_markov_bound
    {Ω W 𝒳 𝒴 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m c ε : ℝ}
    {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {Yk : ℕ → Ω → 𝒴} {K : ℕ} {R : Ω → Fin K}
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hYk_meas : ∀ k, Measurable[ℱ (k + 1)] (Yk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
      (fun ω ↦ (Xk k ω, Yk k ω))) (ℱ k) P)
    (hXY_law : ∀ k, P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω)))
    (hK : 1 ≤ K) (hc : 0 < c) (hε : 0 < ε) (hR : Measurable R)
    (hR_law : P.map R = invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
      (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
        zero_lt_one))))
    (hind_R : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1))
          w₀ Xk Yk ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    P.real {ω | ε ≤ ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm (fun k ↦ c / Real.sqrt ((k : ℝ) + 1))
          w₀ Xk Yk ((R ω : ℕ) + 1) ω)‖ ^ 2} ≤
      (3 * ((2 * B_ℓ) / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
        2 * c ^ 2 * (smoothCompLip B_g L_g B_m L_m) ^ 2 * (B_m * B_g) ^ 2)) /
        (ε * Real.sqrt K) := by
  obtain ⟨hφ, hgrad_bd, -, hw_meas, -, -, -, -, -⟩ :=
    alg1_sgd_hypotheses (P := P) (ℱ := ℱ) (η := fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) hX hY hB hℓ
      hm hℓ_meas hm_meas hcomp_meas hw₀_meas hw₀_L2 hXk_meas hYk_meas hindep_k hXY_law
  rw [mul_comm ε (Real.sqrt K), ← div_div, le_div_iff₀' hε]
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_stopped_grad_sq (P := P) (ℱ := ℱ) hφ hgrad_bd hw_meas hR) ε).trans
    (thm_equivalence_algo_1_part_ii_rate hX hY hB hℓ hm hℓ_meas hm_meas hcomp_meas
      hw₀_meas hw₀_L2 hXk_meas hYk_meas hindep_k hXY_law hK hc hR hR_law hind_R)

/-- Convergence in probability to zero of the squared gradient norm at the randomly stopped
End-to-End Learning SGD iterate as the sample horizon $K \to \infty$. -/
theorem thm_equivalence_algo_1_tendsto_prob_zero
    {Ω W 𝒳 𝒴 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒜] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m c ε : ℝ}
    {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {Yk : ℕ → Ω → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hYk_meas : ∀ k, Measurable[ℱ (k + 1)] (Yk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
      (fun ω ↦ (Xk k ω, Yk k ω))) (ℱ k) P)
    (hXY_law : ∀ k, P.map (fun ω ↦ (Xk k ω, Yk k ω)) = P.map (fun ω ↦ (X ω, Y ω)))
    (hc : 0 < c) (hε : 0 < ε) (R : ∀ K : ℕ, 1 ≤ K → Ω → Fin K)
    (hR : ∀ K (hK : 1 ≤ K), Measurable (R K hK))
    (hR_law : ∀ K (hK : 1 ≤ K), P.map (R K hK) =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
          zero_lt_one))))
    (hind_R : ∀ K (hK : 1 ≤ K) (k : Fin K), IndepFun (R K hK)
      (fun ω ↦ ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1))
          w₀ Xk Yk ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    Tendsto (fun K : ℕ ↦ if hK : 1 ≤ K then
        P.real {ω | ε ≤ ‖gradient (parametricExpectedLoss P X Y ℓ m)
          (alg1Iterate gradℓ m Dm (fun k ↦ c / Real.sqrt ((k : ℝ) + 1))
            w₀ Xk Yk ((R K hK ω : ℕ) + 1) ω)‖ ^ 2}
      else 0) atTop (𝓝 0) := by
  let C : ℝ := 3 * ((2 * B_ℓ) / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
    2 * c ^ 2 * (smoothCompLip B_g L_g B_m L_m) ^ 2 * (B_m * B_g) ^ 2)
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩) (by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hε
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))) :
      Tendsto (fun K : ℕ ↦ C / (ε * Real.sqrt K)) atTop (𝓝 0))
  · simp only [hK, ↓reduceDIte]; exact ENNReal.toReal_nonneg
  · simp only [hK, ↓reduceDIte]
    exact thm_equivalence_algo_1_markov_bound hX hY hB hℓ hm hℓ_meas hm_meas hcomp_meas
      hw₀_meas hw₀_L2 hXk_meas hYk_meas hindep_k hXY_law hK hc hε (hR K hK) (hR_law K hK)
      (hind_R K hK)

section Alg1Gen

variable {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
  [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
  (η : ℕ → ℝ) (w₀ : Ω → W) (Xk : ℕ → Ω → 𝒳) (Phatk : ℕ → Ω → ProbabilityMeasure 𝒴)

/-- Iterate sequence $w_0, w_1, \dots$ for Algorithm 1 on a generalized dataset
$\{(X_k, \widehat{\mathbb{P}}_k)\}$ using `droCompGrad` (Remark 4.1). -/
def alg1GenIterate : ℕ → Ω → W
  | 0 => w₀
  | k + 1 => fun ω ↦
      let wk := alg1GenIterate k ω
      wk - η k • droCompGrad gradℓ m Dm wk (Xk k ω) (Phatk k ω)

@[simp]
theorem alg1GenIterate_zero : alg1GenIterate gradℓ m Dm η w₀ Xk Phatk 0 = w₀ := by rfl

/-- Stochastic gradient computed at step $k$ of the generalized-dataset End-to-End Learning SGD
algorithm (Remark 4.1). -/
def alg1GenGrad (k : ℕ) (ω : Ω) : W :=
  droCompGrad gradℓ m Dm (alg1GenIterate gradℓ m Dm η w₀ Xk Phatk k ω) (Xk k ω) (Phatk k ω)

@[simp]
theorem alg1GenGrad_apply (k : ℕ) (ω : Ω) :
    alg1GenGrad gradℓ m Dm η w₀ Xk Phatk k ω =
      droCompGrad gradℓ m Dm (alg1GenIterate gradℓ m Dm η w₀ Xk Phatk k ω) (Xk k ω)
        (Phatk k ω) := by rfl

@[simp]
theorem alg1GenIterate_succ (k : ℕ) (ω : Ω) :
    alg1GenIterate gradℓ m Dm η w₀ Xk Phatk (k + 1) ω =
      alg1GenIterate gradℓ m Dm η w₀ Xk Phatk k ω -
        η k • alg1GenGrad gradℓ m Dm η w₀ Xk Phatk k ω := by rfl

end Alg1Gen

/-- Explicit $O(1 / \sqrt{K})$ convergence rate for generalized-dataset End-to-End Learning SGD
(Remarks 2.1 and 4.1) using `alg1GenIterate` and `alg1GenGrad` under pointwise unbiasedness. -/
theorem thm_equivalence_algo_1_generalized_rate
    {Ω W 𝒳 𝒴 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒜] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] [SecondCountableTopology 𝒜]
    [BorelSpace 𝒜] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜}
    {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m c : ℝ} {w₀ : Ω → W}
    {Xk : ℕ → Ω → 𝒳} {Phatk : ℕ → Ω → ProbabilityMeasure 𝒴} {K : ℕ} {R : Ω → Fin K}
    (hX : Measurable X) (hY : Measurable Y) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hm_meas : ∀ w, Measurable (m w))
    (hcomp_meas : StronglyMeasurable
      (Function.uncurry (fun w (p : 𝒳 × 𝒴) ↦ compGrad gradℓ m Dm w p.1 p.2)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hPhatk_meas : ∀ k, Measurable[ℱ (k + 1)] (Phatk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (𝒳 × ProbabilityMeasure 𝒴)).comap
      (fun ω ↦ (Xk k ω, Phatk k ω))) (ℱ k) P)
    (hXk_law : ∀ k, P.map (Xk k) = P.map X)
    (hunbiased_pt : ∀ k (a : 𝒜),
      P[fun ω ↦ generalizedExpectedLoss ℓ (Phatk k ω) a |
          MeasurableSpace.comap (Xk k) inferInstance] =ᵐ[P]
        fun ω ↦ posteriorExpectedLoss P X Y ℓ (Xk k ω) a)
    (hK : 1 ≤ K) (hc : 0 < c) (hR : Measurable R)
    (hR_law : P.map R = invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
      (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
        zero_lt_one))))
    (hind_R : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1GenIterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1))
          w₀ Xk Phatk ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    ∫ ω, ‖gradient (parametricExpectedLoss P X Y ℓ m)
        (alg1GenIterate gradℓ m Dm (fun k ↦ c / Real.sqrt ((k : ℝ) + 1))
          w₀ Xk Phatk ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
      (3 * ((2 * B_ℓ) / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
        2 * c ^ 2 * (smoothCompLip B_g L_g B_m L_m) ^ 2 * (B_m * B_g) ^ 2)) /
        Real.sqrt K := by
  obtain ⟨hφ, -, hφ_bd⟩ :=
    parametric_objective_bounds (P := P) hX hY hB hℓ hm hℓ_meas hm_meas hcomp_meas
  obtain ⟨hw_meas, hw_L2, hg_L2, hstep, hg_bd⟩ := sgd_step_bounds (P := P) (ℱ := ℱ)
    (ξ := fun k ω ↦ (Xk k ω, Phatk k ω))
    (G := fun u (p : 𝒳 × ProbabilityMeasure 𝒴) ↦ droCompGrad gradℓ m Dm u p.1 p.2)
    (stronglyMeasurable_droCompGrad hcomp_meas) (fun u p ↦ norm_droCompGrad_le hℓ hm u p.1 p.2)
    hw₀_meas hw₀_L2 (fun k ↦ (hXk_meas k).prodMk (hPhatk_meas k)) (alg1GenIterate_zero ..)
    (fun k ω ↦ alg1GenGrad_apply ..) (fun k ω ↦ alg1GenIterate_succ ..)
  simpa only [sub_neg_eq_add, ← two_mul] using
    ProbabilityTheory.invStepWeighted_randomizedStopping_rate hφ hφ_bd hK hc
      (fun k _ ↦ hw_meas k) (fun k _ ↦ hw_L2 k) (fun k _ ↦ hg_L2 k)
      (fun k _ ↦ remark_generalized_grad_unbiased_of_pointwise hX hY hB hℓ hm hℓ_meas hm_meas
        hcomp_meas (ℱ.le k) (hw_meas k).measurable ((hXk_meas k).mono (ℱ.le (k + 1)) le_rfl)
        ((hPhatk_meas k).mono (ℱ.le (k + 1)) le_rfl) (hindep_k k) (hXk_law k) (hunbiased_pt k))
      (fun k _ ↦ hstep k) (fun k _ ↦ hg_bd k) hR hR_law hind_R

end BayesianSGDPartII

/-! ### Decomposability and finite-observation-space equivalence -/

section DecomposabilityAndDiscrete

/-- When a measurable parametric family `m` contains a global minimizer `m wStar` of the static
functional expected loss, the parametric and static problems share the same infimum value and
every parametric minimizer yields a static minimizer. -/
theorem parametric_eq_static_of_contains_minimizer
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {m : W → 𝒳 → 𝒜}
    (hm_meas : ∀ w, Measurable (m w))
    (hcont : ∃ wStar : W, ∀ f : 𝒳 → 𝒜, Measurable f →
      staticExpectedLoss P X Y ℓ (m wStar) ≤ staticExpectedLoss P X Y ℓ f) :
    sInf (Set.range (parametricExpectedLoss P X Y ℓ m)) =
        sInf (staticExpectedLoss P X Y ℓ '' {f : 𝒳 → 𝒜 | Measurable f}) ∧
      ∀ w : W, (∀ w' : W, parametricExpectedLoss P X Y ℓ m w ≤
          parametricExpectedLoss P X Y ℓ m w') →
        ∀ f : 𝒳 → 𝒜, Measurable f →
          staticExpectedLoss P X Y ℓ (m w) ≤ staticExpectedLoss P X Y ℓ f := by
  obtain ⟨wStar, hwStar⟩ := hcont
  let v : ℝ := staticExpectedLoss P X Y ℓ (m wStar)
  have hpeq : ∀ w, parametricExpectedLoss P X Y ℓ m w = staticExpectedLoss P X Y ℓ (m w) :=
    fun w ↦ by rw [parametricExpectedLoss_apply, staticExpectedLoss_apply]
  have hsInf_p : sInf (Set.range (parametricExpectedLoss P X Y ℓ m)) = v := le_antisymm
    (csInf_le ⟨v, by rintro _ ⟨w, rfl⟩; rw [hpeq]; exact hwStar (m w) (hm_meas w)⟩
      ⟨wStar, hpeq wStar⟩)
    (le_csInf ⟨v, ⟨wStar, hpeq wStar⟩⟩ (by
      rintro _ ⟨w, rfl⟩; rw [hpeq]; exact hwStar (m w) (hm_meas w)))
  have hsInf_s : sInf (staticExpectedLoss P X Y ℓ '' {f : 𝒳 → 𝒜 | Measurable f}) = v :=
    le_antisymm (csInf_le ⟨v, by rintro _ ⟨f, hf, rfl⟩; exact hwStar f hf⟩
      ⟨m wStar, hm_meas wStar, rfl⟩)
      (le_csInf ⟨v, ⟨m wStar, hm_meas wStar, rfl⟩⟩ (by rintro _ ⟨f, hf, rfl⟩; exact hwStar f hf))
  refine ⟨hsInf_p.trans hsInf_s.symm, fun w hw f hf ↦ ?_⟩
  rw [← hpeq w]; exact ((hw wStar).trans_eq (hpeq wStar)).trans (hwStar f hf)

/-- Rockafellar–Wets decomposability implies that a nonempty parametric family `m` closed under
measurable piecewise replacement by bounded measurable functions contains every bounded measurable
decision map. -/
theorem decomposable_contains_bounded_measurable
    {W 𝒳 𝒜 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [Bornology 𝒜] [Nonempty W]
    {m : W → 𝒳 → 𝒜}
    (hdec : ∀ (w₀ : W) (B : Set 𝒳), MeasurableSet B →
      ∀ (m₁ : 𝒳 → 𝒜), Measurable m₁ → Bornology.IsBounded (Set.range m₁) →
        ∃ w : W, (∀ x ∈ B, m w x = m w₀ x) ∧ (∀ x ∉ B, m w x = m₁ x))
    {m₁ : 𝒳 → 𝒜} (hm₁ : Measurable m₁) (hbdd : Bornology.IsBounded (Set.range m₁)) :
    m₁ ∈ Set.range m := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨w, -, hw⟩ := hdec w₀ ∅ MeasurableSet.empty m₁ hm₁ hbdd
  exact ⟨w, funext fun x ↦ hw x (notMem_empty x)⟩

/-- When a nonempty compact action set `𝒜₀` dominates the unconstrained posterior loss at every
observation and the measurable parametric family `m` is nonempty and Rockafellar–Wets
decomposable, `m` contains a bounded measurable Bayes-optimal map; consequently the parametric
and static stochastic programs share the same infimum value and every parametric minimizer solves
both the static and almost-sure posterior problems. -/
theorem decomposable_parametric_eq_static_of_isCompact
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MetricSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [BorelSpace 𝒜] [Nonempty W] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ}
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    (hℓ_cont : ∀ y, Continuous (ℓ y)) {𝒜₀ : Set 𝒜} (h𝒜₀_ne : 𝒜₀.Nonempty)
    (h𝒜₀_compact : IsCompact 𝒜₀) (h𝒜₀_dom : ∀ x (a : 𝒜), ∃ a₀ ∈ 𝒜₀,
      posteriorExpectedLoss P X Y ℓ x a₀ ≤ posteriorExpectedLoss P X Y ℓ x a)
    {m : W → 𝒳 → 𝒜} (hm_meas : ∀ w, Measurable (m w))
    (hdec : ∀ (w₀ : W) (B : Set 𝒳), MeasurableSet B →
      ∀ (m₁ : 𝒳 → 𝒜), Measurable m₁ → Bornology.IsBounded (Set.range m₁) →
        ∃ w : W, (∀ x ∈ B, m w x = m w₀ x) ∧ (∀ x ∉ B, m w x = m₁ x)) :
    sInf (Set.range (parametricExpectedLoss P X Y ℓ m)) =
        sInf (staticExpectedLoss P X Y ℓ '' {f : 𝒳 → 𝒜 | Measurable f}) ∧
      (∀ w : W, (∀ w' : W, parametricExpectedLoss P X Y ℓ m w ≤
          parametricExpectedLoss P X Y ℓ m w') →
        (∀ f : 𝒳 → 𝒜, Measurable f →
          staticExpectedLoss P X Y ℓ (m w) ≤ staticExpectedLoss P X Y ℓ f) ∧
        ∀ᵐ ω ∂P, IsMinOn (posteriorExpectedLoss P X Y ℓ (X ω)) Set.univ (m w (X ω))) := by
  obtain ⟨mStar, hmStar_meas, hmStar_mem, hmStar_min, -⟩ :=
    exists_measurable_posterior_bayes_action_of_isCompact (P := P) hX hY h𝒜₀_ne h𝒜₀_compact hB
      hℓ_meas (fun y ↦ (hℓ_cont y).continuousOn)
  have hmStar_static := (interchangeability_sp_static_univ hX hY hB hℓ_meas hℓ_cont
    hmStar_meas).mpr (Filter.Eventually.of_forall fun ω a _ ↦
      let ⟨a₀, ha₀, hle⟩ := h𝒜₀_dom (X ω) a
      (hmStar_min (X ω) ha₀).trans hle)
  obtain ⟨wStar, hwStar⟩ := decomposable_contains_bounded_measurable hdec hmStar_meas
    (h𝒜₀_compact.isBounded.subset (Set.range_subset_iff.mpr hmStar_mem))
  obtain ⟨hsInf, hopt⟩ := parametric_eq_static_of_contains_minimizer hm_meas
    ⟨wStar, by simpa only [hwStar] using hmStar_static⟩
  exact ⟨hsInf, fun w hw ↦ ⟨hopt w hw,
    (interchangeability_sp_static_univ hX hY hB hℓ_meas hℓ_cont (hm_meas w)).mp (hopt w hw)⟩⟩

/-- On a discrete observation space where the parametric family `m` can represent every lookup
table `𝒳 → 𝒜`, the parametric and static problems have identical objective value ranges, equal
infima, and equivalent global minimizers. -/
theorem prop_bayesian_discrete_equiv
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {m : W → 𝒳 → 𝒜}
    (hsurj : ∀ a : 𝒳 → 𝒜, ∃ w : W, ∀ x : 𝒳, m w x = a x) (wStar : W) :
    (Set.range (parametricExpectedLoss P X Y ℓ m) =
        staticExpectedLoss P X Y ℓ '' {f : 𝒳 → 𝒜 | Measurable f}) ∧
      (sInf (Set.range (parametricExpectedLoss P X Y ℓ m)) =
        sInf (staticExpectedLoss P X Y ℓ '' {f : 𝒳 → 𝒜 | Measurable f})) ∧
      ((∀ w : W, parametricExpectedLoss P X Y ℓ m wStar ≤ parametricExpectedLoss P X Y ℓ m w) ↔
        ∀ f : 𝒳 → 𝒜, Measurable f →
          staticExpectedLoss P X Y ℓ (m wStar) ≤ staticExpectedLoss P X Y ℓ f) := by
  have hpeq : ∀ w : W, parametricExpectedLoss P X Y ℓ m w = staticExpectedLoss P X Y ℓ (m w) :=
    fun w ↦ by rw [parametricExpectedLoss_apply, staticExpectedLoss_apply]
  have hrange : Set.range (parametricExpectedLoss P X Y ℓ m) =
      staticExpectedLoss P X Y ℓ '' {f : 𝒳 → 𝒜 | Measurable f} := by
    ext r; constructor
    · rintro ⟨w, rfl⟩; exact ⟨m w, Measurable.of_discrete, (hpeq w).symm⟩
    · rintro ⟨f, _, rfl⟩; obtain ⟨w, hw⟩ := hsurj f; exact ⟨w, by rw [hpeq w, funext hw]⟩
  refine ⟨hrange, congrArg sInf hrange, ⟨fun hopt f _ ↦ ?_, fun hopt w ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hsurj f; rw [← funext hw, ← hpeq wStar, ← hpeq w]; exact hopt w
  · rw [hpeq wStar, hpeq w]; exact hopt (m w) Measurable.of_discrete

/-- On a finite discrete observation space with a lookup-table-expressive parametric family `m`,
a parameter `wStar` globally minimizes the parametric expected loss if and only if `m wStar x`
minimizes the Bayesian posterior expected loss at every observation `x` with positive probability
`P (X ⁻¹' {x}) ≠ 0`. -/
theorem prop_bayesian_discrete_posterior_iff
    {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Finite 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {m : W → 𝒳 → 𝒜} (hsurj : ∀ a : 𝒳 → 𝒜, ∃ w : W, ∀ x : 𝒳, m w x = a x) (wStar : W) :
    (∀ w : W, parametricExpectedLoss P X Y ℓ m wStar ≤ parametricExpectedLoss P X Y ℓ m w) ↔
      ∀ x : 𝒳, P (X ⁻¹' {x}) ≠ 0 →
        IsMinOn (posteriorExpectedLoss P X Y ℓ x) Set.univ (m wStar x) := by
  rw [(prop_bayesian_discrete_equiv (P := P) (X := X) (Y := Y) (ℓ := ℓ) hsurj wStar).2.2,
    interchangeability_sp_static_univ hX hY hB hℓ_meas hℓ_cont Measurable.of_discrete]
  let S : Set 𝒳 := {x : 𝒳 | ¬ IsMinOn (posteriorExpectedLoss P X Y ℓ x) Set.univ (m wStar x)}
  have hset : {ω | ¬ IsMinOn (posteriorExpectedLoss P X Y ℓ (X ω)) Set.univ (m wStar (X ω))} =
      ⋃ x ∈ S, X ⁻¹' {x} := by ext ω; simp [S]
  rw [ae_iff, hset, MeasureTheory.measure_biUnion_null_iff S.to_countable]
  exact ⟨fun h x hx ↦ by_contra fun hnot ↦ hx (h x hnot),
    fun h x hx ↦ by_contra fun hne ↦ hx (h x hne)⟩

/-- Specialization of finite-observation-space equivalence to $\mathcal{X} = \mathrm{Fin}\, n$,
$\mathcal{A} = \mathbb{R}$, and $W = \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`). -/
theorem prop_bayesian_discrete_fin_real {n d : ℕ} {Ω 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin n} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {ℓ : 𝒴 → ℝ → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ)) (hℓ_cont : ∀ y, Continuous (ℓ y))
    {m : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hsurj : ∀ a : Fin n → ℝ, ∃ w : EuclideanSpace ℝ (Fin d), ∀ i : Fin n, m w i = a i)
    (wStar : EuclideanSpace ℝ (Fin d)) :
    (Set.range (parametricExpectedLoss P X Y ℓ m) =
        staticExpectedLoss P X Y ℓ '' {f : Fin n → ℝ | Measurable f}) ∧
      (sInf (Set.range (parametricExpectedLoss P X Y ℓ m)) =
        sInf (staticExpectedLoss P X Y ℓ '' {f : Fin n → ℝ | Measurable f})) ∧
      ((∀ w : EuclideanSpace ℝ (Fin d),
          parametricExpectedLoss P X Y ℓ m wStar ≤ parametricExpectedLoss P X Y ℓ m w) ↔
        ∀ i : Fin n, P (X ⁻¹' {i}) ≠ 0 →
          IsMinOn (posteriorExpectedLoss P X Y ℓ i) Set.univ (m wStar i)) :=
  have heq := prop_bayesian_discrete_equiv (P := P) (X := X) (Y := Y) (ℓ := ℓ) hsurj wStar
  ⟨heq.1, heq.2.1, prop_bayesian_discrete_posterior_iff hX hY hB hℓ_meas hℓ_cont hsurj wStar⟩

end DecomposabilityAndDiscrete

end Papers.arxiv_2306_04174

end
end
