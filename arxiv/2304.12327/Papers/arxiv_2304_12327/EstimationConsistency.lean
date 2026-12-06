module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2304_12327.ProhorovFramework

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Strong Consistency of the Nonparametric Maximum Likelihood Estimator

Formalization of Section 4, Theorem 2 (Kiefer–Wolfowitz strong consistency of the nonparametric
maximum likelihood estimator in the Lévy–Prokhorov metric) of Asserian, Luczak, and Rosen
(`arXiv:2304.12327v1`) under the i.i.d. subject observation setting, proved directly from
Mathlib under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Mixture density and subject law**:
  `Papers.arxiv_2304_12327.mixDensity`, `Papers.arxiv_2304_12327.mixDensity_def`,
  `Papers.arxiv_2304_12327.mixDensity_apply`, `Papers.arxiv_2304_12327.mixDensity_nonneg`,
  `Papers.arxiv_2304_12327.mixDensity_pos`,
  `Papers.arxiv_2304_12327.continuous_mixDensity`,
  `Papers.arxiv_2304_12327.measurable_mixDensity`,
  `Papers.arxiv_2304_12327.subjectLaw`, `Papers.arxiv_2304_12327.subjectLaw_def`,
  `Papers.arxiv_2304_12327.isProbabilityMeasure_subjectLaw`,
  `Papers.arxiv_2304_12327.integral_subjectLaw`,
  `Papers.arxiv_2304_12327.integrable_subjectLaw_iff`.
- **Multivariate CDF identifiability and strict Kullback–Leibler separation**:
  `Papers.arxiv_2304_12327.IsCdfIdentifiable`,
  `Papers.arxiv_2304_12327.isCdfIdentifiable_def`,
  `Papers.arxiv_2304_12327.isCdfIdentifiable_iff`,
  `Papers.arxiv_2304_12327.ae_ne_of_isCdfIdentifiable`,
  `Papers.arxiv_2304_12327.strict_expected_log_ratio_neg`.
- **Kiefer–Wolfowitz local ball supremum and compact exterior cover**:
  `Papers.arxiv_2304_12327.ballSupDensity`,
  `Papers.arxiv_2304_12327.ballSupDensity_def`,
  `Papers.arxiv_2304_12327.ballSupDensity_apply`,
  `Papers.arxiv_2304_12327.mixDensity_le_ballSupDensity`,
  `Papers.arxiv_2304_12327.ballSupDensity_pos`,
  `Papers.arxiv_2304_12327.ballSupDensity_mono`,
  `Papers.arxiv_2304_12327.measurable_ballSupDensity`,
  `Papers.arxiv_2304_12327.tendsto_ballSupDensity_nhdsWithin_zero`,
  `Papers.arxiv_2304_12327.exists_ball_expected_sup_log_ratio_neg`,
  `Papers.arxiv_2304_12327.exists_finite_cover_exterior`.
- **Kiefer–Wolfowitz strong and weak consistency (Section 4, Theorem 2)**:
  `Papers.arxiv_2304_12327.kiefer_wolfowitz_mle_consistency`,
  `Papers.arxiv_2304_12327.kiefer_wolfowitz_measurable_mle_consistency`,
  `Papers.arxiv_2304_12327.witness_kiefer_wolfowitz_consistency`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines
365–383):
- Lines 367–373 (mixture density $\mathcal{L}_i(P; \mathbf{v}) = \int_Q f(\mathbf{v}; \mathbf{q})
  \, dP(\mathbf{q})$ and multivariate CDF identifiability of $P_0$): `mixDensity`, `subjectLaw`,
  `IsCdfIdentifiable`, `ae_ne_of_isCdfIdentifiable`, `strict_expected_log_ratio_neg`.
- Lines 374–377 (Kiefer–Wolfowitz local supremum integrability condition and compact exterior
  covering argument): `ballSupDensity`, `tendsto_ballSupDensity_nhdsWithin_zero`,
  `exists_ball_expected_sup_log_ratio_neg`, `exists_finite_cover_exterior`.
- Lines 367–378 (Section 4, Theorem 2: almost-sure and in-probability convergence
  $\rho(P_{\mathbf{n},m}, P_0) \to 0$ as $m \to \infty$): `kiefer_wolfowitz_mle_consistency`,
  `kiefer_wolfowitz_measurable_mle_consistency`.

## Formalization Notes

See `Papers/arxiv_2304_12327/Errata.lean` (`counterexample_theorem2_non_iid_inconsistency`,
Discrepancy 2): in `main.tex` lines 367–378, subjects $i = 1, \dots, m$ are allowed arbitrary
subject-dependent designs $(n_i, \phi_{0,i}, u_{k,i})$ without i.i.d. stationarity, which admits
an uninformative tail ($u_{0,i} = 0$ for all $i \ge 1$) where every global maximizer remains at
Lévy–Prokhorov distance $1 / 2$ from $P_0$ almost surely. Theorem 2 is formalized here under the
repaired i.i.d. subject setting where observations $Y_0, Y_1, \dots$ share a common design
$(n, \phi_0, u)$ and marginal density `mixDensity f P₀` with respect to a $\sigma$-finite
reference measure $\nu$ on `Fin n → ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Real Topology BoundedContinuousFunction

namespace Papers.arxiv_2304_12327

/-! ### Mixture Likelihood Density and Subject Law -/

section MixtureDensity

/-- The mixture likelihood density `v ↦ ∫ q, f v q ∂(P : Measure Q)` of a parameter distribution
`P : ProbabilityMeasure Q` with respect to a kernel `f : (Fin n → ℝ) → Q → ℝ`. -/
@[expose] def mixDensity {n : ℕ} {Q : Type*} [MeasurableSpace Q] (f : (Fin n → ℝ) → Q → ℝ)
    (P : MeasureTheory.ProbabilityMeasure Q) (v : Fin n → ℝ) : ℝ :=
  ∫ q, f v q ∂(P : MeasureTheory.Measure Q)

/-- Definitional unfolding of `mixDensity`. -/
theorem mixDensity_def {n : ℕ} {Q : Type*} [MeasurableSpace Q] (f : (Fin n → ℝ) → Q → ℝ)
    (P : MeasureTheory.ProbabilityMeasure Q) :
    mixDensity f P = fun v ↦ ∫ q, f v q ∂(P : MeasureTheory.Measure Q) := rfl

/-- Pointwise evaluation of `mixDensity`. -/
@[simp, grind =]
theorem mixDensity_apply {n : ℕ} {Q : Type*} [MeasurableSpace Q] (f : (Fin n → ℝ) → Q → ℝ)
    (P : MeasureTheory.ProbabilityMeasure Q) (v : Fin n → ℝ) :
    mixDensity f P v = ∫ q, f v q ∂(P : MeasureTheory.Measure Q) := rfl

/-- Nonnegativity of `mixDensity` for a nonnegative kernel. -/
theorem mixDensity_nonneg {n : ℕ} {Q : Type*} [MeasurableSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (P : MeasureTheory.ProbabilityMeasure Q) (v : Fin n → ℝ) :
    0 ≤ mixDensity f P v :=
  integral_nonneg fun q ↦ hf_nonneg v q

/-- Strict positivity of `mixDensity` when `Q` is nonempty and compact and `f v` is strictly
positive and continuous. -/
theorem mixDensity_pos {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q] [Nonempty Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_pos : ∀ v q, 0 < f v q) (hf_cont : ∀ v, Continuous (f v))
    (P : MeasureTheory.ProbabilityMeasure Q) (v : Fin n → ℝ) :
    0 < mixDensity f P v := by
  obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hf_cont v).continuousOn
  have hc_pos : 0 < f v q₀ := hf_pos v q₀
  have h_int_const : Integrable (fun _ : Q ↦ f v q₀) (P : Measure Q) := integrable_const _
  have h_int_f : Integrable (f v) (P : Measure Q) :=
    (hf_cont v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : Q, f v q₀ ∂(P : Measure Q) ≤ mixDensity f P v :=
    integral_mono h_int_const h_int_f fun q ↦ hq₀ (mem_univ q)
  have hconst : ∫ _ : Q, f v q₀ ∂(P : Measure Q) = f v q₀ := by
    simp [integral_const, probReal_univ]
  rw [hconst] at hle
  exact hc_pos.trans_le hle

/-- Continuity of `P ↦ mixDensity f P v` on `ProbabilityMeasure Q` when `Q` is compact and
`f v` is continuous. -/
theorem continuous_mixDensity {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_cont : ∀ v, Continuous (f v)) (v : Fin n → ℝ) :
    Continuous (fun P : MeasureTheory.ProbabilityMeasure Q ↦ mixDensity f P v) := by
  let g : BoundedContinuousFunction Q ℝ := BoundedContinuousFunction.mkOfCompact ⟨f v, hf_cont v⟩
  have heq : (fun P : MeasureTheory.ProbabilityMeasure Q ↦ mixDensity f P v) =
      fun P : MeasureTheory.ProbabilityMeasure Q ↦ ∫ q, g q ∂(P : Measure Q) := rfl
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

/-- Second-countability of a compact metric space. -/
private theorem secondCountable_of_compact_metric {Q : Type*} [MetricSpace Q] [CompactSpace Q] :
    SecondCountableTopology Q := by
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set Q)).totallyBounded ε hε
  exact ⟨t, ht_fin.countable, fun x ↦
    let ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    ⟨y, hyt, (Metric.mem_ball.mp hxy).le⟩⟩

/-- Joint measurability of a Carathéodory kernel `f : (Fin n → ℝ) → Q → ℝ` on a compact metric
space `Q`. -/
private theorem measurable_uncurry_kernel {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_cont : ∀ v, Continuous (f v)) (hf_meas : ∀ q, Measurable (fun v ↦ f v q)) :
    Measurable (Function.uncurry f) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric
  have hflip : Measurable (Function.uncurry (flip f)) :=
    measurable_uncurry_of_continuous_of_measurable hf_cont hf_meas
  exact hflip.comp measurable_swap

/-- Measurability of `v ↦ mixDensity f P v` for a Borel probability measure `P` on a compact
metric space `Q`. -/
theorem measurable_mixDensity {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q)) (P : MeasureTheory.ProbabilityMeasure Q) :
    Measurable (mixDensity f P) := by
  have h_joint : Measurable (Function.uncurry f) := measurable_uncurry_kernel hf_cont hf_meas
  have h_lint : Measurable (fun v ↦ ∫⁻ q, ENNReal.ofReal (f v q) ∂(P : Measure Q)) :=
    (Measurable.ennreal_ofReal h_joint).lintegral_prod_right'
  have h_eq : mixDensity f P =
      fun v ↦ (∫⁻ q, ENNReal.ofReal (f v q) ∂(P : Measure Q)).toReal := by
    ext v
    rw [mixDensity_apply, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun q ↦ hf_nonneg v q) (hf_cont v).aestronglyMeasurable]
  rw [h_eq]
  exact h_lint.ennreal_toReal

/-- Combined regularity bundle for a strictly positive Carathéodory kernel `f` and parameter
distribution `P`: pointwise kernel nonnegativity, measurability of `mixDensity f P`, and
pointwise nonnegativity and strict positivity of `mixDensity f P`. -/
private lemma mixDensity_regularity {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_pos : ∀ v q, 0 < f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q)) (P : MeasureTheory.ProbabilityMeasure Q) :
    (∀ v q, 0 ≤ f v q) ∧ Measurable (mixDensity f P) ∧
      (∀ v, 0 ≤ mixDensity f P v) ∧ (∀ v, 0 < mixDensity f P v) := by
  have hf_nonneg : ∀ v q, 0 ≤ f v q := fun v q ↦ (hf_pos v q).le
  exact ⟨hf_nonneg, measurable_mixDensity hf_nonneg hf_cont hf_meas P,
    mixDensity_nonneg hf_nonneg P, mixDensity_pos hf_pos hf_cont P⟩

/-- The subject observation distribution `ν.withDensity (fun v ↦ ENNReal.ofReal (g v))` on
`Fin n → ℝ` induced by density `g` with respect to reference measure `ν`. -/
@[expose] def subjectLaw {n : ℕ} (ν : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  ν.withDensity (fun v ↦ ENNReal.ofReal (g v))

/-- Definitional unfolding of `subjectLaw`. -/
theorem subjectLaw_def {n : ℕ} (ν : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) :
    subjectLaw ν g = ν.withDensity (fun v ↦ ENNReal.ofReal (g v)) := rfl

/-- A nonnegative density `g` integrating to `1` against `ν` induces a probability measure
`subjectLaw ν g`. -/
theorem isProbabilityMeasure_subjectLaw {n : ℕ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg_nonneg : ∀ v, 0 ≤ g v) (hg_norm : ∫ v, g v ∂ν = 1) :
    MeasureTheory.IsProbabilityMeasure (subjectLaw ν g) := by
  refine ⟨?_⟩
  rw [subjectLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hg_int : Integrable g ν := by
    by_contra hnot
    rw [integral_undef hnot] at hg_norm
    norm_num at hg_norm
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg), hg_norm,
    ENNReal.ofReal_one]

/-- Expectation under `subjectLaw ν g` rewrites as a weighted integral against `ν`. -/
theorem integral_subjectLaw {n : ℕ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ v, 0 ≤ g v)
    (h : (Fin n → ℝ) → ℝ) :
    ∫ v, h v ∂(subjectLaw ν g) = ∫ v, g v * h v ∂ν := by
  rw [subjectLaw_def, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nonneg v), smul_eq_mul]

/-- Under `subjectLaw ν g`, `0 < g v` holds almost everywhere for any measurable `g`. -/
private lemma ae_pos_subjectLaw {n : ℕ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) :
    ∀ᵐ v ∂(subjectLaw ν g), 0 < g v := by
  rw [ae_iff]
  have hs : MeasurableSet {v : Fin n → ℝ | g v ≤ 0} := hg_meas measurableSet_Iic
  have hsub : {v : Fin n → ℝ | ¬ (0 < g v)} = {v : Fin n → ℝ | g v ≤ 0} := by
    ext v; simp [not_lt]
  rw [hsub, subjectLaw_def, withDensity_apply _ hs]
  refine (setLIntegral_congr_fun hs (fun v hv ↦ ENNReal.ofReal_of_nonpos hv)).trans ?_
  simp

/-- If `subjectLaw ν g₀` assigns measure `0` to `{v | g₁ v = 0}`, then `g₀ v = 0` for `ν`-a.e. `v`
where `g₁ v = 0`. -/
private lemma ae_eq_zero_of_subjectLaw_eq_zero {n : ℕ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {g₀ g₁ : (Fin n → ℝ) → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nonneg : ∀ v, 0 ≤ g₀ v)
    (hg₁_meas : Measurable g₁)
    (hnull : subjectLaw ν g₀ {v | g₁ v = 0} = 0) :
    ∀ᵐ v ∂ν, g₁ v = 0 → g₀ v = 0 := by
  have hs : MeasurableSet {v : Fin n → ℝ | g₁ v = 0} := hg₁_meas (measurableSet_singleton 0)
  rw [subjectLaw_def, withDensity_apply _ hs] at hnull
  have hae : ∀ᵐ v ∂(ν.restrict {v : Fin n → ℝ | g₁ v = 0}), ENNReal.ofReal (g₀ v) = 0 :=
    (lintegral_eq_zero_iff hg₀_meas.ennreal_ofReal).mp hnull
  filter_upwards [(ae_restrict_iff' hs).mp hae] with v hv hg1
  have hof : ENNReal.ofReal (g₀ v) = 0 := hv hg1
  rw [ENNReal.ofReal_eq_zero] at hof
  exact le_antisymm hof (hg₀_nonneg v)

/-- Integrability under `subjectLaw ν g` is equivalent to `ν`-integrability of `v ↦ g v * h v`. -/
theorem integrable_subjectLaw_iff {n : ℕ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ v, 0 ≤ g v)
    (h : (Fin n → ℝ) → ℝ) :
    Integrable h (subjectLaw ν g) ↔ Integrable (fun v ↦ g v * h v) ν := by
  rw [subjectLaw_def, integrable_withDensity_iff hg_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nonneg v)]
  exact mul_comm _ _

end MixtureDensity

/-! ### Multivariate CDF Identifiability and Strict Kullback–Leibler Separation -/

section IdentifiabilityAndKL

/-- **Multivariate CDF identifiability (`main.tex` lines 368–373)**: `P₀` is identifiable for the
kernel `f` and reference measure `ν` if every distinct parameter distribution `P₁ ≠ P₀` yields a
distinct mixture cumulative distribution function `z ↦ ∫ v in Set.Iic z, mixDensity f P v ∂ν`. -/
@[expose] def IsCdfIdentifiable {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (ν : MeasureTheory.Measure (Fin n → ℝ))
    (P₀ : MeasureTheory.ProbabilityMeasure Q) : Prop :=
  ∀ P₁ : MeasureTheory.ProbabilityMeasure Q, P₁ ≠ P₀ →
    ∃ z : Fin n → ℝ, ∫ v in Set.Iic z, mixDensity f P₁ v ∂ν ≠
      ∫ v in Set.Iic z, mixDensity f P₀ v ∂ν

/-- Definitional unfolding of `IsCdfIdentifiable`. -/
theorem isCdfIdentifiable_def {n : ℕ} {Q : Type*} [MeasurableSpace Q] (f : (Fin n → ℝ) → Q → ℝ)
    (ν : MeasureTheory.Measure (Fin n → ℝ)) (P₀ : MeasureTheory.ProbabilityMeasure Q) :
    IsCdfIdentifiable f ν P₀ =
      (∀ P₁ : MeasureTheory.ProbabilityMeasure Q, P₁ ≠ P₀ →
        ∃ z : Fin n → ℝ, ∫ v in Set.Iic z, mixDensity f P₁ v ∂ν ≠
          ∫ v in Set.Iic z, mixDensity f P₀ v ∂ν) := rfl

/-- Characterization of `IsCdfIdentifiable`. -/
@[simp]
theorem isCdfIdentifiable_iff {n : ℕ} {Q : Type*} [MeasurableSpace Q] (f : (Fin n → ℝ) → Q → ℝ)
    (ν : MeasureTheory.Measure (Fin n → ℝ)) (P₀ : MeasureTheory.ProbabilityMeasure Q) :
    IsCdfIdentifiable f ν P₀ ↔
      ∀ P₁ : MeasureTheory.ProbabilityMeasure Q, P₁ ≠ P₀ →
        ∃ z : Fin n → ℝ, ∫ v in Set.Iic z, mixDensity f P₁ v ∂ν ≠
          ∫ v in Set.Iic z, mixDensity f P₀ v ∂ν := Iff.rfl

/-- Under multivariate CDF identifiability, distinct distributions `P₁ ≠ P₀` cannot have
`ν`-almost-everywhere equal mixture densities. -/
theorem ae_ne_of_isCdfIdentifiable {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    {f : (Fin n → ℝ) → Q → ℝ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {P₀ P₁ : MeasureTheory.ProbabilityMeasure Q}
    (h_id : IsCdfIdentifiable f ν P₀) (h_ne : P₁ ≠ P₀) :
    ¬ (mixDensity f P₁ =ᵐ[ν] mixDensity f P₀) := by
  intro h_ae
  obtain ⟨z, hz⟩ := h_id P₁ h_ne
  exact hz (setIntegral_congr_ae measurableSet_Iic (h_ae.mono fun _ hv _ ↦ hv))

/-- **Strict Kullback–Leibler separation**: for any normalized identifiable nonnegative mixture
model on a compact metric Borel parameter space `Q`, every `P ≠ P₀` whose mixture density is
`subjectLaw ν (mixDensity f P₀)`-almost everywhere positive has strictly negative expected
log-likelihood ratio whenever the log-ratio is integrable. -/
theorem strict_expected_log_ratio_neg {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    {ν : MeasureTheory.Measure (Fin n → ℝ)} {P₀ P : MeasureTheory.ProbabilityMeasure Q}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure Q, ∫ v, mixDensity f P' v ∂ν = 1)
    (h_id : IsCdfIdentifiable f ν P₀) (hP_ne : P ≠ P₀)
    (hg₁_ae_pos : ∀ᵐ v ∂(subjectLaw ν (mixDensity f P₀)), 0 < mixDensity f P v)
    (h_int : Integrable (fun v ↦ Real.log (mixDensity f P v / mixDensity f P₀ v))
      (subjectLaw ν (mixDensity f P₀))) :
    ∫ v, Real.log (mixDensity f P v / mixDensity f P₀ v)
      ∂(subjectLaw ν (mixDensity f P₀)) < 0 := by
  have hg₀_meas : Measurable (mixDensity f P₀) :=
    measurable_mixDensity hf_nonneg hf_cont hf_meas P₀
  have hg₁_meas : Measurable (mixDensity f P) :=
    measurable_mixDensity hf_nonneg hf_cont hf_meas P
  have hg₀_nonneg : ∀ v, 0 ≤ mixDensity f P₀ v := mixDensity_nonneg hf_nonneg P₀
  have hg₁_nonneg : ∀ v, 0 ≤ mixDensity f P v := mixDensity_nonneg hf_nonneg P
  have hg₁_null : subjectLaw ν (mixDensity f P₀) {v | mixDensity f P v = 0} = 0 :=
    measure_mono_null (fun v hv ↦ by simp only [Set.mem_ofPred_eq] at hv ⊢; linarith)
      (ae_iff.mp hg₁_ae_pos)
  have h_zero_imp : ∀ᵐ v ∂ν, mixDensity f P v = 0 → mixDensity f P₀ v = 0 :=
    ae_eq_zero_of_subjectLaw_eq_zero hg₀_meas hg₀_nonneg hg₁_meas hg₁_null
  have hg₀_int : Integrable (mixDensity f P₀) ν := by
    by_contra hnot
    have h0 := h_norm P₀
    rw [integral_undef hnot] at h0
    norm_num at h0
  have hg₁_int : Integrable (mixDensity f P) ν := by
    by_contra hnot
    have h0 := h_norm P
    rw [integral_undef hnot] at h0
    norm_num at h0
  have h_prod_int : Integrable
      (fun v ↦ mixDensity f P₀ v * Real.log (mixDensity f P v / mixDensity f P₀ v)) ν :=
    (integrable_subjectLaw_iff hg₀_meas hg₀_nonneg _).mp h_int
  let gap : (Fin n → ℝ) → ℝ := fun v ↦
    (mixDensity f P v - mixDensity f P₀ v) -
      mixDensity f P₀ v * Real.log (mixDensity f P v / mixDensity f P₀ v)
  have hgap_nonneg : ∀ᵐ v ∂ν, 0 ≤ gap v := by
    filter_upwards [h_zero_imp] with v hv_imp
    rcases eq_or_lt_of_le (hg₀_nonneg v) with hg0 | hg0_pos
    · dsimp only [gap]
      rw [← hg0]
      simpa using hg₁_nonneg v
    · have hg1_ne : mixDensity f P v ≠ 0 := fun h1 ↦ hg0_pos.ne' (hv_imp h1)
      have hg1_pos : 0 < mixDensity f P v := lt_of_le_of_ne (hg₁_nonneg v) hg1_ne.symm
      have hlog := Real.log_le_sub_one_of_pos (div_pos hg1_pos hg0_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hg0_pos.le
      have hdiv : mixDensity f P₀ v * (mixDensity f P v / mixDensity f P₀ v - 1) =
          mixDensity f P v - mixDensity f P₀ v := by
        rw [mul_sub, mul_div_cancel₀ _ hg0_pos.ne', mul_one]
      dsimp only [gap]
      linarith
  have hgap_int : Integrable gap ν := (hg₁_int.sub hg₀_int).sub h_prod_int
  have hgap_integral : ∫ v, gap v ∂ν =
      -∫ v, mixDensity f P₀ v * Real.log (mixDensity f P v / mixDensity f P₀ v) ∂ν := by
    have hsub : ∫ v, (mixDensity f P v - mixDensity f P₀ v) ∂ν = 0 := by
      rw [integral_sub hg₁_int hg₀_int, h_norm P, h_norm P₀, sub_self]
    have h_int_sub :
        ∫ v, ((mixDensity f P v - mixDensity f P₀ v) -
          mixDensity f P₀ v * Real.log (mixDensity f P v / mixDensity f P₀ v)) ∂ν =
        ∫ v, (mixDensity f P v - mixDensity f P₀ v) ∂ν -
          ∫ v, mixDensity f P₀ v * Real.log (mixDensity f P v / mixDensity f P₀ v) ∂ν :=
      integral_sub (hg₁_int.sub hg₀_int) h_prod_int
    change ∫ v, ((mixDensity f P v - mixDensity f P₀ v) -
      mixDensity f P₀ v * Real.log (mixDensity f P v / mixDensity f P₀ v)) ∂ν = _
    rw [h_int_sub, hsub, zero_sub]
  rw [integral_subjectLaw hg₀_meas hg₀_nonneg]
  by_contra h_ge
  push Not at h_ge
  have hgap_le : ∫ v, gap v ∂ν ≤ 0 := by linarith
  have hgap_eq : ∫ v, gap v ∂ν = 0 :=
    le_antisymm hgap_le (integral_nonneg_of_ae hgap_nonneg)
  have hgap_ae : gap =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nonneg hgap_int).mp hgap_eq
  have h_ae_eq : mixDensity f P =ᵐ[ν] mixDensity f P₀ := by
    filter_upwards [hgap_ae, h_zero_imp] with v hv hv_imp
    simp only [Pi.zero_apply, gap] at hv
    rcases eq_or_lt_of_le (hg₀_nonneg v) with hg0 | hg0_pos
    · rw [← hg0] at hv ⊢
      simpa using hv
    · have hg1_ne : mixDensity f P v ≠ 0 := fun h1 ↦ hg0_pos.ne' (hv_imp h1)
      have hg1_pos : 0 < mixDensity f P v := lt_of_le_of_ne (hg₁_nonneg v) hg1_ne.symm
      have hlog_eq : Real.log (mixDensity f P v / mixDensity f P₀ v) =
          mixDensity f P v / mixDensity f P₀ v - 1 := by
        apply mul_left_cancel₀ hg0_pos.ne'
        rw [mul_sub, mul_div_cancel₀ _ hg0_pos.ne', mul_one]
        linarith
      have hratio : mixDensity f P v / mixDensity f P₀ v = 1 := by
        by_contra hne
        exact (Real.log_lt_sub_one_of_pos (div_pos hg1_pos hg0_pos) hne).ne hlog_eq
      exact (div_eq_one_iff_eq hg0_pos.ne').mp hratio
  exact ae_ne_of_isCdfIdentifiable h_id hP_ne h_ae_eq

end IdentifiabilityAndKL

/-! ### Kiefer–Wolfowitz Local Ball Supremum and Compact Exterior Cover -/

section LocalBallSupremum

/-- Local Prohorov ball supremum likelihood `sup_{P' : ρ(P', P) < ε} mixDensity f P' v`
(`main.tex` line 375). -/
@[expose] def ballSupDensity {n : ℕ} {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (P : MeasureTheory.ProbabilityMeasure Q) (ε : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  sSup ((fun P' : MeasureTheory.ProbabilityMeasure Q ↦ mixDensity f P' v) ''
    {P' : MeasureTheory.ProbabilityMeasure Q | prohorovDist P' P < ε})

/-- Definitional unfolding of `ballSupDensity`. -/
theorem ballSupDensity_def {n : ℕ} {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (P : MeasureTheory.ProbabilityMeasure Q) (ε : ℝ) :
    ballSupDensity f P ε = fun v ↦
      sSup ((fun P' : MeasureTheory.ProbabilityMeasure Q ↦ mixDensity f P' v) ''
        {P' : MeasureTheory.ProbabilityMeasure Q | prohorovDist P' P < ε}) := rfl

/-- Pointwise evaluation of `ballSupDensity`. -/
@[simp, grind =]
theorem ballSupDensity_apply {n : ℕ} {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (P : MeasureTheory.ProbabilityMeasure Q) (ε : ℝ)
    (v : Fin n → ℝ) :
    ballSupDensity f P ε v =
      sSup ((fun P' : MeasureTheory.ProbabilityMeasure Q ↦ mixDensity f P' v) ''
        {P' : MeasureTheory.ProbabilityMeasure Q | prohorovDist P' P < ε}) := rfl

/-- Upper boundedness of `P' ↦ mixDensity f P' v` on any subset of `ProbabilityMeasure Q` for a
compact metric parameter space `Q`. -/
private theorem bddAbove_mixDensity_image {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_cont : ∀ v, Continuous (f v)) (S : Set (MeasureTheory.ProbabilityMeasure Q))
    (v : Fin n → ℝ) :
    BddAbove ((fun P' : MeasureTheory.ProbabilityMeasure Q ↦ mixDensity f P' v) '' S) := by
  have : CompactSpace (MeasureTheory.ProbabilityMeasure Q) :=
    compactSpace_probabilityMeasure_iff.mpr inferInstance
  exact (isCompact_range (continuous_mixDensity hf_cont v)).bddAbove.mono
    (image_subset_range _ _)

/-- Monotonicity bound `mixDensity f P' v ≤ ballSupDensity f P ε v` for `prohorovDist P' P < ε`. -/
theorem mixDensity_le_ballSupDensity {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_cont : ∀ v, Continuous (f v)) {P P' : MeasureTheory.ProbabilityMeasure Q} {ε : ℝ}
    (hdist : prohorovDist P' P < ε) (v : Fin n → ℝ) :
    mixDensity f P' v ≤ ballSupDensity f P ε v :=
  le_csSup (bddAbove_mixDensity_image hf_cont _ v) ⟨P', hdist, rfl⟩

/-- Strict positivity of `ballSupDensity f P ε v` when `ε > 0`. -/
theorem ballSupDensity_pos {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q] [Nonempty Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_pos : ∀ v q, 0 < f v q) (hf_cont : ∀ v, Continuous (f v))
    (P : MeasureTheory.ProbabilityMeasure Q) {ε : ℝ} (hε : 0 < ε) (v : Fin n → ℝ) :
    0 < ballSupDensity f P ε v :=
  (mixDensity_pos hf_pos hf_cont P v).trans_le
    (mixDensity_le_ballSupDensity hf_cont (by simpa using hε) v)

/-- Radius monotonicity of `ballSupDensity f P ε v` for `0 < ε₁ ≤ ε₂`. -/
theorem ballSupDensity_mono {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_cont : ∀ v, Continuous (f v)) (P : MeasureTheory.ProbabilityMeasure Q)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (v : Fin n → ℝ) :
    ballSupDensity f P ε₁ v ≤ ballSupDensity f P ε₂ v := by
  refine csSup_le_csSup (bddAbove_mixDensity_image hf_cont _ v) ?_ ?_
  · exact ⟨mixDensity f P v, P, by simpa using hε₁, rfl⟩
  · exact image_mono fun P' hP' ↦ lt_of_lt_of_le hP' hle

/-- Continuity of `P' ↦ prohorovDist P' P` on `ProbabilityMeasure Q`. -/
private theorem continuous_prohorovDist_left {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : MeasureTheory.ProbabilityMeasure Q) :
    Continuous (fun P' : MeasureTheory.ProbabilityMeasure Q ↦ prohorovDist P' P) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric
  have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
  let e : MeasureTheory.ProbabilityMeasure Q ≃ₜ
      MeasureTheory.LevyProkhorov (MeasureTheory.ProbabilityMeasure Q) :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)
  have heq : (fun P' : MeasureTheory.ProbabilityMeasure Q ↦ prohorovDist P' P) =
      fun P' ↦ dist (e P') (e P) := rfl
  rw [heq]
  exact continuous_dist.comp (e.continuous.prodMk continuous_const)

/-- Measurability of `v ↦ ballSupDensity f P ε v` for `ε > 0`, obtained by rewriting the open-ball
supremum of a continuous function as a countable supremum over a dense sequence in
`ProbabilityMeasure Q`. -/
theorem measurable_ballSupDensity {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (P : MeasureTheory.ProbabilityMeasure Q) {ε : ℝ} (hε : 0 < ε) :
    Measurable (ballSupDensity f P ε) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric
  have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : SeparableSpace (MeasureTheory.ProbabilityMeasure Q) :=
    separableSpace_probabilityMeasure_iff.mpr inferInstance
  have : Nonempty (MeasureTheory.ProbabilityMeasure Q) := ⟨diracProb (Classical.arbitrary Q)⟩
  let d : ℕ → MeasureTheory.ProbabilityMeasure Q :=
    TopologicalSpace.denseSeq (MeasureTheory.ProbabilityMeasure Q)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let U : Set (MeasureTheory.ProbabilityMeasure Q) :=
    {P' : MeasureTheory.ProbabilityMeasure Q | prohorovDist P' P < ε}
  have hU_open : IsOpen U := isOpen_lt (continuous_prohorovDist_left P) continuous_const
  let I := {k : ℕ // d k ∈ U}
  have hI_nonempty : Nonempty I := by
    obtain ⟨k, hk⟩ := hd.exists_mem_open hU_open ⟨P, by simpa [U] using hε⟩
    exact ⟨⟨k, hk⟩⟩
  have h_eq : ballSupDensity f P ε = fun v ↦ ⨆ k : I, mixDensity f (d k.1) v := by
    ext v
    have hbdd_U := bddAbove_mixDensity_image hf_cont U v
    have hbdd_I : BddAbove (Set.range fun k : I ↦ mixDensity f (d k.1) v) :=
      hbdd_U.mono (by rintro _ ⟨k, rfl⟩; exact ⟨d k.1, k.2, rfl⟩)
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨mixDensity f P v, P, by simpa [U] using hε, rfl⟩ ?_
      rintro _ ⟨P', hP'U, rfl⟩
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h_open_v : IsOpen (U ∩ {P'' | mixDensity f P' v - η < mixDensity f P'' v}) :=
        hU_open.inter (isOpen_lt continuous_const (continuous_mixDensity hf_cont v))
      have h_mem_v : P' ∈ U ∩ {P'' | mixDensity f P' v - η < mixDensity f P'' v} :=
        ⟨hP'U, by change mixDensity f P' v - η < mixDensity f P' v; linarith⟩
      obtain ⟨k, hk_inter⟩ := hd.exists_mem_open h_open_v ⟨P', h_mem_v⟩
      have hkU : d k ∈ U := hk_inter.1
      have hk_lt : mixDensity f P' v - η < mixDensity f (d k) v := hk_inter.2
      have hle_sup : mixDensity f (d k) v ≤ ⨆ j : I, mixDensity f (d j.1) v :=
        le_ciSup hbdd_I ⟨k, hkU⟩
      linarith
    · refine ciSup_le fun k ↦ ?_
      exact le_csSup hbdd_U ⟨d k.1, k.2, rfl⟩
  rw [h_eq]
  exact Measurable.iSup fun k ↦ measurable_mixDensity hf_nonneg hf_cont hf_meas (d k.1)

/-- Monotone right-hand convergence `ballSupDensity f P ε v → mixDensity f P v` as `ε ↓ 0`. -/
theorem tendsto_ballSupDensity_nhdsWithin_zero {n : ℕ} {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    (hf_cont : ∀ v, Continuous (f v)) (P : MeasureTheory.ProbabilityMeasure Q) (v : Fin n → ℝ) :
    Tendsto (fun ε ↦ ballSupDensity f P ε v) (𝓝[>] 0) (𝓝 (mixDensity f P v)) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric
  have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
  let e : MeasureTheory.ProbabilityMeasure Q ≃ₜ
      MeasureTheory.LevyProkhorov (MeasureTheory.ProbabilityMeasure Q) :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)
  have hcont_e : Continuous
      (fun μ : MeasureTheory.LevyProkhorov (MeasureTheory.ProbabilityMeasure Q) ↦
        mixDensity f (e.symm μ) v) :=
    (continuous_mixDensity hf_cont v).comp e.symm.continuous
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp hcont_e.continuousAt (η / 2) (half_pos hη)
  refine ⟨δ, hδ_pos, fun {ε} hε_pos hε_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε_lt
  have h_lower : mixDensity f P v ≤ ballSupDensity f P ε v :=
    mixDensity_le_ballSupDensity hf_cont (by simpa using hε_pos) v
  have h_upper : ballSupDensity f P ε v ≤ mixDensity f P v + η / 2 := by
    refine csSup_le ⟨mixDensity f P v, P, by simpa using hε_pos, rfl⟩ ?_
    rintro _ ⟨P', hP'P, rfl⟩
    have hdist : dist (e P') (e P) < δ :=
      (show prohorovDist P' P < ε from hP'P).trans (lt_of_le_of_lt (le_abs_self ε) hε_lt)
    have h_diff := abs_lt.mp (Real.dist_eq _ _ ▸ hδ_cont hdist)
    simp only [e.symm_apply_apply] at h_diff
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Totalized truncated log-likelihood ratio: maps `x ≤ 0` to `-M` rather than Lean's
default `Real.log 0 = 0`, matching `max (log (x / g₀)) (-M)` in extended arithmetic. -/
@[expose] def truncLogRatio (x g₀ M : ℝ) : ℝ :=
  if x ≤ 0 then -M else max (Real.log (x / g₀)) (-M)

private lemma truncLogRatio_le_max_log_zero {x g₀ M : ℝ} (hM : 0 ≤ M) :
    truncLogRatio x g₀ M ≤ max (Real.log (x / g₀)) 0 := by
  by_cases hx : x ≤ 0
  · simp only [truncLogRatio, hx, ↓reduceIte]; exact le_max_of_le_right (neg_nonpos.mpr hM)
  · simp only [truncLogRatio, hx, ↓reduceIte]; exact max_le_max_left _ (by linarith)

private lemma le_truncLogRatio {x g₀ M : ℝ} (hx : 0 < x) :
    Real.log (x / g₀) ≤ truncLogRatio x g₀ M := by
  simp only [truncLogRatio, not_le.mpr hx, ↓reduceIte, le_max_left]

private lemma neg_le_truncLogRatio (x g₀ M : ℝ) : -M ≤ truncLogRatio x g₀ M := by
  by_cases hx : x ≤ 0
  · simp only [truncLogRatio, hx, ↓reduceIte, le_refl]
  · simp only [truncLogRatio, hx, ↓reduceIte, le_max_right]

private lemma truncLogRatio_mono {x₁ x₂ g₀ M : ℝ} (hg₀ : 0 < g₀) (hle : x₁ ≤ x₂) :
    truncLogRatio x₁ g₀ M ≤ truncLogRatio x₂ g₀ M := by
  by_cases hx₁ : x₁ ≤ 0
  · simp only [truncLogRatio, hx₁, ↓reduceIte]; exact neg_le_truncLogRatio _ _ _
  · have hx₁_pos : 0 < x₁ := lt_of_not_ge hx₁
    have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hle
    simp only [truncLogRatio, hx₁, not_le.mpr hx₂_pos, ↓reduceIte]
    exact max_le_max_right (-M)
      (Real.log_le_log (div_pos hx₁_pos hg₀) (div_le_div_of_nonneg_right hle hg₀.le))

private lemma measurable_truncLogRatio {n : ℕ} {a b : (Fin n → ℝ) → ℝ} (ha : Measurable a)
    (hb : Measurable b) (M : ℝ) : Measurable (fun v ↦ truncLogRatio (a v) (b v) M) :=
  Measurable.ite (ha measurableSet_Iic) measurable_const
    ((Real.measurable_log.comp (ha.div hb)).max measurable_const)

private lemma tendsto_truncLogRatio_of_pos {u : ℕ → ℝ} {x g₀ M : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hx_nonneg : 0 ≤ x) (hg₀ : 0 < g₀) :
    Tendsto (fun m ↦ truncLogRatio (u m) g₀ M) atTop (𝓝 (truncLogRatio x g₀ M)) := by
  rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
  · simp only [truncLogRatio, le_refl, ↓reduceIte]
    have h_lt : ∀ᶠ m in atTop, u m < g₀ * Real.exp (-M) :=
      hu.eventually (gt_mem_nhds (mul_pos hg₀ (Real.exp_pos (-M))))
    refine tendsto_const_nhds.congr' (h_lt.mono fun m hm ↦ ?_)
    by_cases hum : u m ≤ 0
    · simp [hum]
    · have hum_pos : 0 < u m := lt_of_not_ge hum
      have hdiv : u m / g₀ < Real.exp (-M) := (div_lt_iff₀ hg₀).mpr (by linarith)
      have hlog : Real.log (u m / g₀) < -M := by
        calc Real.log (u m / g₀) < Real.log (Real.exp (-M)) :=
            Real.log_lt_log (div_pos hum_pos hg₀) hdiv
          _ = -M := Real.log_exp (-M)
      simp [hum, max_eq_right hlog.le]
  · simp only [truncLogRatio, not_le.mpr hx_pos, ↓reduceIte]
    have h_ev : ∀ᶠ m in atTop, 0 < u m := hu.eventually (lt_mem_nhds hx_pos)
    have h_lim : Tendsto (fun m ↦ max (Real.log (u m / g₀)) (-M)) atTop
        (𝓝 (max (Real.log (x / g₀)) (-M))) :=
      ((Real.continuousAt_log (div_pos hx_pos hg₀).ne').tendsto.comp
        (hu.div_const g₀)).max tendsto_const_nhds
    refine h_lim.congr' (h_ev.mono fun m hm ↦ ?_)
    simp [not_le.mpr hm]

/-- Truncation lemma: under `IsCdfIdentifiable` and the Kiefer–Wolfowitz local supremum
integrability hypothesis, there exists a finite truncation level `M > 0` for which the
totalization-safe truncated log-likelihood ratio `truncLogRatio (mixDensity f P v)
(mixDensity f P₀ v) M` has strictly negative expectation under `subjectLaw ν (mixDensity f P₀)`. -/
private theorem exists_truncation_expected_log_ratio_neg {n : ℕ} {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {P₀ P : MeasureTheory.ProbabilityMeasure Q}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure Q, ∫ v, mixDensity f P' v ∂ν = 1)
    (h_id : IsCdfIdentifiable f ν P₀) (hP_ne : P ≠ P₀)
    (h_kw : ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
      mixDensity f P₀ v)) 0) (subjectLaw ν (mixDensity f P₀))) :
    ∃ M : ℝ, 0 < M ∧
      ∫ v, truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M
        ∂(subjectLaw ν (mixDensity f P₀)) < 0 := by
  have hg₀_meas : Measurable (mixDensity f P₀) :=
    measurable_mixDensity hf_nonneg hf_cont hf_meas P₀
  have hg₁_meas : Measurable (mixDensity f P) :=
    measurable_mixDensity hf_nonneg hf_cont hf_meas P
  have hg₀_nonneg : ∀ v, 0 ≤ mixDensity f P₀ v := mixDensity_nonneg hf_nonneg P₀
  have hg₁_nonneg : ∀ v, 0 ≤ mixDensity f P v := mixDensity_nonneg hf_nonneg P
  let μ₀ := subjectLaw ν (mixDensity f P₀)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_subjectLaw hg₀_nonneg (h_norm P₀)
  have hg₀_ae_pos : ∀ᵐ v ∂μ₀, 0 < mixDensity f P₀ v := ae_pos_subjectLaw hg₀_meas
  let h : (Fin n → ℝ) → ℝ := fun v ↦ Real.log (mixDensity f P v / mixDensity f P₀ v)
  have hh_meas : Measurable h := Real.measurable_log.comp (hg₁_meas.div hg₀_meas)
  obtain ⟨ε₀, hε₀, h_kw_int⟩ := h_kw
  let hpos : (Fin n → ℝ) → ℝ := fun v ↦ max (h v) 0
  have hhpos_int : Integrable hpos μ₀ := by
    refine h_kw_int.mono' (hh_meas.max measurable_const).aestronglyMeasurable ?_
    filter_upwards [hg₀_ae_pos] with v hv₀
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    rcases eq_or_lt_of_le (hg₁_nonneg v) with hv₁ | hv₁
    · have hle0 : h v ≤ 0 := by
        simp only [h, ← hv₁, zero_div]; exact Real.log_nonpos le_rfl zero_le_one
      rw [max_eq_right hle0]; exact le_max_right _ _
    · refine max_le_max_right 0 (Real.log_le_log (div_pos hv₁ hv₀) ?_)
      exact div_le_div_of_nonneg_right
        (mixDensity_le_ballSupDensity hf_cont (by simpa using hε₀) v) hv₀.le
  let S : Set (Fin n → ℝ) := {v | mixDensity f P v = 0}
  have hS_meas : MeasurableSet S := hg₁_meas (measurableSet_singleton 0)
  by_cases hnull : μ₀ S = 0
  · have hg₁_ae_pos : ∀ᵐ v ∂μ₀, 0 < mixDensity f P v := by
      have h1 : ∀ᵐ v ∂μ₀, mixDensity f P v ≠ 0 := ae_iff.mpr (by simpa [S] using hnull)
      exact h1.mono fun v hv ↦ lt_of_le_of_ne (hg₁_nonneg v) hv.symm
    let hneg : (Fin n → ℝ) → ℝ := fun v ↦ max (-h v) 0
    by_cases hhneg_int : Integrable hneg μ₀
    · have hh_eq_sub : h = fun v ↦ hpos v - hneg v := by
        ext v; dsimp only [hpos, hneg]; exact (max_zero_sub_eq_self (h v)).symm
      have hh_int : Integrable h μ₀ := by rw [hh_eq_sub]; exact hhpos_int.sub hhneg_int
      have h_neg_exp : ∫ v, h v ∂μ₀ < 0 :=
        strict_expected_log_ratio_neg hf_nonneg hf_cont hf_meas h_norm h_id hP_ne
          hg₁_ae_pos hh_int
      let F : ℕ → (Fin n → ℝ) → ℝ := fun k v ↦
        truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) ((k : ℝ) + 1)
      have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ₀ := fun k ↦
        (measurable_truncLogRatio hg₁_meas hg₀_meas _).aestronglyMeasurable
      have hF_bound : ∀ k, ∀ᵐ v ∂μ₀, ‖F k v‖ ≤ hpos v + hneg v := fun k ↦ by
        filter_upwards [hg₁_ae_pos] with v hv₁
        rw [Real.norm_eq_abs, abs_le]
        have h1 : -hneg v ≤ h v := by dsimp only [hneg]; linarith [le_max_left (-h v) 0]
        have h3 : 0 ≤ hpos v := le_max_right _ _
        have h4 : 0 ≤ hneg v := le_max_right _ _
        have h_ge_h : h v ≤ F k v := le_truncLogRatio hv₁
        have h_le_hpos : F k v ≤ hpos v := truncLogRatio_le_max_log_zero (by positivity)
        exact ⟨by linarith, by linarith⟩
      have hF_lim : ∀ᵐ v ∂μ₀, Tendsto (fun k ↦ F k v) atTop (𝓝 (h v)) := by
        filter_upwards [hg₁_ae_pos] with v hv₁
        obtain ⟨N, hN⟩ := exists_nat_gt (-h v)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        have hle : -((k : ℝ) + 1) ≤ h v := by
          have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        simp only [F, truncLogRatio, not_le.mpr hv₁, ↓reduceIte]
        exact max_eq_left hle
      have h_dct : Tendsto (fun k ↦ ∫ v, F k v ∂μ₀) atTop (𝓝 (∫ v, h v ∂μ₀)) :=
        tendsto_integral_of_dominated_convergence (fun v ↦ hpos v + hneg v)
          hF_meas (hhpos_int.add hhneg_int) hF_bound hF_lim
      obtain ⟨k, hk⟩ := (h_dct.eventually (gt_mem_nhds h_neg_exp)).exists
      exact ⟨(k : ℝ) + 1, by positivity, hk⟩
    · have hhneg_meas : Measurable hneg := hh_meas.neg.max measurable_const
      have h_lint_top : ∫⁻ v, ENNReal.ofReal (hneg v) ∂μ₀ = ⊤ := by
        by_contra h_ne_top
        have habs : ∀ v, |hneg v| = hneg v := fun v ↦ abs_of_nonneg (le_max_right _ _)
        refine hhneg_int ⟨hhneg_meas.aestronglyMeasurable, ?_⟩
        simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, habs]
        exact lt_top_iff_ne_top.mpr h_ne_top
      let T : ℕ → (Fin n → ℝ) → ℝ := fun k v ↦ min (hneg v) ((k : ℝ) + 1)
      have hT_meas : ∀ k, Measurable (T k) := fun k ↦ hhneg_meas.min measurable_const
      have hT_nonneg : ∀ k v, 0 ≤ T k v := fun k v ↦
        le_min (le_max_right _ _) (by positivity)
      have hT_int : ∀ k, Integrable (T k) μ₀ := fun k ↦ by
        refine Integrable.of_bound (hT_meas k).aestronglyMeasurable ((k : ℝ) + 1)
          (Eventually.of_forall fun v ↦ ?_)
        rw [Real.norm_of_nonneg (hT_nonneg k v)]
        exact min_le_right _ _
      have h_mono : Monotone (fun k v ↦ ENNReal.ofReal (T k v)) := fun a b hab v ↦
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (by gcongr))
      have h_sup_pt : ∀ v, (⨆ k : ℕ, ENNReal.ofReal (T k v)) = ENNReal.ofReal (hneg v) :=
        fun v ↦ by
        refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (hneg v)
        refine le_trans ?_ (le_iSup (fun k ↦ ENNReal.ofReal (T k v)) N)
        exact ENNReal.ofReal_le_ofReal (le_min le_rfl (by linarith))
      have h_lint_sup : (⨆ k : ℕ, ∫⁻ v, ENNReal.ofReal (T k v) ∂μ₀) = ⊤ := by
        rw [← lintegral_iSup (fun k ↦ (hT_meas k).ennreal_ofReal) h_mono]
        simp_rw [h_sup_pt]
        exact h_lint_top
      have h_lt_sup : ENNReal.ofReal (∫ v, hpos v ∂μ₀) <
          ⨆ k : ℕ, ∫⁻ v, ENNReal.ofReal (T k v) ∂μ₀ := by
        rw [h_lint_sup]; exact ENNReal.ofReal_lt_top
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp h_lt_sup
      rw [← ofReal_integral_eq_lintegral_ofReal (hT_int k)
        (Eventually.of_forall (hT_nonneg k))] at hk
      have hk_real : ∫ v, hpos v ∂μ₀ < ∫ v, T k v ∂μ₀ := by
        by_contra h_le
        push Not at h_le
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal h_le) hk
      have h_trunc_ae : (fun v ↦ truncLogRatio (mixDensity f P v) (mixDensity f P₀ v)
          ((k : ℝ) + 1)) =ᵐ[μ₀] fun v ↦ hpos v - T k v := by
        filter_upwards [hg₁_ae_pos] with v hv₁
        simp only [truncLogRatio, not_le.mpr hv₁, ↓reduceIte, hpos, hneg, T]
        by_cases hv : 0 ≤ h v
        · have h1 : max (h v) (-((k : ℝ) + 1)) = h v := max_eq_left (by linarith)
          have h2 : max (h v) 0 = h v := max_eq_left hv
          have hmax0 : max (-h v) 0 = 0 := max_eq_right (by linarith)
          have h3 : min (max (-h v) 0) ((k : ℝ) + 1) = 0 := by
            rw [hmax0]; exact min_eq_left (by positivity)
          linarith
        · push Not at hv
          have h2 : max (h v) 0 = 0 := max_eq_right hv.le
          have hmax : max (-h v) 0 = -h v := max_eq_left (by linarith)
          rw [h2, hmax, zero_sub]
          by_cases hkv : -h v ≤ (k : ℝ) + 1
          · rw [max_eq_left (by linarith), min_eq_left hkv]; ring
          · push Not at hkv
            rw [max_eq_right (by linarith), min_eq_right hkv.le]
      refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
      rw [integral_congr_ae h_trunc_ae, integral_sub hhpos_int (hT_int k)]
      linarith
  · have hμ₀_S_pos : 0 < μ₀.real S := by
      refine ENNReal.toReal_pos hnull (measure_ne_top μ₀ S)
    let M : ℝ := (∫ v, hpos v ∂μ₀ + 1) / μ₀.real S
    have hhpos_int_nn : 0 ≤ ∫ v, hpos v ∂μ₀ := integral_nonneg fun v ↦ le_max_right _ _
    have hM_pos : 0 < M := div_pos (by linarith) hμ₀_S_pos
    let ind : (Fin n → ℝ) → ℝ := S.indicator (fun _ ↦ M)
    have hind_int : Integrable ind μ₀ :=
      (integrableOn_const (C := M) (hs := measure_ne_top μ₀ S)).integrable_indicator hS_meas
    have hF_meas : Measurable (fun v ↦ truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M) :=
      measurable_truncLogRatio hg₁_meas hg₀_meas M
    have hF_int :
        Integrable (fun v ↦ truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M) μ₀ := by
      refine (hhpos_int.add (integrable_const M)).mono' hF_meas.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hpos_nn : 0 ≤ hpos v := le_max_right _ _
      have h_low : -M ≤ truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M :=
        neg_le_truncLogRatio _ _ _
      have h_up : truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M ≤ hpos v :=
        truncLogRatio_le_max_log_zero hM_pos.le
      exact ⟨by change -(hpos v + M) ≤ _; linarith, by change _ ≤ hpos v + M; linarith⟩
    have h_pt_le : ∀ v, truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M ≤
        hpos v - ind v := fun v ↦ by
      by_cases hv : v ∈ S
      · have hv0 : mixDensity f P v = 0 := hv
        simp only [truncLogRatio, hv0, le_refl, ↓reduceIte, ind, Set.indicator_of_mem hv]
        linarith [le_max_right (h v) 0]
      · simp only [ind, Set.indicator_of_notMem hv, sub_zero]
        exact truncLogRatio_le_max_log_zero hM_pos.le
    have hint_le : ∫ v, truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M ∂μ₀ ≤
        ∫ v, hpos v ∂μ₀ - ∫ v, ind v ∂μ₀ := by
      rw [← integral_sub hhpos_int hind_int]
      exact integral_mono hF_int (hhpos_int.sub hind_int) h_pt_le
    have hind_val : ∫ v, ind v ∂μ₀ = μ₀.real S * M := by
      simp [ind, integral_indicator hS_meas, integral_const, smul_eq_mul]
    have hprod : μ₀.real S * M = ∫ v, hpos v ∂μ₀ + 1 := by
      dsimp only [M]; field_simp [hμ₀_S_pos.ne']
    refine ⟨M, hM_pos, ?_⟩
    linarith

/-- **Kiefer–Wolfowitz local ball domination**: for every `P ≠ P₀`, there exist a radius `ε > 0`
and truncation level `M > 0` such that the truncated ball-supremum log-likelihood ratio is
`subjectLaw ν (mixDensity f P₀)`-integrable with strictly negative expectation. -/
theorem exists_ball_expected_sup_log_ratio_neg {n : ℕ} {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {P₀ P : MeasureTheory.ProbabilityMeasure Q}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure Q, ∫ v, mixDensity f P' v ∂ν = 1)
    (h_id : IsCdfIdentifiable f ν P₀) (hP_ne : P ≠ P₀)
    (h_kw : ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
      mixDensity f P₀ v)) 0) (subjectLaw ν (mixDensity f P₀))) :
    ∃ ε > 0, ∃ M : ℝ, 0 < M ∧
      Integrable (fun v ↦ truncLogRatio (ballSupDensity f P ε v) (mixDensity f P₀ v) M)
        (subjectLaw ν (mixDensity f P₀)) ∧
      ∫ v, truncLogRatio (ballSupDensity f P ε v) (mixDensity f P₀ v) M
        ∂(subjectLaw ν (mixDensity f P₀)) < 0 := by
  have hg₀_meas : Measurable (mixDensity f P₀) :=
    measurable_mixDensity hf_nonneg hf_cont hf_meas P₀
  have hg₀_nonneg : ∀ v, 0 ≤ mixDensity f P₀ v := mixDensity_nonneg hf_nonneg P₀
  let μ₀ := subjectLaw ν (mixDensity f P₀)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_subjectLaw hg₀_nonneg (h_norm P₀)
  have hg₀_ae_pos : ∀ᵐ v ∂μ₀, 0 < mixDensity f P₀ v := ae_pos_subjectLaw hg₀_meas
  obtain ⟨M, hM_pos, hM_neg⟩ :=
    exists_truncation_expected_log_ratio_neg hf_nonneg hf_cont hf_meas h_norm h_id hP_ne h_kw
  obtain ⟨ε₀, hε₀, h_kw_int⟩ := h_kw
  let rad : ℕ → ℝ := fun m ↦ ε₀ / ((m : ℝ) + 1)
  have hrad_pos : ∀ m, 0 < rad m := fun m ↦ div_pos hε₀ (by positivity)
  have hrad_le : ∀ m, rad m ≤ ε₀ := fun m ↦
    div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let ψ : ℕ → (Fin n → ℝ) → ℝ := fun m v ↦
    truncLogRatio (ballSupDensity f P (rad m) v) (mixDensity f P₀ v) M
  let ψ₀ : (Fin n → ℝ) → ℝ := fun v ↦
    truncLogRatio (mixDensity f P v) (mixDensity f P₀ v) M
  let bound : (Fin n → ℝ) → ℝ := fun v ↦
    M + max (Real.log (ballSupDensity f P ε₀ v / mixDensity f P₀ v)) 0
  have hψ_meas : ∀ m, Measurable (ψ m) := fun m ↦
    measurable_truncLogRatio (measurable_ballSupDensity hf_nonneg hf_cont hf_meas P (hrad_pos m))
      hg₀_meas M
  have hbound_int : Integrable bound μ₀ := (integrable_const M).add h_kw_int
  have hψ_bound : ∀ m, ∀ᵐ v ∂μ₀, ‖ψ m v‖ ≤ bound v := fun m ↦ by
    filter_upwards [hg₀_ae_pos] with v hv₀
    rw [Real.norm_eq_abs, abs_le]
    have h_low : -M ≤ ψ m v := neg_le_truncLogRatio _ _ _
    have h_mono : ballSupDensity f P (rad m) v ≤ ballSupDensity f P ε₀ v :=
      ballSupDensity_mono hf_cont P (hrad_pos m) (hrad_le m) v
    have h_le_sup : ψ m v ≤
        truncLogRatio (ballSupDensity f P ε₀ v) (mixDensity f P₀ v) M :=
      truncLogRatio_mono hv₀ h_mono
    have h_le_kw : truncLogRatio (ballSupDensity f P ε₀ v) (mixDensity f P₀ v) M ≤
        max (Real.log (ballSupDensity f P ε₀ v / mixDensity f P₀ v)) 0 :=
      truncLogRatio_le_max_log_zero hM_pos.le
    have h_max_nn : 0 ≤ max (Real.log (ballSupDensity f P ε₀ v / mixDensity f P₀ v)) 0 :=
      le_max_right _ _
    constructor
    · dsimp only [bound]; linarith
    · dsimp only [bound]; linarith
  have hψ_int : ∀ m, Integrable (ψ m) μ₀ := fun m ↦
    hbound_int.mono' (hψ_meas m).aestronglyMeasurable (hψ_bound m)
  have hrad_nhds : Tendsto rad atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hrad_pos⟩
    simpa only [rad, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_const_nhds (x := ε₀)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hψ_lim : ∀ᵐ v ∂μ₀, Tendsto (fun m ↦ ψ m v) atTop (𝓝 (ψ₀ v)) := by
    filter_upwards [hg₀_ae_pos] with v hv₀
    have h1 : Tendsto (fun m ↦ ballSupDensity f P (rad m) v) atTop (𝓝 (mixDensity f P v)) :=
      (tendsto_ballSupDensity_nhdsWithin_zero hf_cont P v).comp hrad_nhds
    exact tendsto_truncLogRatio_of_pos h1 (mixDensity_nonneg hf_nonneg P v) hv₀
  have h_dct : Tendsto (fun m ↦ ∫ v, ψ m v ∂μ₀) atTop (𝓝 (∫ v, ψ₀ v ∂μ₀)) :=
    tendsto_integral_of_dominated_convergence bound
      (fun m ↦ (hψ_meas m).aestronglyMeasurable) hbound_int hψ_bound hψ_lim
  obtain ⟨m, hm⟩ := (h_dct.eventually (gt_mem_nhds hM_neg)).exists
  exact ⟨rad m, hrad_pos m, M, hM_pos, hψ_int m, hm⟩

/-- **Compact exterior finite cover**: for every `δ > 0`, the closed exterior set
`{P | δ ≤ prohorovDist P P₀}` in the compact space `ProbabilityMeasure Q` is covered by finitely
many open Prohorov balls `B_{ε_j}(P_j)` on each of which the truncated ball-supremum
log-likelihood ratio is `subjectLaw ν (mixDensity f P₀)`-integrable with strictly negative
expectation. -/
theorem exists_finite_cover_exterior {n : ℕ} {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q] {f : (Fin n → ℝ) → Q → ℝ}
    {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {P₀ : MeasureTheory.ProbabilityMeasure Q}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure Q, ∫ v, mixDensity f P' v ∂ν = 1)
    (h_id : IsCdfIdentifiable f ν P₀)
    (h_kw : ∀ P : MeasureTheory.ProbabilityMeasure Q,
      ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
        mixDensity f P₀ v)) 0) (subjectLaw ν (mixDensity f P₀)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (MeasureTheory.ProbabilityMeasure Q))
      (ε : MeasureTheory.ProbabilityMeasure Q → ℝ)
      (M : MeasureTheory.ProbabilityMeasure Q → ℝ),
      (∀ P ∈ S, 0 < ε P ∧ 0 < M P ∧
        Integrable (fun v ↦ truncLogRatio (ballSupDensity f P (ε P) v) (mixDensity f P₀ v)
          (M P)) (subjectLaw ν (mixDensity f P₀)) ∧
        ∫ v, truncLogRatio (ballSupDensity f P (ε P) v) (mixDensity f P₀ v) (M P)
          ∂(subjectLaw ν (mixDensity f P₀)) < 0) ∧
      ∀ P' : MeasureTheory.ProbabilityMeasure Q, δ ≤ prohorovDist P' P₀ →
        ∃ P ∈ S, prohorovDist P' P < ε P := by
  have : CompactSpace (MeasureTheory.ProbabilityMeasure Q) :=
    compactSpace_probabilityMeasure_iff.mpr inferInstance
  let K : Set (MeasureTheory.ProbabilityMeasure Q) :=
    {P : MeasureTheory.ProbabilityMeasure Q | δ ≤ prohorovDist P P₀}
  have hK_closed : IsClosed K := isClosed_le continuous_const (continuous_prohorovDist_left P₀)
  have hK_comp : IsCompact K := hK_closed.isCompact
  have h_ball_ex : ∀ P : MeasureTheory.ProbabilityMeasure Q,
      ∃ r > 0, ∃ m > 0,
        (P ∈ K → Integrable (fun v ↦ truncLogRatio (ballSupDensity f P r v)
            (mixDensity f P₀ v) m) (subjectLaw ν (mixDensity f P₀)) ∧
          ∫ v, truncLogRatio (ballSupDensity f P r v) (mixDensity f P₀ v) m
            ∂(subjectLaw ν (mixDensity f P₀)) < 0) := by
    intro P
    by_cases hPK : P ∈ K
    · have hP_ne : P ≠ P₀ := by
        intro hEq; subst hEq; simp [K] at hPK; linarith
      obtain ⟨r, hr, m, hm, hint, hneg⟩ :=
        exists_ball_expected_sup_log_ratio_neg hf_nonneg hf_cont hf_meas h_norm h_id hP_ne
          (h_kw P)
      exact ⟨r, hr, m, hm, fun _ ↦ ⟨hint, hneg⟩⟩
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h ↦ absurd h hPK⟩
  choose ε hε_pos M hM_pos h_spec using h_ball_ex
  let U : MeasureTheory.ProbabilityMeasure Q → Set (MeasureTheory.ProbabilityMeasure Q) :=
    fun P ↦ {P' : MeasureTheory.ProbabilityMeasure Q | prohorovDist P' P < ε P}
  have hU_open : ∀ P, IsOpen (U P) := fun P ↦
    isOpen_lt (continuous_prohorovDist_left P) continuous_const
  have h_cover : K ⊆ ⋃ P ∈ K, U P := fun P hPK ↦
    mem_iUnion₂.mpr ⟨P, hPK, by simpa [U] using hε_pos P⟩
  obtain ⟨S_set, hSK, hS_fin, hS_cover⟩ :=
    hK_comp.elim_finite_subcover_image (fun P _ ↦ hU_open P) h_cover
  refine ⟨hS_fin.toFinset, ε, M, fun P hPS ↦ ?_, fun P' hP'K ↦ ?_⟩
  · obtain ⟨hint, hneg⟩ := h_spec P (hSK (hS_fin.mem_toFinset.mp hPS))
    exact ⟨hε_pos P, hM_pos P, hint, hneg⟩
  · obtain ⟨P, hPS, hP'U⟩ := mem_iUnion₂.mp (hS_cover hP'K)
    exact ⟨P, hS_fin.mem_toFinset.mpr hPS, hP'U⟩

end LocalBallSupremum

/-! ### Strong and Weak Consistency of the Nonparametric MLE (Section 4, Theorem 2) -/

section ConsistencyTheorem

/-- **Section 4, Theorem 2 (Kiefer–Wolfowitz Strong Consistency of the Nonparametric MLE)**:
for i.i.d. subject observations `Y : ℕ → Ω → (Fin n → ℝ)` with marginal law
`subjectLaw ν (mixDensity f P₀)` on a compact metric Borel parameter space `Q`, under
multivariate CDF identifiability of `P₀` and the Kiefer–Wolfowitz local supremum integrability
condition, any sequence `P_hat : ℕ → Ω → ProbabilityMeasure Q` of maximum likelihood estimators
satisfies `prohorovDist (P_hat m ω) P₀ → 0` as `m → ∞` for `P_meas`-almost every `ω`, and hence
also converges to `P₀` in `P_meas`-probability when `P_hat m` is measurable. -/
theorem kiefer_wolfowitz_mle_consistency {n : ℕ} {Q Ω : Type*} [MetricSpace Q] [CompactSpace Q]
    [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace Ω]
    {P_meas : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P_meas]
    {f : (Fin n → ℝ) → Q → ℝ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {P₀ : MeasureTheory.ProbabilityMeasure Q}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure Q, ∫ v, mixDensity f P' v ∂ν = 1)
    (h_id : IsCdfIdentifiable f ν P₀)
    (h_kw : ∀ P : MeasureTheory.ProbabilityMeasure Q,
      ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
        mixDensity f P₀ v)) 0) (subjectLaw ν (mixDensity f P₀)))
    {Y : ℕ → Ω → (Fin n → ℝ)} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : ProbabilityTheory.iIndepFun Y P_meas)
    (hY_law : ∀ i, MeasureTheory.Measure.map (Y i) P_meas = subjectLaw ν (mixDensity f P₀))
    {P_hat : ℕ → Ω → MeasureTheory.ProbabilityMeasure Q}
    (h_mle : ∀ m ≥ 1, ∀ ω (P : MeasureTheory.ProbabilityMeasure Q),
      ∏ i ∈ Finset.range m, mixDensity f P (Y i ω) ≤
        ∏ i ∈ Finset.range m, mixDensity f (P_hat m ω) (Y i ω)) :
    (∀ᵐ ω ∂P_meas, Filter.Tendsto (fun m ↦ prohorovDist (P_hat m ω) P₀) Filter.atTop (nhds 0)) ∧
      ((∀ m, Measurable (P_hat m)) →
        MeasureTheory.TendstoInMeasure P_meas (fun m ω ↦ prohorovDist (P_hat m ω) P₀)
          Filter.atTop (fun _ ↦ (0 : ℝ))) := by
  have hg₀_meas : Measurable (mixDensity f P₀) :=
    measurable_mixDensity hf_nonneg hf_cont hf_meas P₀
  let μ₀ := subjectLaw ν (mixDensity f P₀)
  have hg₀_ae_pos : ∀ᵐ v ∂μ₀, 0 < mixDensity f P₀ v := ae_pos_subjectLaw hg₀_meas
  have hY_pos : ∀ᵐ ω ∂P_meas, ∀ i : ℕ, 0 < mixDensity f P₀ (Y i ω) := by
    rw [ae_all_iff]
    intro i
    have hmap : ∀ᵐ v ∂(Measure.map (Y i) P_meas), 0 < mixDensity f P₀ v := by
      rw [hY_law i]; exact hg₀_ae_pos
    exact ae_of_ae_map (hY_meas i).aemeasurable hmap
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P_meas P_meas := fun i ↦
    ⟨(hY_meas i).aemeasurable, (hY_meas 0).aemeasurable, (hY_law i).trans (hY_law 0).symm⟩
  have hY_pair : Pairwise (Function.onFun (· ⟂ᵢ[P_meas] ·) Y) := fun _ _ hij ↦
    hY_indep.indepFun hij
  have h_ball_ev : ∀ (P : MeasureTheory.ProbabilityMeasure Q) (ε M : ℝ),
      0 < ε → 0 < M →
      Integrable (fun v ↦ truncLogRatio (ballSupDensity f P ε v) (mixDensity f P₀ v) M) μ₀ →
      ∫ v, truncLogRatio (ballSupDensity f P ε v) (mixDensity f P₀ v) M ∂μ₀ < 0 →
      ∀ᵐ ω ∂P_meas, ∀ᶠ m in atTop, ¬ (prohorovDist (P_hat m ω) P < ε) := by
    intro P ε M hε _ hφ_int hφ_neg
    let φ : (Fin n → ℝ) → ℝ := fun v ↦
      truncLogRatio (ballSupDensity f P ε v) (mixDensity f P₀ v) M
    have hφ_meas : Measurable φ :=
      measurable_truncLogRatio (measurable_ballSupDensity hf_nonneg hf_cont hf_meas P hε)
        hg₀_meas M
    let X : ℕ → Ω → ℝ := fun i ω ↦ φ (Y i ω)
    have hX0_int : Integrable (X 0) P_meas := by
      refine (integrable_map_measure hφ_meas.aestronglyMeasurable (hY_meas 0).aemeasurable).mp ?_
      rw [hY_law 0]
      exact hφ_int
    have hX_indep : Pairwise (Function.onFun (· ⟂ᵢ[P_meas] ·) X) := fun _ _ hij ↦
      (hY_pair hij).comp hφ_meas hφ_meas
    have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P_meas P_meas := fun i ↦
      (hY_ident i).comp hφ_meas
    have hX0_mean : ∫ ω, X 0 ω ∂P_meas = ∫ v, φ v ∂μ₀ := by
      have hmap :=
        integral_map (μ := P_meas) (hY_meas 0).aemeasurable hφ_meas.aestronglyMeasurable
      rw [hY_law 0] at hmap
      exact hmap.symm
    have h_slln := ProbabilityTheory.strong_law_ae_real X hX0_int hX_indep hX_ident
    rw [hX0_mean] at h_slln
    filter_upwards [h_slln, hY_pos] with ω hω hω_pos
    have h_ev_lt : ∀ᶠ m in atTop, (∑ i ∈ Finset.range m, X i ω) / (m : ℝ) < 0 :=
      hω.eventually (gt_mem_nhds hφ_neg)
    filter_upwards [h_ev_lt, eventually_ge_atTop 1] with m hm_avg hm1 h_in_ball
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have h_sum_neg : ∑ i ∈ Finset.range m, X i ω < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ hm_pos).mp hm_avg
    have h_prod_le : ∏ i ∈ Finset.range m, mixDensity f P₀ (Y i ω) ≤
        ∏ i ∈ Finset.range m, mixDensity f (P_hat m ω) (Y i ω) := h_mle m hm1 ω P₀
    have h_den_pos : ∀ i ∈ Finset.range m, 0 < mixDensity f P₀ (Y i ω) :=
      fun i _ ↦ hω_pos i
    have h_prod_den_pos : 0 < ∏ i ∈ Finset.range m, mixDensity f P₀ (Y i ω) :=
      Finset.prod_pos h_den_pos
    have h_prod_num_pos : 0 < ∏ i ∈ Finset.range m, mixDensity f (P_hat m ω) (Y i ω) :=
      lt_of_lt_of_le h_prod_den_pos h_prod_le
    have h_num_pos : ∀ i ∈ Finset.range m, 0 < mixDensity f (P_hat m ω) (Y i ω) := by
      intro i hi
      have hne : mixDensity f (P_hat m ω) (Y i ω) ≠ 0 := fun h0 ↦ by
        rw [Finset.prod_eq_zero hi h0] at h_prod_num_pos
        exact lt_irrefl 0 h_prod_num_pos
      exact lt_of_le_of_ne (mixDensity_nonneg hf_nonneg (P_hat m ω) (Y i ω)) hne.symm
    have h_ratio_pos : ∀ i ∈ Finset.range m,
        0 < mixDensity f (P_hat m ω) (Y i ω) / mixDensity f P₀ (Y i ω) :=
      fun i hi ↦ div_pos (h_num_pos i hi) (h_den_pos i hi)
    have h_one_le : (1 : ℝ) ≤
        ∏ i ∈ Finset.range m, (mixDensity f (P_hat m ω) (Y i ω) / mixDensity f P₀ (Y i ω)) := by
      rw [Finset.prod_div_distrib, one_le_div h_prod_den_pos]
      exact h_prod_le
    have h_sum_nonneg : 0 ≤ ∑ i ∈ Finset.range m,
        Real.log (mixDensity f (P_hat m ω) (Y i ω) / mixDensity f P₀ (Y i ω)) := by
      rw [← Real.log_prod fun i hi ↦ (h_ratio_pos i hi).ne']
      exact Real.log_nonneg h_one_le
    have h_sum_le : ∑ i ∈ Finset.range m,
        Real.log (mixDensity f (P_hat m ω) (Y i ω) / mixDensity f P₀ (Y i ω)) ≤
        ∑ i ∈ Finset.range m, X i ω := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h_le_sup : mixDensity f (P_hat m ω) (Y i ω) ≤ ballSupDensity f P ε (Y i ω) :=
        mixDensity_le_ballSupDensity hf_cont h_in_ball (Y i ω)
      exact (le_truncLogRatio (h_num_pos i hi)).trans (truncLogRatio_mono (h_den_pos i hi) h_le_sup)
    linarith
  have h_step : ∀ k : ℕ, ∀ᵐ ω ∂P_meas, ∀ᶠ m in atTop,
      prohorovDist (P_hat m ω) P₀ < 1 / ((k : ℝ) + 1) := by
    classical
    intro k
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨S, ε, M, hS_spec, hS_cov⟩ :=
      exists_finite_cover_exterior hf_nonneg hf_cont hf_meas h_norm h_id h_kw hδ
    have h_all_S : ∀ᵐ ω ∂P_meas, ∀ P ∈ S, ∀ᶠ m in atTop, ¬ (prohorovDist (P_hat m ω) P < ε P) :=
      (Filter.eventually_all_finset S).mpr fun P hPS ↦
        let ⟨hεP, hMP, hintP, hnegP⟩ := hS_spec P hPS
        h_ball_ev P (ε P) (M P) hεP hMP hintP hnegP
    filter_upwards [h_all_S] with ω hω
    filter_upwards [(Filter.eventually_all_finset S).mpr hω] with m hm
    by_contra h_ge
    push Not at h_ge
    obtain ⟨P, hPS, h_in⟩ := hS_cov (P_hat m ω) h_ge
    exact hm P hPS h_in
  have h_as : ∀ᵐ ω ∂P_meas,
      Filter.Tendsto (fun m ↦ prohorovDist (P_hat m ω) P₀) Filter.atTop (nhds 0) := by
    filter_upwards [ae_all_iff.mpr h_step] with ω hω
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
    have hk_lt : 1 / ((k : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp hk
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prohorovDist_nonneg _ _)]
    exact (hN m hm).trans hk_lt
  refine ⟨h_as, fun hP_meas ↦ ?_⟩
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun m ↦ ?_) h_as
  exact ((continuous_prohorovDist_left P₀).measurable.comp (hP_meas m)).aestronglyMeasurable

/-- **Combined existence and strong consistency of the measurable nonparametric MLE**:
combining Section 4, Theorem 1 (`exists_measurable_argmax_probabilityMeasure`) with Section 4,
Theorem 2 (`kiefer_wolfowitz_mle_consistency`), there exists a sequence of measurable estimators
`P_hat : ℕ → Ω → ProbabilityMeasure Q` maximizing the `m`-subject likelihood for every `m ≥ 1`
and converging to `P₀` in the Lévy–Prokhorov metric both `P_meas`-almost surely and in
`P_meas`-probability. -/
theorem kiefer_wolfowitz_measurable_mle_consistency {n : ℕ} {Q Ω : Type*} [MetricSpace Q]
    [CompactSpace Q] [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace Ω]
    {P_meas : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P_meas]
    {f : (Fin n → ℝ) → Q → ℝ} {ν : MeasureTheory.Measure (Fin n → ℝ)}
    {P₀ : MeasureTheory.ProbabilityMeasure Q}
    (hf_nonneg : ∀ v q, 0 ≤ f v q) (hf_cont : ∀ v, Continuous (f v))
    (hf_meas : ∀ q, Measurable (fun v ↦ f v q))
    (h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure Q, ∫ v, mixDensity f P' v ∂ν = 1)
    (h_id : IsCdfIdentifiable f ν P₀)
    (h_kw : ∀ P : MeasureTheory.ProbabilityMeasure Q,
      ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
        mixDensity f P₀ v)) 0) (subjectLaw ν (mixDensity f P₀)))
    {Y : ℕ → Ω → (Fin n → ℝ)} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : ProbabilityTheory.iIndepFun Y P_meas)
    (hY_law : ∀ i, MeasureTheory.Measure.map (Y i) P_meas = subjectLaw ν (mixDensity f P₀)) :
    ∃ P_hat : ℕ → Ω → MeasureTheory.ProbabilityMeasure Q,
      (∀ m, Measurable (P_hat m)) ∧
      (∀ m ≥ 1, ∀ ω (P : MeasureTheory.ProbabilityMeasure Q),
        ∏ i ∈ Finset.range m, mixDensity f P (Y i ω) ≤
          ∏ i ∈ Finset.range m, mixDensity f (P_hat m ω) (Y i ω)) ∧
      (∀ᵐ ω ∂P_meas, Filter.Tendsto (fun m ↦ prohorovDist (P_hat m ω) P₀) Filter.atTop (nhds 0)) ∧
      MeasureTheory.TendstoInMeasure P_meas (fun m ω ↦ prohorovDist (P_hat m ω) P₀)
        Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  have hex : ∀ m : ℕ, ∃ P_m : Ω → MeasureTheory.ProbabilityMeasure Q,
      Measurable P_m ∧ ∀ ω (P : MeasureTheory.ProbabilityMeasure Q),
        ∏ i ∈ Finset.range m, mixDensity f P (Y i ω) ≤
          ∏ i ∈ Finset.range m, mixDensity f (P_m ω) (Y i ω) := by
    intro m
    let L : Ω → MeasureTheory.ProbabilityMeasure Q → ℝ := fun ω P ↦
      ∏ i ∈ Finset.range m, mixDensity f P (Y i ω)
    have hL_cont : ∀ ω, Continuous (L ω) := fun ω ↦ by
      dsimp only [L]
      induction Finset.range m using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (continuous_mixDensity hf_cont (Y a ω)).mul ih
    have hL_meas : ∀ P, Measurable (fun ω ↦ L ω P) := fun P ↦
      Finset.measurable_prod (Finset.range m) fun i _ ↦
        (measurable_mixDensity hf_nonneg hf_cont hf_meas P).comp (hY_meas i)
    exact exists_measurable_argmax_probabilityMeasure L hL_cont hL_meas
  choose P_hat hP_meas hP_max using hex
  obtain ⟨h_as, h_prob⟩ := kiefer_wolfowitz_mle_consistency hf_nonneg hf_cont hf_meas h_norm h_id
    h_kw hY_meas hY_indep hY_law (fun m _ ω P ↦ hP_max m ω P)
  exact ⟨P_hat, hP_meas, fun m _ ω P ↦ hP_max m ω P, h_as, h_prob hP_meas⟩

end ConsistencyTheorem

/-! ### Non-Vacuity Witness for Kiefer–Wolfowitz Consistency -/

section ConsistencyWitness

/-- Decomposition of probability measures and integrals on the two-point compact metric space
`({(1 : ℝ), 2} : Set ℝ)`. -/
private lemma twoPoint_measure_props :
    let q₁ : ({(1 : ℝ), 2} : Set ℝ) := ⟨1, Or.inl rfl⟩
    let q₂ : ({(1 : ℝ), 2} : Set ℝ) := ⟨2, Or.inr rfl⟩
    (∀ P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
      (P : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} +
        (P : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} = 1) ∧
    (∀ (P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ))
        (g : ({(1 : ℝ), 2} : Set ℝ) → ℝ),
      ∫ q, g q ∂(P : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)) =
        (P : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} * g q₁ +
          (P : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} * g q₂) ∧
    (∀ P₁ P₂ : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
      (P₁ : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} =
        (P₂ : MeasureTheory.Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} → P₁ = P₂) := by
  intro q₁ q₂
  have hq_ne : q₁ ≠ q₂ := by
    intro h; have hv := congrArg Subtype.val h; norm_num [q₁, q₂] at hv
  have huniv : (Set.univ : Set ({(1 : ℝ), 2} : Set ℝ)) = {q₁} ∪ {q₂} := by
    ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp [q₁, q₂]
  have hdisj : Disjoint ({q₁} : Set ({(1 : ℝ), 2} : Set ℝ)) {q₂} :=
    Set.disjoint_singleton.mpr hq_ne
  have hsum : ∀ P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
      (P : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} +
        (P : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} = 1 := by
    intro P
    have h_enn : (P : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₁} +
        (P : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₂} = 1 := by
      rw [← measure_union hdisj (measurableSet_singleton q₂), ← huniv, measure_univ]
    simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      h_enn, ENNReal.toReal_one]
  refine ⟨hsum, fun P g ↦ ?_, fun P₁ P₂ h_eq₁ ↦ ?_⟩
  · have hint : ∀ a : ({(1 : ℝ), 2} : Set ℝ),
        IntegrableOn g {a} (P : Measure ({(1 : ℝ), 2} : Set ℝ)) := fun a ↦
      (integrableOn_const (C := g a) (hs := measure_ne_top (P : Measure _) {a})).congr_fun
        (fun x hx ↦ by rw [mem_singleton_iff.mp hx]) (measurableSet_singleton a)
    rw [← setIntegral_univ, huniv,
      setIntegral_union hdisj (measurableSet_singleton q₂) (hint q₁) (hint q₂),
      integral_singleton, integral_singleton, smul_eq_mul, smul_eq_mul]
  · have h_eq₂ : (P₁ : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} =
        (P₂ : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} := by
      linarith [hsum P₁, hsum P₂]
    have h_enn₁ : (P₁ : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₁} =
        (P₂ : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₁} :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_eq₁
    have h_enn₂ : (P₁ : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₂} =
        (P₂ : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₂} :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_eq₂
    refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun s _ ↦ ?_)
    have hs_split : s = (s ∩ {q₁}) ∪ (s ∩ {q₂}) := by
      rw [← inter_union_distrib_left, ← huniv, inter_univ]
    have hs_disj : Disjoint (s ∩ {q₁}) (s ∩ {q₂}) :=
      hdisj.mono inter_subset_right inter_subset_right
    have hm₂ : MeasurableSet (s ∩ {q₂}) := by
      by_cases h₂ : q₂ ∈ s
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h₂)]
        exact measurableSet_singleton q₂
      · rw [Set.inter_singleton_eq_empty.mpr h₂]; exact MeasurableSet.empty
    have heq_inter : ∀ (a : ({(1 : ℝ), 2} : Set ℝ)),
        (P₁ : Measure ({(1 : ℝ), 2} : Set ℝ)) {a} =
          (P₂ : Measure ({(1 : ℝ), 2} : Set ℝ)) {a} →
        (P₁ : Measure ({(1 : ℝ), 2} : Set ℝ)) (s ∩ {a}) =
          (P₂ : Measure ({(1 : ℝ), 2} : Set ℝ)) (s ∩ {a}) := by
      intro a ha
      by_cases hmem : a ∈ s
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem), ha]
      · rw [Set.inter_singleton_eq_empty.mpr hmem, measure_empty, measure_empty]
    rw [hs_split, measure_union hs_disj hm₂, measure_union hs_disj hm₂,
      heq_inter q₁ h_enn₁, heq_inter q₂ h_enn₂]

/-- Strict left-tail separation of unit-variance Gaussian densities with means `2` and `1` at `1`.
-/
private lemma gaussian_Iic_two_lt_one :
    ∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 2 1 x <
      ∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 1 1 x := by
  have hshift : ∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 2 1 x =
      ∫ x in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 1 1 x := by
    have hpre : (fun x : ℝ ↦ x - 1) ⁻¹' Set.Iic (0 : ℝ) = Set.Iic (1 : ℝ) := by
      ext x; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
    have hmp := (measurePreserving_sub_right (volume : Measure ℝ) (1 : ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.subRight (1 : ℝ)).measurableEmbedding
      (ProbabilityTheory.gaussianPDFReal 1 1) (Set.Iic (0 : ℝ))
    rw [hpre] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    have h := ProbabilityTheory.gaussianPDFReal_sub (μ := 1) (v := 1) x 1
    norm_num at h
    exact h.symm
  have hsplit : ∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 1 1 x =
      (∫ x in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 1 1 x) +
        ∫ x in Set.Ioc (0 : ℝ) 1, ProbabilityTheory.gaussianPDFReal 1 1 x := by
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) 1 = Set.Iic (1 : ℝ) :=
      Set.Iic_union_Ioc_eq_Iic (by norm_num)
    have hint := ProbabilityTheory.integrable_gaussianPDFReal 1 1
    rw [← hunion, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
  have hpos_Ioc : 0 < ∫ x in Set.Ioc (0 : ℝ) 1, ProbabilityTheory.gaussianPDFReal 1 1 x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 1 1 x)
      (ProbabilityTheory.integrable_gaussianPDFReal 1 1).integrableOn]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 1 1) = Set.univ := by
      ext x; simp [(ProbabilityTheory.gaussianPDFReal_pos 1 1 x one_ne_zero).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioc]
    norm_num
  linarith

/-- **Non-vacuity witness for Kiefer–Wolfowitz MLE consistency**: on the compact two-point
parameter space `Q = {1, 2} ⊆ ℝ` with balanced two-component mixing law
`P₀ = (1/2) δ₁ + (1/2) δ₂` (not a point mass), one-dimensional Lebesgue reference measure
`volume`, unit-variance Gaussian location kernel `f v q = gaussianPDFReal q 1 (v 0)`, and the
infinite i.i.d. product observation space `Ω = ℕ → (Fin 1 → ℝ)`, all hypotheses of
`kiefer_wolfowitz_mle_consistency` hold simultaneously and
`kiefer_wolfowitz_measurable_mle_consistency` yields a measurable strongly consistent sequence of
nonparametric maximum likelihood estimators. -/
theorem witness_kiefer_wolfowitz_consistency :
    ∃ (P_meas : MeasureTheory.Measure (ℕ → Fin 1 → ℝ))
      (_ : MeasureTheory.IsProbabilityMeasure P_meas)
      (f : (Fin 1 → ℝ) → ({(1 : ℝ), 2} : Set ℝ) → ℝ)
      (P₀ : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ))
      (Y : ℕ → (ℕ → Fin 1 → ℝ) → (Fin 1 → ℝ)),
      (∀ q : ({(1 : ℝ), 2} : Set ℝ), P₀ ≠ diracProb q) ∧
      (∀ v q, 0 ≤ f v q) ∧
      (∀ v, Continuous (f v)) ∧
      (∀ q, Measurable (fun v ↦ f v q)) ∧
      (∀ P' : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
        ∫ v, mixDensity f P' v ∂(volume : MeasureTheory.Measure (Fin 1 → ℝ)) = 1) ∧
      IsCdfIdentifiable f (volume : MeasureTheory.Measure (Fin 1 → ℝ)) P₀ ∧
      (∀ P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
        ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
          mixDensity f P₀ v)) 0)
          (subjectLaw (volume : MeasureTheory.Measure (Fin 1 → ℝ)) (mixDensity f P₀))) ∧
      (∀ i, Measurable (Y i)) ∧
      ProbabilityTheory.iIndepFun Y P_meas ∧
      (∀ i, MeasureTheory.Measure.map (Y i) P_meas =
        subjectLaw (volume : MeasureTheory.Measure (Fin 1 → ℝ)) (mixDensity f P₀)) ∧
      ∃ P_hat : ℕ → (ℕ → Fin 1 → ℝ) → MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
        (∀ m, Measurable (P_hat m)) ∧
        (∀ m ≥ 1, ∀ ω (P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ)),
          ∏ i ∈ Finset.range m, mixDensity f P (Y i ω) ≤
            ∏ i ∈ Finset.range m, mixDensity f (P_hat m ω) (Y i ω)) ∧
        (∀ᵐ ω ∂P_meas,
          Filter.Tendsto (fun m ↦ prohorovDist (P_hat m ω) P₀) Filter.atTop (nhds 0)) ∧
        MeasureTheory.TendstoInMeasure P_meas (fun m ω ↦ prohorovDist (P_hat m ω) P₀)
          Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  let q₁ : ({(1 : ℝ), 2} : Set ℝ) := ⟨1, Or.inl rfl⟩
  let q₂ : ({(1 : ℝ), 2} : Set ℝ) := ⟨2, Or.inr rfl⟩
  have hq_ne : q₁ ≠ q₂ := by
    intro h; have hv := congrArg Subtype.val h; norm_num [q₁, q₂] at hv
  obtain ⟨hsum, hint_two, huniq⟩ := twoPoint_measure_props
  let f : (Fin 1 → ℝ) → ({(1 : ℝ), 2} : Set ℝ) → ℝ :=
    fun v q ↦ ProbabilityTheory.gaussianPDFReal q.1 1 (v 0)
  let nodes : Fin 2 → ({(1 : ℝ), 2} : Set ℝ) := ![q₁, q₂]
  let w₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hw₀ : w₀ ∈ realSimplex 2 := ⟨fun _ ↦ by norm_num, by simp [w₀]⟩
  let P₀ : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ) := diracMixture nodes w₀ hw₀
  have hP₀_q₁ : (P₀ : Measure ({(1 : ℝ), 2} : Set ℝ)) {q₁} = ENNReal.ofReal (1 / 2) := by
    rw [diracMixture_apply nodes w₀ hw₀ (measurableSet_singleton q₁), Fin.sum_univ_two]
    simp [nodes, w₀, hq_ne.symm]
  have hP₀_q₁_real : (P₀ : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} = 1 / 2 := by
    simp [Measure.real, hP₀_q₁]
  have hP₀_q₂_real : (P₀ : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} = 1 / 2 := by
    linarith [hsum P₀]
  have hP₀_nonDirac : ∀ q : ({(1 : ℝ), 2} : Set ℝ), P₀ ≠ diracProb q := by
    intro ⟨x, hx⟩ hEq
    have hval := congrArg (fun P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ) ↦
      (P : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁}) hEq
    rcases hx with rfl | rfl
    · have h1 : (diracProb q₁ : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} = 1 := by
        simp [Measure.real, toMeasure_diracProb,
          Measure.dirac_apply' _ (measurableSet_singleton q₁)]
      change (P₀ : Measure _).real {q₁} = (diracProb q₁ : Measure _).real {q₁} at hval
      rw [hP₀_q₁_real, h1] at hval
      norm_num at hval
    · have h0 : (diracProb q₂ : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} = 0 := by
        simp [Measure.real, toMeasure_diracProb,
          Measure.dirac_apply' _ (measurableSet_singleton q₁), hq_ne.symm]
      change (P₀ : Measure _).real {q₁} = (diracProb q₂ : Measure _).real {q₁} at hval
      rw [hP₀_q₁_real, h0] at hval
      norm_num at hval
  have hf_pos : ∀ v q, 0 < f v q := fun v q ↦
    ProbabilityTheory.gaussianPDFReal_pos q.1 1 (v 0) one_ne_zero
  have hf_nonneg : ∀ v q, 0 ≤ f v q := fun v q ↦ (hf_pos v q).le
  have hf_cont : ∀ v, Continuous (f v) := fun v ↦ by
    simp only [f, ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hf_meas : ∀ q, Measurable (fun v ↦ f v q) := fun q ↦ by
    have hc : Continuous (fun v : Fin 1 → ℝ ↦ f v q) := by
      simp only [f, ProbabilityTheory.gaussianPDFReal_def]; fun_prop
    exact hc.measurable
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  have h_comp_int : ∀ c : ℝ,
      Integrable (fun v : Fin 1 → ℝ ↦ ProbabilityTheory.gaussianPDFReal c 1 (v 0))
        (volume : Measure (Fin 1 → ℝ)) := fun c ↦
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (ProbabilityTheory.integrable_gaussianPDFReal c 1)
  have h_comp_val : ∀ c : ℝ,
      ∫ v : Fin 1 → ℝ, ProbabilityTheory.gaussianPDFReal c 1 (v 0)
        ∂(volume : Measure (Fin 1 → ℝ)) = 1 := fun c ↦
    (hmp.integral_comp' (ProbabilityTheory.gaussianPDFReal c 1)).trans
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one c one_ne_zero)
  have h_mix_eq : ∀ (P' : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ)) (v : Fin 1 → ℝ),
      mixDensity f P' v =
        (P' : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₁} * f v q₁ +
          (P' : Measure ({(1 : ℝ), 2} : Set ℝ)).real {q₂} * f v q₂ :=
    fun P' v ↦ hint_two P' (f v)
  have h_norm : ∀ P' : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
      ∫ v, mixDensity f P' v ∂(volume : Measure (Fin 1 → ℝ)) = 1 := by
    intro P'
    have hfun : mixDensity f P' = fun v ↦
        (P' : Measure _).real {q₁} * f v q₁ + (P' : Measure _).real {q₂} * f v q₂ :=
      funext (h_mix_eq P')
    rw [hfun, integral_add ((h_comp_int 1).const_mul _) ((h_comp_int 2).const_mul _),
      integral_const_mul, integral_const_mul, h_comp_val 1, h_comp_val 2]
    linarith [hsum P']
  have h_id : IsCdfIdentifiable f (volume : Measure (Fin 1 → ℝ)) P₀ := by
    intro P₁ hP₁_ne
    let z : Fin 1 → ℝ := fun _ ↦ 1
    refine ⟨z, ?_⟩
    have hpre_z : e ⁻¹' Set.Iic (1 : ℝ) = Set.Iic z := by
      ext v
      simp only [mem_preimage, mem_Iic, e, MeasurableEquiv.funUnique_apply, Pi.le_def, z]
      exact ⟨fun h i ↦ by simpa [Subsingleton.elim i 0] using h, fun h ↦ h 0⟩
    have h_cdf_c : ∀ c : ℝ,
        ∫ v in Set.Iic z, ProbabilityTheory.gaussianPDFReal c 1 (v 0)
          ∂(volume : Measure (Fin 1 → ℝ)) =
        ∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal c 1 x := by
      intro c
      have h := hmp.setIntegral_preimage_emb e.measurableEmbedding
        (ProbabilityTheory.gaussianPDFReal c 1) (Set.Iic (1 : ℝ))
      rw [hpre_z] at h
      exact h
    have h_cdf_mix : ∀ P' : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
        ∫ v in Set.Iic z, mixDensity f P' v ∂(volume : Measure (Fin 1 → ℝ)) =
          (P' : Measure _).real {q₁} *
            (∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 1 1 x) +
          (1 - (P' : Measure _).real {q₁}) *
            (∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 2 1 x) := by
      intro P'
      have hfun : mixDensity f P' = fun v ↦
          (P' : Measure _).real {q₁} * f v q₁ + (P' : Measure _).real {q₂} * f v q₂ :=
        funext (h_mix_eq P')
      rw [hfun, integral_add ((h_comp_int 1).const_mul _).integrableOn
        ((h_comp_int 2).const_mul _).integrableOn,
        integral_const_mul, integral_const_mul, h_cdf_c 1, h_cdf_c 2]
      have hw₂ : (P' : Measure _).real {q₂} = 1 - (P' : Measure _).real {q₁} := by
        linarith [hsum P']
      rw [hw₂]
    rw [h_cdf_mix P₁, h_cdf_mix P₀]
    intro h_eq_cdf
    have hsep : 0 < (∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 1 1 x) -
        (∫ x in Set.Iic (1 : ℝ), ProbabilityTheory.gaussianPDFReal 2 1 x) :=
      sub_pos.mpr gaussian_Iic_two_lt_one
    have hw_eq : (P₁ : Measure _).real {q₁} = (P₀ : Measure _).real {q₁} := by nlinarith
    exact hP₁_ne (huniq P₁ P₀ hw_eq)
  let μ₀ : Measure (Fin 1 → ℝ) := subjectLaw (volume : Measure (Fin 1 → ℝ)) (mixDensity f P₀)
  have : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_subjectLaw (mixDensity_nonneg hf_nonneg P₀) (h_norm P₀)
  have h_kw : ∀ P : MeasureTheory.ProbabilityMeasure ({(1 : ℝ), 2} : Set ℝ),
      ∃ ε₀ > 0, Integrable (fun v ↦ max (Real.log (ballSupDensity f P ε₀ v /
        mixDensity f P₀ v)) 0) μ₀ := by
    intro P
    refine ⟨1, zero_lt_one, ?_⟩
    obtain ⟨_, hg₀_meas, _, hg₀_pos⟩ := mixDensity_regularity hf_pos hf_cont hf_meas P₀
    have hmeas : Measurable (fun v ↦ max (Real.log (ballSupDensity f P 1 v /
        mixDensity f P₀ v)) 0) :=
      (Real.measurable_log.comp
        ((measurable_ballSupDensity hf_nonneg hf_cont hf_meas P zero_lt_one).div hg₀_meas)).max
        measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log 2)
      (Eventually.of_forall fun v ↦ ?_)
    have hsup_le : ballSupDensity f P 1 v ≤ 2 * mixDensity f P₀ v := by
      refine csSup_le ⟨mixDensity f P v, P, by simp, rfl⟩ ?_
      rintro _ ⟨P', -, rfl⟩
      dsimp only
      rw [h_mix_eq P' v, h_mix_eq P₀ v, hP₀_q₁_real, hP₀_q₂_real]
      have hw₁_le : (P' : Measure _).real {q₁} ≤ 1 := by
        linarith [hsum P', measureReal_nonneg (μ := (P' : Measure _)) (s := {q₂})]
      have hw₂_le : (P' : Measure _).real {q₂} ≤ 1 := by
        linarith [hsum P', measureReal_nonneg (μ := (P' : Measure _)) (s := {q₁})]
      have hf1 : 0 < f v q₁ := hf_pos v q₁
      have hf2 : 0 < f v q₂ := hf_pos v q₂
      nlinarith
    have hratio_le : ballSupDensity f P 1 v / mixDensity f P₀ v ≤ 2 :=
      (div_le_iff₀ (hg₀_pos v)).mpr hsup_le
    have hratio_pos : 0 < ballSupDensity f P 1 v / mixDensity f P₀ v :=
      div_pos (ballSupDensity_pos hf_pos hf_cont P zero_lt_one v) (hg₀_pos v)
    have hlog_le : Real.log (ballSupDensity f P 1 v / mixDensity f P₀ v) ≤ Real.log 2 :=
      Real.log_le_log hratio_pos hratio_le
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le hlog_le (Real.log_nonneg (by norm_num))
  let P_meas : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let Y : ℕ → (ℕ → Fin 1 → ℝ) → (Fin 1 → ℝ) := fun i ω ↦ ω i
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply i
  have hY_indep : ProbabilityTheory.iIndepFun Y P_meas :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hY_law : ∀ i, Measure.map (Y i) P_meas = μ₀ :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ ↦ μ₀) i
  have h_mle_res := kiefer_wolfowitz_measurable_mle_consistency hf_nonneg hf_cont hf_meas h_norm
    h_id h_kw hY_meas hY_indep hY_law
  exact ⟨P_meas, inferInstance, f, P₀, Y, hP₀_nonDirac, hf_nonneg, hf_cont, hf_meas, h_norm,
    h_id, h_kw, hY_meas, hY_indep, hY_law, h_mle_res⟩

end ConsistencyWitness

end Papers.arxiv_2304_12327
