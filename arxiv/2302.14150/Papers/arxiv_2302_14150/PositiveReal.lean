module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich,
   "Decoupling Maximal Inequalities", arXiv:2302.14150 (main.tex),
   https://arxiv.org/abs/2302.14150. Original paper copyright (c) 2023-2024 Aryeh Kontorovich,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied. See
   Papers/arxiv-2302.14150/README.md. -/

public import PaperLib.Probability.Independence.NegativeAssociation

import Mathlib.MeasureTheory.Integral.Layercake
import Papers.arxiv_2302_14150.BernoulliDecoupling

/-!
# Positive Real Decoupling Maximal Inequalities

This module formalizes Section 3 ("Positive real case") of Aryeh Kontorovich,
*Decoupling Maximal Inequalities* (`arXiv:2302.14150`).

Given a finite collection of almost-everywhere nonnegative integrable real-valued random variables
$(X_i)_{i \in \iota}$ on a probability space $(\Omega, P)$ and a mutually independent collection
$(X'_i)_{i \in \iota}$ on $(\Omega', Q)$ with matching marginal distributions
($X'_i \stackrel{d}{=} X_i$ for every $i \in \iota$), integrating the Bernoulli upper-tail
indicators $Y_i(t) = \mathbf{1}_{\{X_i > t\}}$ and $Y'_i(t) = \mathbf{1}_{\{X'_i > t\}}$ over
$t \in (0, \infty)$ lifts the Bernoulli decoupling bounds to expected maxima:

1. **Finite-maximum integrability and layer-cake tail representation**: integrability and
   almost-everywhere nonnegativity of pointwise finite suprema, Lebesgue integrability of the
   strict upper-tail function $t \mapsto \mu.\mathrm{real}\{\omega \mid t < f(\omega)\}$ on
   $(0, \infty)$, and the Bochner tail identity
   $\int \max_{i \in \iota} X_i \,\mathrm{d}\mu =
   \int_{(0, \infty)} \mu.\mathrm{real}\{\omega \mid t < \max_{i \in \iota} X_i\} \,\mathrm{d}t$.
2. **Upper decoupling for nonnegative integrable maxima**: without any dependence assumption on
   $(X_i)_{i \in \iota}$,
   $\mathbb{E}[\max_{i \in \iota} X_i] \le \frac{\mathrm{e}}{\mathrm{e} - 1}
   \mathbb{E}[\max_{i \in \iota} X'_i]$.
3. **Lower decoupling under pairwise independence**: when $(X_i)_{i \in \iota}$ is pairwise
   independent under $P$,
   $\frac{1}{2} \mathbb{E}[\max_{i \in \iota} X'_i] \le \mathbb{E}[\max_{i \in \iota} X_i]$.
4. **Negative upper orthant and negative association relaxations**: the lower bound
   $\frac{1}{2} \mathbb{E}[\max_{i \in \iota} X'_i] \le \mathbb{E}[\max_{i \in \iota} X_i]$
   continues to hold under the diagonal upper-tail sub-multiplicativity condition
   $P(X_i > t, X_j > t) \le P(X_i > t) P(X_j > t)$ for all $i \ne j$ and $t > 0$, and hence under
   full pairwise negative upper orthant dependence as well as Joag-Dev–Proschan negative
   association (`ProbabilityTheory.IsNegAssociated`).
5. **Intended-domain and strict-weakness witnesses**: a $4$-atom bivariate law on `Fin 2`
   satisfying diagonal negative upper orthant dependence for all $t > 0$ while refuting full
   pairwise negative upper orthant dependence and negative association, together with a multi-level
   non-Bernoulli pairwise-independent family on `Fin 3` that is not mutually independent.

## Main declarations

- `Papers.«arxiv-2302.14150».integrable_finsetSup'`,
  `Papers.«arxiv-2302.14150».ae_nonneg_finsetSup'`,
  `Papers.«arxiv-2302.14150».integrableOn_Ioi_measureReal_gt`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_eq_setIntegral_measureReal_gt`:
  integrability, nonnegativity, upper-tail integrability on $(0, \infty)$, and layer-cake tail
  representation for finite maxima.
- `Papers.«arxiv-2302.14150».integral_finsetSup'_le_exp_div_sub_one_mul`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_le_exp_div_sub_one_mul_of_nonneg`:
  upper decoupling inequality with constant $\mathrm{e} / (\mathrm{e} - 1)$ for nonnegative
  integrable random variables.
- `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_pairwise_indepFun`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_pairwise_indepFun_of_nonneg`:
  lower decoupling inequality with constant $1 / 2$ under pairwise independence.
- `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_measureReal_gt_inter_le`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_negUpperOrthant`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_isNegAssociated`:
  lower decoupling relaxations under diagonal negative upper orthant dependence, full pairwise
  negative upper orthant dependence, and negative association.
- `Papers.«arxiv-2302.14150».exists_diagNegUpperOrthant_not_negUpperOrthant_witness`,
  `Papers.«arxiv-2302.14150».exists_pairwise_not_iIndepFun_posReal_decoupling_witness`:
  concrete probability witnesses demonstrating strict weakness of diagonal negative upper orthant
  dependence and multi-valued pairwise-independent non-mutual-independence decoupling.

## Source correspondence

- Section 3, layer-cake reduction (`main.tex`, lines 640–656, 673–709):
  `Papers.«arxiv-2302.14150».integrable_finsetSup'`,
  `Papers.«arxiv-2302.14150».ae_nonneg_finsetSup'`,
  `Papers.«arxiv-2302.14150».integrableOn_Ioi_measureReal_gt`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_eq_setIntegral_measureReal_gt`.
- Proposition 3 (`\label{prop:pinelis-cont}`, `main.tex`, lines 657–711):
  `Papers.«arxiv-2302.14150».integral_finsetSup'_le_exp_div_sub_one_mul`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_le_exp_div_sub_one_mul_of_nonneg`.
- Proposition 4 (`\label{prop:main-cont}`, `main.tex`, lines 713–736):
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_pairwise_indepFun`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_pairwise_indepFun_of_nonneg`,
  `Papers.«arxiv-2302.14150».exists_pairwise_not_iIndepFun_posReal_decoupling_witness`.
- Section 3, "Relaxing pairwise independence" (`main.tex`, lines 738–749):
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_measureReal_gt_inter_le`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_negUpperOrthant`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_isNegAssociated`,
  `Papers.«arxiv-2302.14150».exists_diagNegUpperOrthant_not_negUpperOrthant_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_14150

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Finite-maximum integrability, layer-cake tail representation, and Bernoulli bridge -/

section LayercakeAndThresholdBridge

/-- The pointwise supremum `fun ω ↦ s.sup' hs (fun i ↦ X i ω)` of a nonempty finite family of
integrable real-valued functions `(X i)_{i ∈ s}` on `(Ω, μ)` is integrable. -/
theorem integrable_finsetSup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Integrable (X i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have hfun : (fun ω ↦ (insert a ∅ : Finset ι).sup' hs (fun i ↦ X i ω)) = X a := by
        ext ω
        simp
      rw [hfun]
      exact hX a (Finset.mem_singleton_self a)
    · simp only [Finset.sup'_insert ht]
      exact (hX a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

/-- If `(X i)_{i ∈ s}` is a nonempty finite family of `μ`-almost everywhere nonnegative
real-valued functions, then its pointwise supremum `fun ω ↦ s.sup' hs (fun i ↦ X i ω)` is
`μ`-almost everywhere nonnegative. -/
theorem ae_nonneg_finsetSup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, 0 ≤ᵐ[μ] X i) :
    0 ≤ᵐ[μ] fun ω ↦ s.sup' hs (fun i ↦ X i ω) := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX] with ω hω
  obtain ⟨i₀, hi₀⟩ := hs
  exact le_trans (hω i₀ hi₀) (Finset.le_sup' (fun i ↦ X i ω) hi₀)

/-- For any integrable `μ`-almost everywhere nonnegative function `f : Ω → ℝ` on `(Ω, μ)`, its
strict upper-tail measure function `fun t : ℝ ↦ μ.real {ω | t < f ω}` is integrable on `(0, ∞)`
with respect to Lebesgue measure. -/
theorem integrableOn_Ioi_measureReal_gt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) (hnn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun t : ℝ ↦ μ.real {ω | t < f ω}) (Set.Ioi 0) volume := by
  have hmeas : Measurable fun t : ℝ ↦ μ.real {ω | t < f ω} :=
    (Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ h ↦ lt_of_le_of_lt hst h).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)]
  have hcongr : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (μ.real {ω | t < f ω}) =
      ∫⁻ t in Set.Ioi 0, μ {ω | t < f ω} :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      ENNReal.ofReal_toReal (hf.measure_gt_lt_top ht).ne
  rw [hcongr, ← lintegral_eq_lintegral_meas_lt μ hnn hf.aemeasurable]
  exact hf.lintegral_lt_top

/-- **Layer-cake tail representation of the expected finite maximum**: for a finite family
`(X i)_{i : ι}` on a nonempty index type `ι` with `0 ≤ᵐ[μ] X i` and `Integrable (X i) μ`,
`∫ ω, sup'_i X_i(ω) ∂μ = ∫ t in Set.Ioi 0, μ.real {ω | t < sup'_i X_i(ω)}`. -/
theorem integral_finsetSup'_eq_setIntegral_measureReal_gt
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hX_nn : ∀ i, 0 ≤ᵐ[μ] X i) (hX_int : ∀ i, Integrable (X i) μ) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂μ) =
      ∫ t in Set.Ioi 0,
        μ.real {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)} :=
  (integrable_finsetSup' Finset.univ_nonempty fun i _ ↦ hX_int i).integral_eq_integral_meas_lt
    (ae_nonneg_finsetSup' Finset.univ_nonempty fun i _ ↦ hX_nn i)

private lemma posReal_integrableOn_Ioi_measureReal_gt_sup'
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hX_nn : ∀ i, 0 ≤ᵐ[μ] X i) (hX_int : ∀ i, Integrable (X i) μ) :
    IntegrableOn
      (fun t : ℝ ↦ μ.real {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)})
      (Set.Ioi 0) volume :=
  integrableOn_Ioi_measureReal_gt
    (integrable_finsetSup' Finset.univ_nonempty fun i _ ↦ hX_int i)
    (ae_nonneg_finsetSup' Finset.univ_nonempty fun i _ ↦ hX_nn i)

private lemma posReal_ae_nonneg_of_identDistrib
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i, 0 ≤ᵐ[P] X i) (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P) :
    ∀ i, 0 ≤ᵐ[Q] X' i :=
  fun i ↦ (h_ident i).symm.ae_snd (p := (0 ≤ ·)) measurableSet_Ici (hX_nn i)

private lemma posReal_integrable_of_identDistrib
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_int : ∀ i, Integrable (X i) P) (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P) :
    ∀ i, Integrable (X' i) Q :=
  fun i ↦ (h_ident i).symm.integrable_snd (hX_int i)

private noncomputable def posReal_gtRayIndicator (t : ℝ) : ℝ → ℝ :=
  (Set.Ioi t).indicator (1 : ℝ → ℝ)

private lemma posReal_measurable_gtRayIndicator (t : ℝ) :
    Measurable (posReal_gtRayIndicator t) :=
  measurable_const.indicator measurableSet_Ioi

private noncomputable def posReal_gtIndicator {Ω : Type*} (X : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  posReal_gtRayIndicator t ∘ X

private lemma posReal_gtIndicator_eq_indicator {Ω : Type*} (X : Ω → ℝ) (t : ℝ) :
    posReal_gtIndicator X t = {ω | t < X ω}.indicator (1 : Ω → ℝ) := by
  ext ω
  by_cases h : t < X ω <;> simp [posReal_gtIndicator, posReal_gtRayIndicator, h]

private lemma posReal_gtIndicator_nonneg {Ω : Type*} (X : Ω → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ posReal_gtIndicator X t ω := by
  rw [posReal_gtIndicator_eq_indicator]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private noncomputable def posReal_tailProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (t : ℝ) : unitInterval :=
  ⟨P.real {ω | t < X ω}, by simp⟩

private lemma posReal_coe_tailProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (t : ℝ) :
    (posReal_tailProb P X t : ℝ) = P.real {ω | t < X ω} :=
  rfl

private lemma posReal_hasLaw_gtIndicator_snd
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {X' : Ω' → ℝ} (h_ident : IdentDistrib X' X Q P) (t : ℝ) :
    HasLaw (posReal_gtIndicator X t) Ber((1 : ℝ), 0, posReal_tailProb P X t) P := by
  rw [posReal_gtIndicator_eq_indicator]
  exact hasLaw_indicator_one_bernoulliMeasure
    (h_ident.aemeasurable_snd.nullMeasurable measurableSet_Ioi)

private lemma posReal_hasLaw_gtIndicator_fst
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {X' : Ω' → ℝ} (h_ident : IdentDistrib X' X Q P) (t : ℝ) :
    HasLaw (posReal_gtIndicator X' t) Ber((1 : ℝ), 0, posReal_tailProb P X t) Q :=
  (h_ident.symm.comp (posReal_measurable_gtRayIndicator t)).hasLaw
    (posReal_hasLaw_gtIndicator_snd h_ident t)

private lemma posReal_iIndepFun_gtIndicator
    {Ω' ι : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {X' : ι → Ω' → ℝ}
    (h_indep : iIndepFun X' Q) (t : ℝ) :
    iIndepFun (fun i ↦ posReal_gtIndicator (X' i) t) Q :=
  h_indep.comp (fun _ ↦ posReal_gtRayIndicator t) (fun _ ↦ posReal_measurable_gtRayIndicator t)

private lemma posReal_pairwise_indepFun_gtIndicator
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (t : ℝ) :
    Pairwise fun i j ↦ IndepFun (posReal_gtIndicator (X i) t) (posReal_gtIndicator (X j) t) P :=
  fun _ _ hij ↦ (h_pair hij).comp (posReal_measurable_gtRayIndicator t)
    (posReal_measurable_gtRayIndicator t)

private lemma posReal_setOf_lt_finsetSup'_eq_sum_pos
    {Ω ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ) (t : ℝ) :
    {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)} =
      {ω | 0 < ∑ i, posReal_gtIndicator (X i) t ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff, Finset.mem_univ, true_and]
  rw [Finset.sum_pos_iff_of_nonneg fun i _ ↦ posReal_gtIndicator_nonneg (X i) t ω]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩⟩
  · rw [posReal_gtIndicator_eq_indicator, Set.indicator_of_mem hi, Pi.one_apply]
    exact zero_lt_one
  · by_contra hle
    rw [posReal_gtIndicator_eq_indicator, Set.indicator_of_notMem hle] at hi
    exact lt_irrefl 0 hi

private lemma posReal_integral_mul_gtIndicator_eq_measureReal_inter
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) (t : ℝ) :
    (∫ ω, posReal_gtIndicator f t ω * posReal_gtIndicator g t ω ∂P) =
      P.real {ω | t < f ω ∧ t < g ω} := by
  let S : Set Ω := {ω | t < hf.mk f ω ∧ t < hg.mk g ω}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const hf.measurable_mk).inter
      (measurableSet_lt measurable_const hg.measurable_mk)
  have hS_ae : ({ω | t < f ω ∧ t < g ω} : Set Ω) =ᵐ[P] S := by
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω hωf hωg
    simp [S, hωf, hωg]
  have hfun_ae : (fun ω ↦ posReal_gtIndicator f t ω * posReal_gtIndicator g t ω) =ᵐ[P]
      S.indicator (1 : Ω → ℝ) := by
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω hωf hωg
    rw [posReal_gtIndicator_eq_indicator, posReal_gtIndicator_eq_indicator]
    have hmemf : ω ∈ {ω' | t < f ω'} ↔ t < hf.mk f ω := by simp [Set.mem_ofPred_eq, hωf]
    have hmemg : ω ∈ {ω' | t < g ω'} ↔ t < hg.mk g ω := by simp [Set.mem_ofPred_eq, hωg]
    by_cases h1 : t < hf.mk f ω <;> by_cases h2 : t < hg.mk g ω
    · rw [Set.indicator_of_mem (hmemf.mpr h1), Set.indicator_of_mem (hmemg.mpr h2),
        Set.indicator_of_mem (show ω ∈ S from ⟨h1, h2⟩)]
      simp
    · rw [Set.indicator_of_notMem (mt hmemg.mp h2), mul_zero,
        Set.indicator_of_notMem (show ω ∉ S from fun hS ↦ h2 hS.2)]
    · rw [Set.indicator_of_notMem (mt hmemf.mp h1), zero_mul,
        Set.indicator_of_notMem (show ω ∉ S from fun hS ↦ h1 hS.1)]
    · rw [Set.indicator_of_notMem (mt hmemf.mp h1), zero_mul,
        Set.indicator_of_notMem (show ω ∉ S from fun hS ↦ h1 hS.1)]
  rw [integral_congr_ae hfun_ae, integral_indicator_one hS_meas, measureReal_congr hS_ae]

end LayercakeAndThresholdBridge

/-! ### 2. Upper decoupling for nonnegative integrable random variables -/

section UpperDecoupling

/-- **Upper decoupling maximal inequality for nonnegative integrable random variables**: if
`(X i)_{i : ι}` is a finite family on a nonempty index type `ι` of `P`-almost everywhere
nonnegative integrable real random variables and `(X' i)_{i : ι}` is a mutually independent family
on `(Ω', Q)` with `IdentDistrib (X' i) (X i) Q P` for every `i`, then
`∫ ω, sup'_i X_i(ω) ∂P ≤ (e / (e - 1)) * ∫ ω', sup'_i X'_i(ω') ∂Q`. -/
theorem integral_finsetSup'_le_exp_div_sub_one_mul
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i, 0 ≤ᵐ[P] X i)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_indep : iIndepFun X' Q) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q := by
  have hX'_nn : ∀ i, 0 ≤ᵐ[Q] X' i := posReal_ae_nonneg_of_identDistrib hX_nn h_ident
  have hX'_int : ∀ i, Integrable (X' i) Q := posReal_integrable_of_identDistrib hX_int h_ident
  rw [integral_finsetSup'_eq_setIntegral_measureReal_gt hX_nn hX_int,
    integral_finsetSup'_eq_setIntegral_measureReal_gt hX'_nn hX'_int, ← integral_const_mul]
  refine setIntegral_mono (posReal_integrableOn_Ioi_measureReal_gt_sup' hX_nn hX_int)
    ((posReal_integrableOn_Ioi_measureReal_gt_sup' hX'_nn hX'_int).const_mul _) fun t ↦ ?_
  rw [posReal_setOf_lt_finsetSup'_eq_sum_pos X t, posReal_setOf_lt_finsetSup'_eq_sum_pos X' t]
  exact measureReal_sum_pos_le_exp_div_sub_one_mul
    (fun i ↦ posReal_hasLaw_gtIndicator_snd (h_ident i) t)
    (fun i ↦ posReal_hasLaw_gtIndicator_fst (h_ident i) t)
    (posReal_iIndepFun_gtIndicator h_indep t)

/-- Pointwise-nonnegative convenience form of `integral_finsetSup'_le_exp_div_sub_one_mul`: if
`0 ≤ X i ω` for all `i` and `ω`, `X i` is integrable under `P`, and `(X' i)_{i : ι}` is an
independent copy on `(Ω', Q)`, then
`∫ ω, sup'_i X_i(ω) ∂P ≤ (e / (e - 1)) * ∫ ω', sup'_i X'_i(ω') ∂Q`. -/
theorem integral_finsetSup'_le_exp_div_sub_one_mul_of_nonneg
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_indep : iIndepFun X' Q) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q :=
  integral_finsetSup'_le_exp_div_sub_one_mul
    (fun i ↦ Filter.Eventually.of_forall (hX_nn i)) hX_int h_ident h_indep

end UpperDecoupling

/-! ### 3. Lower decoupling under pairwise independence -/

section PairwiseLowerDecoupling

/-- **Pairwise independent lower decoupling maximal inequality for nonnegative integrable random
variables**: if `(X i)_{i : ι}` is a pairwise independent family on `(Ω, P)` of `P`-almost
everywhere nonnegative integrable real random variables on a nonempty finite index type `ι` and
`(X' i)_{i : ι}` is a mutually independent family on `(Ω', Q)` with `IdentDistrib (X' i) (X i) Q P`
for every `i`, then `(1 / 2) * ∫ ω', sup'_i X'_i(ω') ∂Q ≤ ∫ ω, sup'_i X_i(ω) ∂P`. -/
theorem half_mul_integral_finsetSup'_le_of_pairwise_indepFun
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i, 0 ≤ᵐ[P] X i)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  have hX'_nn : ∀ i, 0 ≤ᵐ[Q] X' i := posReal_ae_nonneg_of_identDistrib hX_nn h_ident
  have hX'_int : ∀ i, Integrable (X' i) Q := posReal_integrable_of_identDistrib hX_int h_ident
  rw [integral_finsetSup'_eq_setIntegral_measureReal_gt hX_nn hX_int,
    integral_finsetSup'_eq_setIntegral_measureReal_gt hX'_nn hX'_int, ← integral_const_mul]
  refine setIntegral_mono
    ((posReal_integrableOn_Ioi_measureReal_gt_sup' hX'_nn hX'_int).const_mul _)
    (posReal_integrableOn_Ioi_measureReal_gt_sup' hX_nn hX_int) fun t ↦ ?_
  rw [posReal_setOf_lt_finsetSup'_eq_sum_pos X t, posReal_setOf_lt_finsetSup'_eq_sum_pos X' t]
  exact half_mul_measureReal_sum_pos_le_of_pairwise_indepFun
    (fun i ↦ posReal_hasLaw_gtIndicator_snd (h_ident i) t)
    (fun i ↦ posReal_hasLaw_gtIndicator_fst (h_ident i) t)
    (posReal_pairwise_indepFun_gtIndicator h_pair t)
    (posReal_iIndepFun_gtIndicator h_indep t)

/-- Pointwise-nonnegative convenience form of
`half_mul_integral_finsetSup'_le_of_pairwise_indepFun` under `0 ≤ X i ω` for all `i` and `ω`. -/
theorem half_mul_integral_finsetSup'_le_of_pairwise_indepFun_of_nonneg
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P :=
  half_mul_integral_finsetSup'_le_of_pairwise_indepFun
    (fun i ↦ Filter.Eventually.of_forall (hX_nn i)) hX_int h_ident h_pair h_indep

end PairwiseLowerDecoupling

/-! ### 4. Relaxing pairwise independence: negative upper orthant dependence and NA -/

section OrthantAndNegativeAssociation

/-- **Lower decoupling under diagonal negative upper orthant dependence**: if `(X i)_{i : ι}` is a
finite family on a nonempty index type `ι` of `P`-almost everywhere nonnegative integrable real
random variables satisfying
`P.real {ω | t < X i ω ∧ t < X j ω} ≤ P.real {ω | t < X i ω} * P.real {ω | t < X j ω}` for all
distinct `i ≠ j` and all `t > 0`, and `(X' i)_{i : ι}` is an independent copy on `(Ω', Q)`, then
`(1 / 2) * ∫ ω', sup'_i X'_i(ω') ∂Q ≤ ∫ ω, sup'_i X_i(ω) ∂P`. -/
theorem half_mul_integral_finsetSup'_le_of_measureReal_gt_inter_le
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i, 0 ≤ᵐ[P] X i)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_orth : ∀ ⦃i j : ι⦄, i ≠ j → ∀ t > 0,
      P.real {ω | t < X i ω ∧ t < X j ω} ≤ P.real {ω | t < X i ω} * P.real {ω | t < X j ω})
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  have hX'_nn : ∀ i, 0 ≤ᵐ[Q] X' i := posReal_ae_nonneg_of_identDistrib hX_nn h_ident
  have hX'_int : ∀ i, Integrable (X' i) Q := posReal_integrable_of_identDistrib hX_int h_ident
  rw [integral_finsetSup'_eq_setIntegral_measureReal_gt hX_nn hX_int,
    integral_finsetSup'_eq_setIntegral_measureReal_gt hX'_nn hX'_int, ← integral_const_mul]
  refine setIntegral_mono_on
    ((posReal_integrableOn_Ioi_measureReal_gt_sup' hX'_nn hX'_int).const_mul _)
    (posReal_integrableOn_Ioi_measureReal_gt_sup' hX_nn hX_int) measurableSet_Ioi fun t ht ↦ ?_
  rw [posReal_setOf_lt_finsetSup'_eq_sum_pos X t, posReal_setOf_lt_finsetSup'_eq_sum_pos X' t]
  refine half_mul_measureReal_sum_pos_le_of_integral_mul_le
    (fun i ↦ posReal_hasLaw_gtIndicator_snd (h_ident i) t)
    (fun i ↦ posReal_hasLaw_gtIndicator_fst (h_ident i) t)
    (posReal_iIndepFun_gtIndicator h_indep t) fun i j hij ↦ ?_
  rw [posReal_integral_mul_gtIndicator_eq_measureReal_inter
    (hX_int i).aemeasurable (hX_int j).aemeasurable t,
    posReal_coe_tailProb, posReal_coe_tailProb]
  exact h_orth hij t ht

/-- **Lower decoupling under pairwise negative upper orthant dependence**: if
`P.real {ω | s < X i ω ∧ t < X j ω} ≤ P.real {ω | s < X i ω} * P.real {ω | t < X j ω}` holds for
all distinct `i ≠ j` and all thresholds `s, t : ℝ`, then
`(1 / 2) * ∫ ω', sup'_i X'_i(ω') ∂Q ≤ ∫ ω, sup'_i X_i(ω) ∂P`. -/
theorem half_mul_integral_finsetSup'_le_of_negUpperOrthant
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i, 0 ≤ᵐ[P] X i)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_orth : ∀ ⦃i j : ι⦄, i ≠ j → ∀ s t : ℝ,
      P.real {ω | s < X i ω ∧ t < X j ω} ≤ P.real {ω | s < X i ω} * P.real {ω | t < X j ω})
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P :=
  half_mul_integral_finsetSup'_le_of_measureReal_gt_inter_le hX_nn hX_int h_ident
    (fun _ _ hij t _ ↦ h_orth hij t t) h_indep

private lemma posReal_negUpperOrthant_of_isNegAssociated
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_na : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P) :
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ s t : ℝ,
      P.real {ω | s < X i ω ∧ t < X j ω} ≤ P.real {ω | s < X i ω} * P.real {ω | t < X j ω} := by
  classical
  intro i j hij s t
  let u : ι → ℝ := fun k ↦ if k = i then s else t
  have hprod := h_na.measureReal_iInter_gt_le_prod hX_meas ({i, j} : Finset ι) u
  have hinter : (⋂ k ∈ ({i, j} : Finset ι), {ω | u k < X k ω}) =
      {ω | s < X i ω ∧ t < X j ω} := by
    ext ω
    simp [u, hij.symm]
  rw [hinter, Finset.prod_pair hij] at hprod
  simpa [u, hij.symm] using hprod

/-- **Lower decoupling for negatively associated nonnegative integrable families**: if
`(X i)_{i : ι}` is negatively associated (`IsNegAssociated X P`), `P`-almost everywhere nonnegative,
and integrable on a nonempty finite index type `ι`, and `(X' i)_{i : ι}` is an independent copy on
`(Ω', Q)`, then `(1 / 2) * ∫ ω', sup'_i X'_i(ω') ∂Q ≤ ∫ ω, sup'_i X_i(ω) ∂P`. -/
theorem half_mul_integral_finsetSup'_le_of_isNegAssociated
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_nn : ∀ i, 0 ≤ᵐ[P] X i)
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (h_na : IsNegAssociated X P)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P :=
  half_mul_integral_finsetSup'_le_of_negUpperOrthant hX_nn hX_int h_ident
    (posReal_negUpperOrthant_of_isNegAssociated h_na fun i ↦ (hX_int i).aemeasurable) h_indep

end OrthantAndNegativeAssociation

/-! ### 5. Non-vacuity and strict-weakness witnesses -/

section BenchmarkWitnesses

private lemma posReal_piMap_identDistrib_and_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) :
    ∃ (Q : Measure (ι → ℝ)), IsProbabilityMeasure Q ∧
      (∀ i, IdentDistrib (fun ω' : ι → ℝ ↦ ω' i) (X i) Q P) ∧
      iIndepFun (fun (i : ι) (ω' : ι → ℝ) ↦ ω' i) Q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let μ : ι → Measure ℝ := fun i ↦ P.map (X i)
  let Q : Measure (ι → ℝ) := Measure.pi μ
  have h_ident : ∀ i, IdentDistrib (fun ω' : ι → ℝ ↦ ω' i) (X i) Q P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (hX_meas i).aemeasurable,
      (measurePreserving_eval μ i).map_eq⟩
  have h_indep : iIndepFun (fun (i : ι) (ω' : ι → ℝ) ↦ ω' i) Q :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  exact ⟨Q, inferInstance, h_ident, h_indep⟩

private lemma posReal_integral_finsetSup'_pos_of_coord_pos
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'}
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX_int : ∀ i, Integrable (X i) P)
    (h_ident : ∀ i, IdentDistrib (X' i) (X i) Q P)
    (i₀ : ι) (hi₀ : 0 < ∫ ω, X i₀ ω ∂P) :
    0 < ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q := by
  have hX'_int : ∀ i, Integrable (X' i) Q := posReal_integrable_of_identDistrib hX_int h_ident
  have hsup_int : Integrable
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω')) Q :=
    integrable_finsetSup' Finset.univ_nonempty fun i _ ↦ hX'_int i
  have hle : (∫ ω', X' i₀ ω' ∂Q) ≤
      ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q :=
    integral_mono (hX'_int i₀) hsup_int fun ω' ↦
      Finset.le_sup' (fun i ↦ X' i ω') (Finset.mem_univ i₀)
  rw [(h_ident i₀).integral_eq] at hle
  exact lt_of_lt_of_le hi₀ hle

private noncomputable def posReal_fourAtomMeasure : Measure (Fin 4) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private lemma posReal_fourAtomMeasure_apply (s : Set (Fin 4)) :
    posReal_fourAtomMeasure s =
      (4 : ℝ≥0∞)⁻¹ * (s.indicator 1 0 + s.indicator 1 1 + s.indicator 1 2 + s.indicator 1 3) := by
  simp only [posReal_fourAtomMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_add, Pi.add_apply, Measure.dirac_apply]

private lemma posReal_fourAtomMeasure_isProbability :
    IsProbabilityMeasure posReal_fourAtomMeasure := by
  constructor
  rw [posReal_fourAtomMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply]
  have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def posReal_diagOrthantVar : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 0
  | 1, 3 => 2

private lemma posReal_diagOrthantVar_nonneg (i : Fin 2) (ω : Fin 4) :
    0 ≤ posReal_diagOrthantVar i ω := by
  fin_cases i <;> fin_cases ω <;> norm_num [posReal_diagOrthantVar]

private lemma posReal_diagOrthantVar_zero_le_one (ω : Fin 4) :
    posReal_diagOrthantVar 0 ω ≤ 1 := by
  fin_cases ω <;> norm_num [posReal_diagOrthantVar]

private lemma posReal_diagOrthant_zero_one {t : ℝ} (ht : 0 < t) :
    posReal_fourAtomMeasure.real
        {ω | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} ≤
      posReal_fourAtomMeasure.real {ω | t < posReal_diagOrthantVar 0 ω} *
        posReal_fourAtomMeasure.real {ω | t < posReal_diagOrthantVar 1 ω} := by
  by_cases ht1 : 1 ≤ t
  · have hempty :
        {ω : Fin 4 | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0 _
      linarith [posReal_diagOrthantVar_zero_le_one ω]
    rw [hempty, measureReal_empty]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · push Not at ht1
    have hjoint : posReal_fourAtomMeasure.real
        {ω | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} = 1 / 4 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      have h0 : (0 : Fin 4) ∉
          {ω | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        intro h
        linarith [h.1]
      have h1 : (1 : Fin 4) ∉
          {ω | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        intro h
        linarith [h.1]
      have h2 : (2 : Fin 4) ∉
          {ω | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        intro h
        linarith [h.2]
      have h3 : (3 : Fin 4) ∈
          {ω | t < posReal_diagOrthantVar 0 ω ∧ t < posReal_diagOrthantVar 1 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        exact ⟨ht1, by linarith⟩
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
      norm_num
    have hm0 : posReal_fourAtomMeasure.real {ω | t < posReal_diagOrthantVar 0 ω} = 1 / 2 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      have h0 : (0 : Fin 4) ∉ {ω | t < posReal_diagOrthantVar 0 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        linarith
      have h1 : (1 : Fin 4) ∉ {ω | t < posReal_diagOrthantVar 0 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        linarith
      have h2 : (2 : Fin 4) ∈ {ω | t < posReal_diagOrthantVar 0 ω} := by
        simpa [Set.mem_ofPred_eq, posReal_diagOrthantVar] using ht1
      have h3 : (3 : Fin 4) ∈ {ω | t < posReal_diagOrthantVar 0 ω} := by
        simpa [Set.mem_ofPred_eq, posReal_diagOrthantVar] using ht1
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      norm_num
    have hm1 : posReal_fourAtomMeasure.real {ω | t < posReal_diagOrthantVar 1 ω} = 3 / 4 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      have h0 : (0 : Fin 4) ∈ {ω | t < posReal_diagOrthantVar 1 ω} := by
        simpa [Set.mem_ofPred_eq, posReal_diagOrthantVar] using ht1
      have h1 : (1 : Fin 4) ∈ {ω | t < posReal_diagOrthantVar 1 ω} := by
        simpa [Set.mem_ofPred_eq, posReal_diagOrthantVar] using ht1
      have h2 : (2 : Fin 4) ∉ {ω | t < posReal_diagOrthantVar 1 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        linarith
      have h3 : (3 : Fin 4) ∈ {ω | t < posReal_diagOrthantVar 1 ω} := by
        simp only [Set.mem_ofPred_eq, posReal_diagOrthantVar]
        linarith
      rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
      norm_num
    rw [hjoint, hm0, hm1]
    norm_num

/-- **Strict-weakness witness for diagonal negative upper orthant dependence**: there exist a
bivariate nonnegative integrable family `(X i)_{i : Fin 2}` on `(Ω, P)` and an independent copy
`(X' i)_{i : Fin 2}` on `(Ω', Q)` such that diagonal upper-tail sub-multiplicativity
`P.real {ω | t < X i ω ∧ t < X j ω} ≤ P.real {ω | t < X i ω} * P.real {ω | t < X j ω}` holds for
all `i ≠ j` and `t > 0`, whereas full pairwise negative upper orthant dependence and negative
association (`IsNegAssociated X P`) both fail, and the factor-`1 / 2` lower decoupling inequality
holds with strictly positive expected maximum. -/
theorem exists_diagNegUpperOrthant_not_negUpperOrthant_witness :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (Q : Measure Ω') (_ : IsProbabilityMeasure P)
      (_ : IsProbabilityMeasure Q) (X : Fin 2 → Ω → ℝ) (X' : Fin 2 → Ω' → ℝ),
      (∀ i ω, 0 ≤ X i ω) ∧
      (∀ i, Integrable (X i) P) ∧
      (∀ i, IdentDistrib (X' i) (X i) Q P) ∧
      iIndepFun X' Q ∧
      (∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ t > 0,
        P.real {ω | t < X i ω ∧ t < X j ω} ≤
          P.real {ω | t < X i ω} * P.real {ω | t < X j ω}) ∧
      ¬ (∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ s t : ℝ,
        P.real {ω | s < X i ω ∧ t < X j ω} ≤
          P.real {ω | s < X i ω} * P.real {ω | t < X j ω}) ∧
      ¬ IsNegAssociated X P ∧
      0 < (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ∧
      (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  let P : Measure (Fin 4) := posReal_fourAtomMeasure
  have hP_prob : IsProbabilityMeasure P := posReal_fourAtomMeasure_isProbability
  let X : Fin 2 → Fin 4 → ℝ := posReal_diagOrthantVar
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_int : ∀ i, Integrable (X i) P := fun _ ↦ Integrable.of_finite
  obtain ⟨Q, hQ_prob, h_ident, h_indep⟩ := posReal_piMap_identDistrib_and_iIndepFun P hX_meas
  let X' : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω' ↦ ω' i
  have h_diag : ∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ t > 0,
      P.real {ω | t < X i ω ∧ t < X j ω} ≤
        P.real {ω | t < X i ω} * P.real {ω | t < X j ω} := by
    intro i j hij t ht
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact posReal_diagOrthant_zero_one ht
    · change P.real {ω | t < X 1 ω ∧ t < X 0 ω} ≤
        P.real {ω | t < X 1 ω} * P.real {ω | t < X 0 ω}
      have hcomm : {ω : Fin 4 | t < X 1 ω ∧ t < X 0 ω} =
          {ω : Fin 4 | t < X 0 ω ∧ t < X 1 ω} := by
        ext ω
        exact and_comm
      rw [hcomm, mul_comm]
      exact posReal_diagOrthant_zero_one ht
    · exact absurd rfl hij
  have h_not_full : ¬ (∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ s t : ℝ,
      P.real {ω | s < X i ω ∧ t < X j ω} ≤
        P.real {ω | s < X i ω} * P.real {ω | t < X j ω}) := by
    intro hfull
    have hbad := hfull (by decide : (0 : Fin 2) ≠ 1) (1 / 2) (3 / 2)
    have hj : P.real {ω | (1 / 2 : ℝ) < X 0 ω ∧ (3 / 2 : ℝ) < X 1 ω} = 1 / 4 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      have h0 : (0 : Fin 4) ∉ {ω | (1 / 2 : ℝ) < X 0 ω ∧ (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h1 : (1 : Fin 4) ∉ {ω | (1 / 2 : ℝ) < X 0 ω ∧ (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h2 : (2 : Fin 4) ∉ {ω | (1 / 2 : ℝ) < X 0 ω ∧ (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h3 : (3 : Fin 4) ∈ {ω | (1 / 2 : ℝ) < X 0 ω ∧ (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
      norm_num
    have hm0 : P.real {ω | (1 / 2 : ℝ) < X 0 ω} = 1 / 2 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      have h0 : (0 : Fin 4) ∉ {ω | (1 / 2 : ℝ) < X 0 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h1 : (1 : Fin 4) ∉ {ω | (1 / 2 : ℝ) < X 0 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h2 : (2 : Fin 4) ∈ {ω | (1 / 2 : ℝ) < X 0 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h3 : (3 : Fin 4) ∈ {ω | (1 / 2 : ℝ) < X 0 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      norm_num
    have hm1 : P.real {ω | (3 / 2 : ℝ) < X 1 ω} = 1 / 4 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      have h0 : (0 : Fin 4) ∉ {ω | (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h1 : (1 : Fin 4) ∉ {ω | (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h2 : (2 : Fin 4) ∉ {ω | (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      have h3 : (3 : Fin 4) ∈ {ω | (3 / 2 : ℝ) < X 1 ω} := by
        norm_num [Set.mem_ofPred_eq, X, posReal_diagOrthantVar]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
      norm_num
    rw [hj, hm0, hm1] at hbad
    norm_num at hbad
  have h_not_na : ¬ IsNegAssociated X P := fun hna ↦
    h_not_full (posReal_negUpperOrthant_of_isNegAssociated hna fun i ↦ (hX_int i).aemeasurable)
  have hmean0 : 0 < ∫ ω, X 0 ω ∂P := by
    rw [integral_fintype (hX_int 0), Fin.sum_univ_four]
    have hs (k : Fin 4) : P.real {k} = 1 / 4 := by
      rw [measureReal_def, posReal_fourAtomMeasure_apply]
      fin_cases k <;> norm_num
    simp only [hs, smul_eq_mul, X, posReal_diagOrthantVar]
    norm_num
  have hQ_pos : 0 < ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q :=
    posReal_integral_finsetSup'_pos_of_coord_pos hX_int h_ident 0 hmean0
  have hdec := half_mul_integral_finsetSup'_le_of_measureReal_gt_inter_le
    (fun i ↦ Filter.Eventually.of_forall (posReal_diagOrthantVar_nonneg i))
    hX_int h_ident h_diag h_indep
  exact ⟨Fin 4, Fin 2 → ℝ, inferInstance, inferInstance, P, Q, hP_prob, hQ_prob,
    X, X', posReal_diagOrthantVar_nonneg, hX_int, h_ident, h_indep, h_diag, h_not_full,
    h_not_na, hQ_pos, hdec⟩

private def posReal_scaledXorVar (i : Fin 3) (ω : Bool × Bool) : ℝ :=
  if xorTriple i ω then ((i : ℕ) + 1 : ℝ) else 0

private lemma posReal_scaledXorVar_nonneg (i : Fin 3) (ω : Bool × Bool) :
    0 ≤ posReal_scaledXorVar i ω := by
  dsimp [posReal_scaledXorVar]
  split_ifs
  · positivity
  · exact le_rfl

private lemma posReal_measurable_decide_pos : Measurable fun r : ℝ ↦ decide (0 < r) := by
  intro s _
  have hIoi : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · convert MeasurableSet.univ
    ext r
    by_cases hr : 0 < r <;> simp [hr, ht, hf]
  · convert hIoi
    ext r
    by_cases hr : 0 < r <;> simp [hr, ht, hf]
  · convert hIoi.compl
    ext r
    by_cases hr : 0 < r
    · simp [hr, ht]
    · simp [hr, not_lt.mp hr, hf]
  · convert MeasurableSet.empty
    ext r
    by_cases hr : 0 < r <;> simp [hr, ht, hf]

/-- **Intended-domain multi-level witness for positive-real decoupling**: scaling Bernstein's
exclusive-or triple on `(Bool × Bool, bernsteinTwoCoinMeasure)` by coordinate weights `1, 2, 3`
produces a genuinely non-`{0, 1}`-valued (`0 < P.real {ω | 1 < X 2 ω}` and `∃ ω, X 2 ω = 3`)
nonnegative integrable family on `Fin 3` that is pairwise independent yet not mutually independent,
together with an independent copy `(X' i)_{i : Fin 3}` satisfying `0 < ∫ ω', sup'_i X'_i(ω') ∂Q`
and both the `e / (e - 1)` upper decoupling inequality and the `1 / 2` lower decoupling
inequality. -/
theorem exists_pairwise_not_iIndepFun_posReal_decoupling_witness :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (Q : Measure Ω') (_ : IsProbabilityMeasure P)
      (_ : IsProbabilityMeasure Q) (X : Fin 3 → Ω → ℝ) (X' : Fin 3 → Ω' → ℝ),
      (∀ i ω, 0 ≤ X i ω) ∧
      (∀ i, Integrable (X i) P) ∧
      (∀ i, IdentDistrib (X' i) (X i) Q P) ∧
      Pairwise (fun i j ↦ IndepFun (X i) (X j) P) ∧
      ¬ iIndepFun X P ∧
      iIndepFun X' Q ∧
      (∃ ω, X 2 ω = 3) ∧
      0 < P.real {ω | 1 < X 2 ω} ∧
      0 < (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ∧
      (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) ≤
        (Real.exp 1 / (Real.exp 1 - 1)) *
          (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ∧
      (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  let P : Measure (Bool × Bool) := bernsteinTwoCoinMeasure
  let X : Fin 3 → (Bool × Bool) → ℝ := posReal_scaledXorVar
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_int : ∀ i, Integrable (X i) P := fun _ ↦ Integrable.of_finite
  obtain ⟨Q, hQ_prob, h_ident, h_indep⟩ := posReal_piMap_identDistrib_and_iIndepFun P hX_meas
  let X' : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω' ↦ ω' i
  have h_tup2 : IsTuplewiseIndepFun 2 X P :=
    isTuplewiseIndepFun_two_xorTriple.comp
      (fun i (b : Bool) ↦ if b then ((i : ℕ) + 1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete)
  have h_pair : Pairwise (fun i j ↦ IndepFun (X i) (X j) P) := h_tup2.pairwise_indepFun
  have h_not_indep : ¬ iIndepFun X P := by
    intro hind
    have hcomp : (fun i ↦ (fun r : ℝ ↦ decide (0 < r)) ∘ X i) = xorTriple := by
      ext i ω
      simp only [Function.comp_apply]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      dsimp only [X, posReal_scaledXorVar]
      by_cases hb : xorTriple i ω = true
      · simp only [hb, ↓reduceIte, iff_true]
        positivity
      · simp [hb]
    exact not_iIndepFun_xorTriple
      (hcomp ▸ hind.comp (fun _ r ↦ decide (0 < r)) (fun _ ↦ posReal_measurable_decide_pos))
  have hex3 : ∃ ω, X 2 ω = 3 := by
    refine ⟨(true, false), ?_⟩
    simp only [X, posReal_scaledXorVar, xorTriple_two]
    norm_num
  have hgt1_pos : 0 < P.real {ω | 1 < X 2 ω} := by
    have hmem : ((true, false) : Bool × Bool) ∈ {ω | 1 < X 2 ω} := by
      simp only [Set.mem_ofPred_eq, X, posReal_scaledXorVar, xorTriple_two]
      norm_num
    have hsub : ({(true, false)} : Set (Bool × Bool)) ⊆ {ω | 1 < X 2 ω} :=
      Set.singleton_subset_iff.mpr hmem
    have hsing : P.real {(true, false)} = 1 / 4 := by
      rw [measureReal_def, bernsteinTwoCoinMeasure_singleton]
      norm_num
    linarith [measureReal_mono (μ := P) hsub]
  have hmean0 : 0 < ∫ ω, X 0 ω ∂P := by
    rw [integral_fintype (hX_int 0)]
    have hnonneg : ∀ ω ∈ (Finset.univ : Finset (Bool × Bool)),
        0 ≤ P.real {ω} • X 0 ω := fun ω _ ↦
      mul_nonneg measureReal_nonneg (posReal_scaledXorVar_nonneg 0 ω)
    have htf : 0 < P.real {(true, false)} • X 0 (true, false) := by
      have hsing : P.real {(true, false)} = 1 / 4 := by
        rw [measureReal_def, bernsteinTwoCoinMeasure_singleton]
        norm_num
      have hx0 : X 0 (true, false) = 1 := by simp [X, posReal_scaledXorVar]
      rw [smul_eq_mul, hsing, hx0]
      norm_num
    exact lt_of_lt_of_le htf (Finset.single_le_sum hnonneg (Finset.mem_univ (true, false)))
  have hQ_pos : 0 < ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q :=
    posReal_integral_finsetSup'_pos_of_coord_pos hX_int h_ident 0 hmean0
  have h_upper := integral_finsetSup'_le_exp_div_sub_one_mul_of_nonneg
    posReal_scaledXorVar_nonneg hX_int h_ident h_indep
  have h_lower := half_mul_integral_finsetSup'_le_of_pairwise_indepFun_of_nonneg
    posReal_scaledXorVar_nonneg hX_int h_ident h_pair h_indep
  exact ⟨Bool × Bool, Fin 3 → ℝ, inferInstance, inferInstance, P, Q, inferInstance, hQ_prob,
    X, X', posReal_scaledXorVar_nonneg, hX_int, h_ident, h_pair, h_not_indep, h_indep, hex3,
    hgt1_pos, hQ_pos, h_upper, h_lower⟩

end BenchmarkWitnesses

end Papers.arxiv_2302_14150
